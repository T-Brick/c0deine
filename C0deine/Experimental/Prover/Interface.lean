/- C0deine - Prover.Interface
   Components that interface with the compiler frontend
   - Thea Brick
 -/
import C0deine.Top
import C0deine.Ast.Ast
import C0deine.Experimental.Prover.SyntaxTree.Pst
import C0deine.Experimental.Prover.SyntaxTree.Notation
import C0deine.Experimental.Prover.SyntaxTree.Dynamics
import C0deine.Experimental.Prover.Tactics

namespace C0deine.Prover

open Pst.Dynamics

def parse_tc (prog : String) : Option (Tst.Prog × Context.State) := do
  -- let libSearchDirs ← mkLibSearchDirs [] []
  let config : Config := default
    -- { (default : Config) with libSearchDirs := libSearchDirs }
  let  (tst, _config, ctx) ← Top.runFrontendNoIO config prog
  return (tst, ctx)

def parse_tc! (prog : String) : Tst.Prog × Context.State :=
  match parse_tc prog with
  | none => panic! "Could not typecheck program!"
  | some res => res


-- def get_body (prog_ctx : Tst.Prog × Context.State) (func : String) := do
--   let (prog, ctx) := prog_ctx
--   let ⟨_Δ, fdef⟩ ← prog.findFuncDef (ctx.symbolCache.get! func)
--   let dyn_res := DynResult.exec_seq fdef.body.toList .nil
--   return dyn_res

open Lean Elab Command Term Meta

-- syntax "#c0_prove" term "," term : command

-- macro_rules
-- | `(#c0_prove $p:term , $f:term ) =>
--   `(def x := 5
--    )

open C0deine.Pst.Dynamics.Notation

def _root_.Except.get! [Inhabited α] [ToString ε] : Except ε α → α
| .ok a => a
| .error e => panic! (toString e)

def toTst! (Γ : Tst.FCtx) (stmts : List Pst.Stmt) : List (Tst.Stmt Δ Γ ρ) :=
  stmts.mapM (Pst.Stmt.toTst Γ) |>.get!

open Qq Lean.Elab.Tactic in
elab "c0_init_proof" f:term : tactic => do
  withMainContext do
    let func ← do
      let func ← Term.elabTerm f (some q(String))
      unsafe evalExpr (String) (q(String)) func
    evalTactic (← `(tactic| constructor))
    evalTactic (← `(tactic| apply Exists.intro {}))
    evalTactic (← `(tactic| constructor))
    let goals ← getGoals
    let _ ← goals.mapIdxM (fun n goal =>
        match n with
        | 0 => goal.setUserName (.mkSimple s!"`{func}`")
        | 1 => goal.setUserName (.mkSimple "env")
        | 2 => goal.setUserName (.mkSimple "heap")
        | _ => pure ()
      )
    -- remove the duplicated heap case
    let prunedGoals := goals.dropLast
    setGoals prunedGoals

open Qq in
elab "c0_theorem" n:declId ":" "prove" f:term "in" p:term ":= " " by " tacs:tacticSeq : command => do
  let prog_string ← liftTermElabM do
    let prog ← Term.elabTerm p (some q(String))
    unsafe evalExpr (String) (q(String)) prog
  let ⟨prog, ctx⟩ := parse_tc! prog_string
  -- let (prog, ctx) ← liftTermElabM do
  --   let τ := Tst.Prog × Context.State
  --   let prog ← Term.elabTerm p (some q(Tst.Prog × Context.State))
  --   unsafe evalExpr τ (q(Tst.Prog × Context.State)) prog

  let func ← liftTermElabM do
    let func ← Term.elabTerm f (some q(String))
    unsafe evalExpr (String) (q(String)) func


  match prog.findFuncDef (ctx.symbolCache.get! func) with
  | none => throwError s!"Could not find function {func} in {prog}"
  | some ⟨Δ, fdef⟩ =>
    logInfo s!"{fdef.body}"
    let bodyPst ← liftTermElabM do
      let pst := (Pst.FDef.ofTst fdef).body
      return ← Lean.PrettyPrinter.delab (Lean.toExpr pst)
    let cmd ← `(
      theorem $n : ∃ H S η,
        ({}; {}; {} |= (.exec_seq ($bodyPst) .nil))
   ==>* (H; S; η |= (.res 150)) := (by
        c0_init_proof ($f)
        skip
        ($tacs:tacticSeq)
      )
    )
    elabCommand cmd

def prog₁ := "
int main()
//@ensures \\result == 150;
{
  int x = 100 + 5 * 10;
  //@assert x == 150;
  return x;
}"

c0_theorem test : prove "main" in prog₁ := by
  repeat c0_step
  done
