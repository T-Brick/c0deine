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

open Lean Elab Command Term Meta Qq

def _root_.Except.get! [Inhabited α] [ToString ε] : Except ε α → α
| .ok a => a
| .error e => panic! (toString e)

def toTst! (Γ : Tst.FCtx) (stmts : List Pst.Stmt) : List (Tst.Stmt Δ Γ ρ) :=
  stmts.mapM (Pst.Stmt.toTst Γ) |>.get!

open Lean.Elab.Tactic in
elab "c0_init_proof" f:term : tactic => do
  withMainContext do
    let func ← do
      let func ← Term.elabTerm f (some q(String))
      unsafe evalExpr (String) (q(String)) func
    -- tactic.hygienic := false → intros uses good binder names/not anon
    evalTactic (← `(tactic| set_option tactic.hygienic false in intros))
    evalTactic (← `(tactic| constructor))
    evalTactic (← `(tactic| apply Exists.intro {}))
    evalTactic (← `(tactic| constructor))
    evalTactic (← `(tactic| constructor))
    evalTactic (← `(tactic| c0_exec_meta))
    evalTactic (← `(tactic| c0_step_cleanup))
    let goals ← getGoals
    let _ ← goals.mapIdxM (fun n goal =>
        match n with
        | 0 => goal.setUserName (.mkSimple s!"`{func}`")
        | 1 => goal.setUserName (.mkSimple s!"result")
        | 2 => goal.setUserName (.mkSimple "env")
        | 3 => goal.setUserName (.mkSimple "heap")
        | _ => pure ()
      )
    -- remove the duplicated heap case
    let prunedGoals := goals.dropLast
    setGoals prunedGoals

def mkEnvironment
    (params : Array (Typ.Typed Symbol × Expr))
    : MetaM Q(Pst.Dynamics.Environment) := do
  params.foldlM (fun η (⟨τ, x⟩, e) => do
    let x : Q(Symbol) := toExpr x
    match τ with
    | .prim .int =>
      let n : Q(_root_.Int32) := e
      return q(Pst.Dynamics.Environment.update $η $x (.num $n))
    | .prim .char =>
      let c : Q(Char) := e
      return q(Pst.Dynamics.Environment.update $η $x (.char $c))
    | .prim .string =>
      let s : Q(String) := e
      return q(Pst.Dynamics.Environment.update $η $x (.str $s))
    | .prim .bool =>
      let b : Q(Bool) := e
      return q(Pst.Dynamics.Environment.update $η $x (Value.ofBool $b))
    | _ => throwError s!"mkEnvironment: type {τ} not implemented"
  ) q(Pst.Dynamics.Environment.empty)

def c0TypeToLeanExpr : Typ → Q(Type)
  | .prim .int => q(_root_.Int32)
  | .prim .char => q(Char)
  | .prim .string => q(String)
  | .prim .bool => q(Bool)
  | .mem _ => q(Address) -- todo double check these
  | .any => q(Address)

def mkProofGoalTerm (f p : TSyntax `term) : CommandElabM Term := do
  let prog_string ← liftTermElabM do
    let prog ← Term.elabTerm p (some q(String))
    unsafe evalExpr (String) (q(String)) prog
  let ⟨prog, ctx⟩ := parse_tc! prog_string
  let func ← liftTermElabM do
    let func ← Term.elabTerm f (some q(String))
    unsafe evalExpr (String) (q(String)) func

  match prog.findFuncDef (ctx.symbolCache.get! func) with
  | none => throwError s!"Could not find function {func} in {prog}"
  | some ⟨_, fdef⟩ =>
    let func := (Pst.FDef.ofTst fdef)
    let body := func.body
    let params :=
      func.params.toArray.map fun ⟨τ, x⟩ =>
        ( Name.mkSimple (toString x)
        , BinderInfo.default
        , fun _ : Array Expr => pure (c0TypeToLeanExpr τ)
        )

    liftTermElabM do
    withOptions (pp.piBinderNames.set · .true) do -- so intros gives good names
    withLocalDecls params fun fvars => do
      let H : Q(Heap) := q({})
      let S : Q(List StackFrame) := q({})
      let η ← mkEnvironment <| func.params.toArray.zip fvars
      let bodyPst : Q(List Pst.Stmt) := toExpr body
      let body : Q(Prop) := q(∃ H' S' η' result,
        Pst.Dynamics.Steps
          (Pst.Dynamics.State.mk $H $S $η
            (Pst.Dynamics.DynResult.nop (Cont.consStmtList .nil ($bodyPst)))
          )
          (Pst.Dynamics.State.mk H' S' η' (Pst.Dynamics.DynResult.res result))
      )
      let (bodyWithReq, _) :=
        func.annos.foldl (init := (body, 0)) fun (acc, c) anno =>
          match anno with
          | .requires ⟨_, e⟩ =>
            let req := mkAssertion H S η q($e)
            let name := Name.mkSimple s!"requires{c.toSubscriptString}"
            ⟨ (Expr.forallE name req acc .default), c + 1 ⟩
          | _ => ⟨acc, c⟩
      let goal ← mkForallFVars fvars bodyWithReq
      return ← Lean.PrettyPrinter.delab goal

elab "c0_theorem" n:declId ":" "prove" f:term "in" p:term ":= " " by " tacs:tacticSeq : command => do
  let goal ← mkProofGoalTerm f p
  let cmd ← `(
    theorem $n : $goal := (by
      c0_init_proof ($f)
      skip
      ($tacs:tacticSeq)
    )
  )
  elabCommand cmd

elab "c0_example " ":" "prove" f:term "in" p:term ":= " " by " tacs:tacticSeq : command => do
  let goal ← mkProofGoalTerm f p
  let cmd ← `(
    example : $goal := (by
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
  int x;
  int y = 5;
  int z = 10;
  x = 100 + y * z;
  //@assert x == 150;
  return x;
}"

c0_theorem test : prove "main" in prog₁ := by
  c0_exec_stmt
  c0_eval_expr
  c0_exec_stmt
  c0_eval_expr
  c0_exec_stmt
  c0_step_expr
  c0_step_expr
  c0_step_expr
  c0_step_expr
  c0_step_expr
  c0_step_expr
  c0_step_expr
  c0_step_expr
  c0_step_expr
  c0_step_stmt
  c0_step_stmt
  c0_assert h
  case assert => c0_eval_expr
  c0_exec_stmt
  c0_eval_expr
  c0_exec_stmt

def prog₂ := "
int mult(int x, int y)
//@requires y >= 0;
//@ensures \\result == x * y;
{
  int k = 0;
  int res = 0;
  while (k < y)
  //@loop_invariant res == k * x;
  //@loop_invariant k <= y;
  {
    res = res + x;
    k = k + 1;
  }
  return res;
}

int main() {
  return 0;
}"

c0_example : prove "mult" in prog₂ := by
  c0_exec_stmt
  c0_eval_expr
  c0_exec_stmt
  c0_eval_expr
  c0_exec_stmt
  all_goals sorry
