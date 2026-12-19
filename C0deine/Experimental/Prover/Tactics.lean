/- C0deine - Prover.Tactics
   Tactics for verifying C0 code correct
   - Thea Brick
 -/
import C0deine.Experimental.Prover.SyntaxTree.Dynamics

namespace C0deine.Prover

open Lean Elab Tactic

macro "c0_step_expr_setup" : tactic =>
  `(tactic| ( apply Pst.Dynamics.Steps.trans
              apply Exists.intro 1
              apply Pst.Dynamics.Step.expr
            )
   )

macro "c0_step_self" : tactic => `(tactic| exact ⟨0, by rfl⟩)

macro "c0_step_one_setup" : tactic =>
  `(tactic| ( apply Pst.Dynamics.Steps.trans
              apply Exists.intro 1
            )
   )

theorem reduce_typed_expr_data (τ : Typ) (e : Pst.Expr) : (Typ.Typed.mk τ e).data = e := by
  constructor

macro "c0_step_cleanup" : tactic => `(tactic| (
    try simp only [reduce_typed_expr_data, Cont.consStmtList, Environment.find!, Environment.update]
    try norm_num
  ))

/- Either closes the proof or splits the ==>* into ==> and ==>* -/
def split_steps (k : SavedState → TacticM Unit) : TacticM Unit := do
  let target ← getMainTarget
  let initState ← saveState

  -- check if we need to split a sequence of steps into one step
  if target.isAppOf `C0deine.Pst.Dynamics.Steps then
    evalTactic (← `(tactic| try c0_step_self))

    if (← getGoals).isEmpty then return
    -- could not step to self, there must be one more step
    evalTactic (← `(tactic| c0_step_one_setup))
  k initState

structure StepExprData where
  state₀ : Expr
  state₁ : Expr
  H₀ : Expr
  S₀ : Expr
  η₀ : Expr
  contVal₀ : Option Expr

inductive DynResultExpr
| val  {stepData : StepExprData} : Expr → Expr → DynResultExpr
| eval {stepData : StepExprData} : Expr → Expr → DynResultExpr
| exec {stepData : StepExprData} : Expr → Expr → DynResultExpr
| exn  {stepData : StepExprData} : Expr → DynResultExpr
| nop  {stepData : StepExprData} : Expr → DynResultExpr
| res  {stepData : StepExprData} : Expr → DynResultExpr

def dyn_result : TacticM DynResultExpr := do
  let target ← getMainTarget
  let some ⟨_, state₀, state₁⟩ := target.app3? ``Pst.Dynamics.StepsN
    | throwError "Not StepsN"
  let some ⟨H₀, S₀, η₀, r⟩ := state₀.app4? ``Pst.Dynamics.State.mk
    | throwError "Not State.mk"
  let stepData : StepExprData :=
    { state₀, state₁, H₀, S₀, η₀, contVal₀ := .none }
  match r.getAppFnArgs with
  | ⟨``Pst.Dynamics.DynResult.val, #[cv, v, k]⟩ =>
    return .val (stepData := { stepData with contVal₀ := .some cv }) v k
  | ⟨``Pst.Dynamics.DynResult.eval, #[cv, e, k]⟩ =>
    return .eval (stepData := { stepData with contVal₀ := .some cv }) e k
  | ⟨``Pst.Dynamics.DynResult.exec, #[cv, s, k]⟩ =>
    return .exec (stepData := { stepData with contVal₀ := .some cv }) s k
  | ⟨``Pst.Dynamics.DynResult.exn, #[e]⟩ =>
    return .exn (stepData := stepData) e
  | ⟨``Pst.Dynamics.DynResult.nop, #[cv, k]⟩ =>
    return .nop (stepData := { stepData with contVal₀ := .some cv }) k
  | ⟨``Pst.Dynamics.DynResult.res, #[v]⟩ =>
    return .res (stepData := stepData) v
  | _ => throwError "Could not determine DynResult kind"

def std_expr : TacticM Unit := do
  evalTactic (← `(tactic| apply Pst.Dynamics.Step.expr))
  evalTactic (← `(tactic| constructor))

def std_stmt : TacticM Unit := do
  evalTactic (← `(tactic| apply Pst.Dynamics.Step.stmt))
  evalTactic (← `(tactic| constructor))

def std_nop : TacticM Unit := do
  evalTactic (← `(tactic| apply Pst.Dynamics.Step.nop))
  evalTactic (← `(tactic| constructor))

def get_constructor (e : Expr) : TacticM Name := do
  let ⟨name, _⟩ := e.getAppFnArgs
  return name.componentsRev[0]!

def texpr_to_expr (texpr : Expr) : TacticM Expr := do
  match texpr.getAppFnArgs with
  | ⟨``Typ.Typed.mk, #[_, _, e]⟩ => return e
  | _ => throwError "Not a typed expr!"

elab "c0_step_expr_core" : tactic =>
  withMainContext do
    split_steps fun _ => do
    match ← dyn_result with
    | .val v k =>
      match ← get_constructor k with
      | `binop_int₂ => std_expr; evalTactic (← `(tactic| constructor))
      | `binop_eq₂ => std_expr; evalTactic (← `(tactic| constructor))
      | _ => std_expr
    | .eval e k => std_expr
    | .exec s k => throwError "Stepping expr does not support exec"
    | .exn e => throwError "TODO: implement exn"
    | .nop k => std_nop
    | .res i => throwError "TODO: implement res"

elab "c0_step_stmt_core" : tactic =>
  withMainContext do
    split_steps fun _ => do
    match ← dyn_result with
    | .val v k =>
      match ← get_constructor k with
      | `assn_var => std_stmt
      | `ret => evalTactic (← `(tactic| apply Pst.Dynamics.Step.ret))
      | `anno_assert => std_stmt -- TODO
      | _ => std_stmt
    | .eval e k => throwError "Stepping stmt does not support eval"
    | .exec s k =>
      match s.getAppFnArgs with
      | ⟨``Pst.Stmt.anno, _⟩ =>
        throwError "Stepping stmt does not support annos"
      | _ => std_stmt
    | .exn e => throwError "TODO: implement exn"
    | .nop k => std_nop
    | .res i => throwError "TODO: implement res"

elab "c0_step_meta" : tactic =>
  withMainContext do
    split_steps fun initState => do
    match ← dyn_result with
    | .val v k =>
      match ← get_constructor k with
      | `ret => evalTactic (← `(tactic| apply Pst.Dynamics.Step.ret))
      | _ => throwError "Stepping meta does not support non-rets"
    | .eval e k => throwError "Stepping meta does not support eval"
    | .exec (stepData := stepData) s k =>
      match s.getAppFnArgs with
      | ⟨``Pst.Stmt.anno, #[a]⟩ =>
        match a.getAppFnArgs with
        | ⟨``Pst.Anno.assert, #[te]⟩ =>
          std_stmt -- step past the annotation, then add the goal
          let e ← texpr_to_expr te
          let { H₀, S₀, η₀, .. } := stepData
          let state₀' ←
            Meta.mkAppM ``Pst.Dynamics.State.mk #[H₀, S₀, η₀,
              ← Meta.mkAppM ``Pst.Dynamics.DynResult.eval #[e,
                ← Term.mkConst ``Pst.Dynamics.Cont.nil
              ]
            ]
          let true_value : Expr ← Term.mkConst ``Pst.Dynamics.Value.true
          let state₁' ←
            Meta.mkAppM ``Pst.Dynamics.State.mk #[H₀, S₀, η₀,
              ← Meta.mkAppM ``Pst.Dynamics.DynResult.val #[true_value,
                ← Term.mkConst ``Pst.Dynamics.Cont.nil
              ]
            ]
          let newProp ← Meta.mkAppM ``Pst.Dynamics.Steps #[state₀', state₁']
          let newGoalMVar ←
            Meta.mkFreshExprSyntheticOpaqueMVar newProp
              (tag := `assert_annotation)
          let goal ← getMainGoal
          let mvarIdAssert ← goal.assert `assert_annotation newProp newGoalMVar
          let (_, mvarIdUpdated) ← mvarIdAssert.intro1P
          replaceMainGoal [newGoalMVar.mvarId!, mvarIdUpdated]
        | _ => throwError "TODO: annotation not imeplemented"
      | _ => throwError "Stepping meta does not support general exec"
    | .exn e => throwError "TODO: implement exn"
    | .nop k => std_nop
    | .res i => throwError "TODO: implement res"

elab "c0_step_core" : tactic =>
  withMainContext do
    let goal ← getMainGoal
    Lean.Meta.throwTacticEx `c0_step_core goal "TODO: Implement"

macro "c0_step_expr" : tactic => `(tactic| (
  c0_step_expr_core
  c0_step_cleanup
))

macro "c0_step_stmt" : tactic => `(tactic| (
  c0_step_stmt_core
  c0_step_cleanup
))

macro "c0_step" : tactic => `(tactic| (
  c0_step_core
  c0_step_cleanup
))

macro "c0_exec_meta" : tactic => `(tactic| repeat c0_step_meta)
macro "c0_eval_expr" : tactic => `(tactic| (
  repeat c0_step_expr
  try c0_exec_meta
))
macro "c0_exec_stmt" : tactic => `(tactic| (
  repeat c0_step_stmt
  try c0_exec_meta
))
