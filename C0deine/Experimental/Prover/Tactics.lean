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
    try simp only [reduce_typed_expr_data, Cont.consStmtList]
    try norm_num
  ))

/- Either closes the proof or splits the ==>* into ==> and ==>* -/
@[inline] def split_steps (k : Unit → TacticM Unit) : TacticM Unit := do
  let goal ← getMainGoal
  let goal_type ← goal.getType''

  -- check if we need to split a sequence of steps into one step
  if goal_type.isAppOf `C0deine.Pst.Dynamics.Steps then
    evalTactic (← `(tactic| try c0_step_self))

    if (← getGoals).isEmpty then return
    -- could not step to self, there must be one more step
    evalTactic (← `(tactic| c0_step_one_setup))
  k ()

def get_dyn_result_expr : TacticM (Option Lean.Expr) := do
  let goal ← getMainGoal
  let goal_type ← goal.getType'
  let get_dyn_res : Lean.Expr → Option Lean.Expr :=
    fun goal_type => do (← goal_type.getArg? 0).getArg? 4
  return get_dyn_res goal_type

elab "c0_step_expr_core" : tactic =>
  withMainContext do
    split_steps fun () => do
    let state ← saveState

    -- try stepping the code
    let dyn_res? ← get_dyn_result_expr
    match dyn_res?.get!.getAppFn with
    | .const `C0deine.Pst.Dynamics.DynResult.val _ =>
      let dyn_res? ← get_dyn_result_expr
      let expr := dyn_res?.get!.getArg? 4

      match expr.get!.getAppFn with
      | .const expr_name _ =>
        match expr_name.componentsRev with
        | `binop_int₂ :: _ =>
          evalTactic (← `(tactic| apply Pst.Dynamics.Step.expr))
          evalTactic (← `(tactic| constructor))
          evalTactic (← `(tactic| constructor))
        | `binop_eq₂ :: _ =>
          evalTactic (← `(tactic| apply Pst.Dynamics.Step.expr))
          evalTactic (← `(tactic| constructor))
          evalTactic (← `(tactic| constructor))
        | _ =>
          evalTactic (← `(tactic| apply Pst.Dynamics.Step.expr))
          evalTactic (← `(tactic| constructor))
      | _ =>
        let goal ← getMainGoal
        let _ ← restoreState state
        Lean.Meta.throwTacticEx `c0_step_expr goal
          "Could not find C0 dynamic state"
    | .const `C0deine.Pst.Dynamics.DynResult.eval _ =>
      evalTactic (← `(tactic| apply Pst.Dynamics.Step.expr))
      evalTactic (← `(tactic| constructor))
    | .const `C0deine.Pst.Dynamics.DynResult.exn _ =>
      dbg_trace f!"TODO exn"
    | .const `C0deine.Pst.Dynamics.DynResult.nop _ =>
      evalTactic (← `(tactic| apply Pst.Dynamics.Step.nop))
      evalTactic (← `(tactic| constructor))
    | .const `C0deine.Pst.Dynamics.DynResult.res _ =>
      dbg_trace f!"TODO res"
    | _ =>
      let goal ← getMainGoal
      let _ ← restoreState state
      Lean.Meta.throwTacticEx `c0_step_expr goal
        "throwing an error at the current goal"

elab "c0_step_stmt_core" : tactic =>
  withMainContext do
    split_steps fun () => do
    let state ← saveState

    -- try stepping the code
    let dyn_res? ← get_dyn_result_expr
    match dyn_res?.get!.getAppFn with
    | .const `C0deine.Pst.Dynamics.DynResult.val _ =>
      let dyn_res? ← get_dyn_result_expr
      let expr := dyn_res?.get!.getArg? 4

      match expr.get!.getAppFn with
      | .const expr_name _ =>
        match expr_name.componentsRev with
        | `assn_var :: _ =>
          evalTactic (← `(tactic| apply Pst.Dynamics.Step.stmt))
          evalTactic (← `(tactic| constructor))
        | `return :: _ =>
          evalTactic (← `(tactic| apply Pst.Dynamics.Step.ret))
        | _ =>
          evalTactic (← `(tactic| apply Pst.Dynamics.Step.stmt))
          evalTactic (← `(tactic| constructor))
      | _ =>
        let goal ← getMainGoal
        let _ ← restoreState state
        Lean.Meta.throwTacticEx `c0_step_expr goal
          "Could not find C0 dynamic state"
    | .const `C0deine.Pst.Dynamics.DynResult.exec _ =>
      evalTactic (← `(tactic| apply Pst.Dynamics.Step.stmt))
      evalTactic (← `(tactic| constructor))
    | .const `C0deine.Pst.Dynamics.DynResult.exn _ =>
      dbg_trace f!"TODO exn"
    | .const `C0deine.Pst.Dynamics.DynResult.res _ =>
      dbg_trace f!"TODO res"
    | _ =>
      let goal ← getMainGoal
      let _ ← restoreState state
      Lean.Meta.throwTacticEx `c0_step_expr goal
        "throwing an error at the current goal"

elab "c0_step_meta" : tactic =>
  withMainContext do
    split_steps fun () => do
    let state ← saveState

    -- try stepping the code
    let dyn_res? ← get_dyn_result_expr
    match dyn_res?.get!.getAppFn with
    | .const `C0deine.Pst.Dynamics.DynResult.val _ =>
      let dyn_res? ← get_dyn_result_expr
      let expr := dyn_res?.get!.getArg? 4

      match expr.get!.getAppFn with
      | .const expr_name _ =>
        match expr_name.componentsRev with
        | `return :: _ =>
          evalTactic (← `(tactic| apply Pst.Dynamics.Step.ret))
        | _ =>
          let goal ← getMainGoal
          let _ ← restoreState state
          Lean.Meta.throwTacticEx `c0_step_meta goal
            "cannot step meta with val"
      | _ =>
        let goal ← getMainGoal
        let _ ← restoreState state
        Lean.Meta.throwTacticEx `c0_step_meta goal
          "Could not find C0 dynamic state"
    | .const `C0deine.Pst.Dynamics.DynResult.exn _ =>
      dbg_trace f!"TODO exn"
    | .const `C0deine.Pst.Dynamics.DynResult.nop _ =>
      evalTactic (← `(tactic| apply Pst.Dynamics.Step.nop))
      evalTactic (← `(tactic| constructor))
    | .const `C0deine.Pst.Dynamics.DynResult.res _ =>
      dbg_trace f!"TODO res"
    | _ =>
      let goal ← getMainGoal
      let _ ← restoreState state
      Lean.Meta.throwTacticEx `c0_step_meta goal
        "throwing an error at the current goal"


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
