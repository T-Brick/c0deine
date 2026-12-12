/- C0deine - Prover.Tactics
   Tactics for verifying C0 code correct
   - Thea Brick
 -/
import C0deine.Experimental.Prover.SyntaxTree.Dynamics

namespace C0deine.Prover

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

macro "c0_try_reduce_texpr" : tactic => `(tactic| try rw [reduce_typed_expr_data])

elab "c0_step" : tactic =>
  Lean.Elab.Tactic.withMainContext do
    let goal ← Lean.Elab.Tactic.getMainGoal
    let goal_type ← goal.getType''

    -- check if we need to split a sequence of steps into one step
    if goal_type.isAppOf `C0deine.Pst.Dynamics.Steps then
      Lean.Elab.Tactic.evalTactic (← `(tactic| try c0_step_self))

      if (← Lean.Elab.Tactic.getGoals).isEmpty then return
      -- could not step to self, there must be one more step
      Lean.Elab.Tactic.evalTactic (← `(tactic| c0_step_one_setup))

    -- try stepping the code
    let get_dyn_res : Lean.Expr → Option Lean.Expr :=
      fun goal_type => do (← goal_type.getArg? 0).getArg? 4

    let goal ← Lean.Elab.Tactic.getMainGoal
    let goal_type ← goal.getType'
    let dyn_res := get_dyn_res goal_type

    match dyn_res.get!.getAppFn with
    | .const `C0deine.Pst.Dynamics.DynResult.val _ =>
      let goal ← Lean.Elab.Tactic.getMainGoal
      let goal_type ← goal.getType'
      let dyn_res := get_dyn_res goal_type |>.get!
      let expr := dyn_res.getArg? 4

      match expr.get!.getAppFn with
      | .const expr_name _ =>
        match expr_name.componentsRev with
        | `binop_int₂ :: _ =>
          Lean.Elab.Tactic.evalTactic (← `(tactic| apply Pst.Dynamics.Step.expr))
          Lean.Elab.Tactic.evalTactic (← `(tactic| constructor))
          Lean.Elab.Tactic.evalTactic (← `(tactic| constructor))
          Lean.Elab.Tactic.evalTactic (← `(tactic| c0_try_reduce_texpr))
        | `assn_var :: _ =>
          Lean.Elab.Tactic.evalTactic (← `(tactic| apply Pst.Dynamics.Step.stmt))
          Lean.Elab.Tactic.evalTactic (← `(tactic| constructor))
        | `return :: _ =>
          Lean.Elab.Tactic.evalTactic (← `(tactic| apply Pst.Dynamics.Step.ret))
        | _ =>
          Lean.Elab.Tactic.evalTactic (← `(tactic| constructor))
          Lean.Elab.Tactic.evalTactic (← `(tactic| c0_try_reduce_texpr))
      | _ =>
        Lean.Meta.throwTacticEx `c0_step goal "Could not find C0 dynamic state"
    | .const `C0deine.Pst.Dynamics.DynResult.eval _ =>
      Lean.Elab.Tactic.evalTactic (← `(tactic| apply Pst.Dynamics.Step.expr))
      Lean.Elab.Tactic.evalTactic (← `(tactic| constructor))
      Lean.Elab.Tactic.evalTactic (← `(tactic| c0_try_reduce_texpr))
    | .const `C0deine.Pst.Dynamics.DynResult.exec _ =>
      Lean.Elab.Tactic.evalTactic (← `(tactic| apply Pst.Dynamics.Step.stmt))
      Lean.Elab.Tactic.evalTactic (← `(tactic| constructor))
      Lean.Elab.Tactic.evalTactic (← `(tactic| c0_try_reduce_texpr))
      dbg_trace f!"TODO exec"
    | .const `C0deine.Pst.Dynamics.DynResult.exec_seq _ =>
      -- dbg_trace f!"TODO exec_seq"
      Lean.Elab.Tactic.evalTactic (← `(tactic| apply Pst.Dynamics.Step.exec_seq))
      Lean.Elab.Tactic.evalTactic (← `(tactic| constructor))
    | .const `C0deine.Pst.Dynamics.DynResult.exn _ =>
      dbg_trace f!"TODO exn"
    | .const `C0deine.Pst.Dynamics.DynResult.nop _ =>
      Lean.Elab.Tactic.evalTactic (← `(tactic| apply Pst.Dynamics.Step.nop))
      Lean.Elab.Tactic.evalTactic (← `(tactic| constructor))
    | .const `C0deine.Pst.Dynamics.DynResult.res _ =>
      dbg_trace f!"TODO res"
    | dyn_mode =>
      dbg_trace f!"TODO: unknown {dyn_mode} | type: {goal_type}"
    -- dbg_trace f!""
