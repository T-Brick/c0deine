/- C0deine - Prover.Tactics
   Tactics for verifying C0 code correct
   - Thea Brick
 -/
import C0deine.Experimental.Prover.SyntaxTree.Dynamics

namespace C0deine.Prover

open Lean Elab Tactic Qq

elab "c0_keep_tag" t:tactic : tactic =>
  withMainContext do
    let tag ← (← getMainGoal).getTag
    evalTactic t
    (← getMainGoal).setTag tag

macro "c0_step_expr_setup" : tactic =>
  `(tactic| c0_keep_tag (
      apply Pst.Dynamics.Steps.trans
      apply Exists.intro 1
      apply Pst.Dynamics.Step.expr
    )
  )

macro "c0_step_self" : tactic => `(tactic| exact ⟨0, by rfl⟩)

macro "c0_step_one_setup" : tactic =>
  `(tactic| c0_keep_tag (
      apply Pst.Dynamics.Steps.trans
      apply Exists.intro 1
    )
  )

theorem reduce_typed_expr_data (τ : Typ) (e : Pst.Expr) : (Typ.Typed.mk τ e).data = e := by
  constructor

open Pst Dynamics in
macro "c0_step_cleanup" : tactic => `(tactic| (
    try simp only [reduce_typed_expr_data, Cont.consStmtList]
    try norm_num
    try conv =>
      pattern Environment.find! _ _
      simp [Environment.find!, Environment.update, Function.update]
  ))

/- Either closes the proof or splits the ==>* into ==> and ==>* -/
def split_steps (keepTag : Bool) (k : SavedState → TacticM Unit) : TacticM Unit := do
  let target ← getMainTarget
  let initState ← saveState
  let tag ← (← getMainGoal).getTag

  -- check if we need to split a sequence of steps into one step
  if target.isAppOf `C0deine.Pst.Dynamics.Steps then
    evalTactic (← `(tactic| try c0_step_self))

    if (← getGoals).isEmpty then return
    -- could not step to self, there must be one more step
    evalTactic (← `(tactic| c0_step_one_setup))
  k initState
  if keepTag then (← getMainGoal).setTag tag

open Pst in
structure StepExprData where
  state₀ : Q(Dynamics.State)
  state₁ : Q(Dynamics.State)
  H₀ : Q(Dynamics.Heap)
  S₀ : Q(List Dynamics.StackFrame)
  η₀ : Q(Dynamics.Environment)

inductive DynResultExpr
| val  {stepData : StepExprData} {r : Q(Pst.Dynamics.Cont.Res)}
    : Q(Pst.Dynamics.Value) → Q(Pst.Dynamics.Cont $r) → DynResultExpr
| eval {stepData : StepExprData} {r : Q(Pst.Dynamics.Cont.Res)}
    : Q(Pst.Expr) → Q(Pst.Dynamics.Cont $r) → DynResultExpr
| exec {stepData : StepExprData} {r : Q(Pst.Dynamics.Cont.Res)}
    : Q(Pst.Stmt) → Q(Pst.Dynamics.Cont $r) → DynResultExpr
| exn {stepData : StepExprData}
    : Q(Pst.Dynamics.Exception) → DynResultExpr
| nop {stepData : StepExprData} {r : Q(Pst.Dynamics.Cont.Res)}
    : Q(Pst.Dynamics.Cont $r) → DynResultExpr
| res {stepData : StepExprData}
    : Q(_root_.Int32) → DynResultExpr

def dyn_result : TacticM DynResultExpr := do
  let target ← getMainTarget
  let some ⟨_, state₀, state₁⟩ := target.app3? ``Pst.Dynamics.StepsN
    | throwError "Not StepsN"
  let some ⟨H₀, S₀, η₀, r⟩ := state₀.app4? ``Pst.Dynamics.State.mk
    | throwError "Not State.mk"
  let stepData : StepExprData :=
    { state₀, state₁, H₀, S₀, η₀ }
  match r.getAppFnArgs with
  | ⟨``Pst.Dynamics.DynResult.val, #[cv, v, k]⟩ =>
    return .val (stepData := stepData) (r := cv) v k
  | ⟨``Pst.Dynamics.DynResult.eval, #[cv, e, k]⟩ =>
    return .eval (stepData := stepData) (r := cv) e k
  | ⟨``Pst.Dynamics.DynResult.exec, #[cv, s, k]⟩ =>
    return .exec (stepData := stepData) (r := cv) s k
  | ⟨``Pst.Dynamics.DynResult.exn, #[e]⟩ =>
    return .exn (stepData := stepData) e
  | ⟨``Pst.Dynamics.DynResult.nop, #[cv, k]⟩ =>
    return .nop (stepData := stepData) (r := cv) k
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


def texpr_to_expr (texpr :  Q(Typ.Typed Pst.Expr)) : TacticM Q(Pst.Expr) :=
  match texpr with
  | ~q(Typ.Typed.mk _ $e) => return e

def assignment_cleanup (x : Q(Symbol)) : TacticM Unit := do
  let stx : Term ← PrettyPrinter.delab x
  evalTactic (← `(tactic|
    repeat (rw [Pst.Dynamics.Environment.update_comm (b := $stx) (by decide)])
  ))
  evalTactic (← `(tactic|
    try rw [Pst.Dynamics.Environment.update_idem (a := $stx)]
  ))

elab "c0_step_expr_core" : tactic =>
  withMainContext do
    split_steps true fun _ => do
    match ← dyn_result with
    | .val (r:=r) v k =>
      match r, k with
      | ~q(.val), ~q(.binop_int₂ _ _ _) =>
        evalTactic (← `(tactic| (
          apply Pst.Dynamics.Step.expr
          first
          | apply Pst.Dynamics.Step.Expr.binop_int_exn; constructor
          | apply Pst.Dynamics.Step.Expr.binop_int; constructor
        )))
      | ~q(.val), ~q(.binop_eq₂ _ _ _) =>
        std_expr; evalTactic (← `(tactic| constructor))
      | _ => std_expr
    | .eval e k => std_expr
    | .exec s k => throwError "Stepping expr does not support exec"
    | .exn e => throwError "TODO: implement exn"
    | .nop k => std_nop
    | .res i => throwError "TODO: implement res"

elab "c0_step_stmt_core" : tactic =>
  withMainContext do
    split_steps true fun _ => do
    match ← dyn_result with
    | .val (r:=r) v k =>
      match r, k with
      | ~q(.val), ~q(.assn_var $x _) =>
        std_stmt
        assignment_cleanup x
      | ~q(.val), ~q(.return) =>
        evalTactic (← `(tactic| apply Pst.Dynamics.Step.ret))
      | _ => std_stmt
    | .eval e k => throwError "Stepping stmt does not support eval"
    | .exec s k =>
      match s with
      | ~q(.anno _) => throwError "Stepping stmt does not support annos"
      | _ => std_stmt
    | .exn e => throwError "TODO: implement exn"
    | .nop k => std_nop
    | .res i => throwError "TODO: implement res"

elab "c0_step_meta" : tactic =>
  withMainContext do
    split_steps true fun _ => do
    match ← dyn_result with
    | .val _ k =>
      match ← get_constructor k with
      | `ret => evalTactic (← `(tactic| apply Pst.Dynamics.Step.ret))
      | _ => throwError "Stepping meta does not support non-rets"
    | .eval _ _ => throwError "Stepping meta does not support eval"
    | .exec _ _ => throwError "Stepping meta does not support exec"
    | .exn _ => throwError "TODO: implement exn"
    | .nop _ => std_nop
    | .res _ => throwError "TODO: implement res"

def mkAssertion
    (H : Q(Pst.Dynamics.Heap))
    (S : Q(List Pst.Dynamics.StackFrame))
    (η : Q(Pst.Dynamics.Environment))
    (e : Q(Pst.Expr))
    (isTrue := true)
    : Q(Prop) :=
  let result : Q(Pst.Dynamics.Value) := if isTrue then q(.true) else q(.false)
  q(∀ k : Pst.Dynamics.Cont .val,
    Pst.Dynamics.Steps
      (Pst.Dynamics.State.mk $H $S $η (Pst.Dynamics.DynResult.eval $e k))
      (Pst.Dynamics.State.mk $H $S $η (Pst.Dynamics.DynResult.val $result k))
  )

elab "c0_assert" n:ident : tactic =>
  withMainContext do
    let goalTag ← (← getMainGoal).getTag
    split_steps false fun _ => do
    match ← dyn_result with
    | .exec (stepData := stepData) s _ =>
      match s with
      | ~q(.anno (.assert $te)) =>
        std_stmt -- step past the annotation, then add the goal
        let e ← texpr_to_expr te
        let { H₀, S₀, η₀, .. } := stepData
        let steps := mkAssertion H₀ S₀ η₀ e
        let name := n.getId
        let newGoalMVar ←
          Meta.mkFreshExprSyntheticOpaqueMVar steps (tag := goalTag ++ `assert)
        let mvarIdAssert ← (← getMainGoal).assert name steps newGoalMVar
        let (fvarId, updatedMainGoal) ← mvarIdAssert.intro1P
        replaceMainGoal [updatedMainGoal]
        (← getMainGoal).setTag goalTag
        evalTactic (← `(tactic| apply Pst.Dynamics.Steps.trans))
        let subgoals ← (← getMainGoal).apply (Expr.fvar fvarId)
        replaceMainGoal (newGoalMVar.mvarId! :: subgoals)
        evalTactic (← `(tactic| intro k))
      | _ => throwError "c0_assert_anno can only be used on assert annotations"
    -- todo i think there's a better error report thing to use here?
    | _ => throwError "c0_assert_anno can only be used on assert annotations"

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
