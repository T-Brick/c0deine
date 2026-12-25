/- C0deine - Pst.Dynamics.Determinism
   Proof of determinism of C0 dynamic semantics:
      s ==> s₁ ∧ s ==> s₂ → s₁ = s₂
   - Thea Brick
 -/
import C0deine.Experimental.Prover.SyntaxTree.Dynamics.Step

namespace C0deine.Pst.Dynamics

open Operators

theorem Step.UnOp.deterministic
    {op : Operators.UnOp}
    {v v₁ v₂ : Value}
    (h₁ : Step.UnOp op v v₁)
    (h₂ : Step.UnOp op v v₂)
    : v₁ = v₂ := by
  cases h₁ <;> (cases h₂; rfl)

theorem Step.BinOp.Int.deterministic
    {op : Operators.BinOp.Int}
    {v₁ v₂ : Value}
    (h₁ : Step.BinOp.Int v₁ op v₂ r₁)
    (h₂ : Step.BinOp.Int v₁ op v₂ r₂)
    : r₁ = r₂ := by
  cases h₁ <;> (cases h₂; rfl)

theorem Step.BinOp.Cmp.deterministic
    {op : Operators.BinOp.Cmp}
    {v₁ v₂ : Value}
    (h₁ : Step.BinOp.Cmp v₁ op v₂ r₁)
    (h₂ : Step.BinOp.Cmp v₁ op v₂ r₂)
    : r₁ = r₂ := by
  cases h₁ <;> (cases h₂; rfl)

theorem Step.Default.deterministic
    (h₁ : Default τ v₁)
    (h₂ : Default τ v₂)
    : v₁ = v₂ := by
  cases h₁ <;> (cases h₂; rfl)

theorem Step.Expr.deterministic {s s₁ s₂ : State}
    (h₁ : Step.Expr s s₁)
    (h₂ : Step.Expr s s₂)
    : s₁ = s₂ := by
  cases h₁ <;> cases h₂ <;> try rfl
  case unop_int_res.unop_int_res h _ h' => rw [UnOp.deterministic h h']
  case unop_bool_res.unop_bool_res h _ h' => rw [UnOp.deterministic h h']
  case binop_int.binop_int h _ h' =>
    have := BinOp.Int.deterministic h h'
    rw [Sum.inl.injEq] at this
    rw [this]
  case binop_int.binop_int_exn h _ h' =>
    have := BinOp.Int.deterministic h h'
    contradiction
  case binop_int_exn.binop_int h _ h' =>
    have := BinOp.Int.deterministic h h'
    contradiction
  case binop_int_exn.binop_int_exn h _ h' =>
    have := BinOp.Int.deterministic h h'
    rw [Sum.inr.injEq] at this
    rw [this]
  case binop_eq.binop_eq h _ h' => rw [BinOp.Cmp.deterministic h h']
  case binop_rel_int.binop_rel_int h _ h' => rw [BinOp.Cmp.deterministic h h']
  case binop_rel_char.binop_rel_char h _ h' => rw [BinOp.Cmp.deterministic h h']
  case alloc.alloc hd hadd _ _ _ hadd' hd' =>
    rw [Default.deterministic hd hd', hadd', Prod.mk.injEq] at hadd
    rw [hadd.left, hadd.right]
  case alloc_array_lt_zero.alloc_array_val h _ _ _ h' _ _ =>
    have h_int := Int32.lt_iff_toInt_lt.mp h
    have h'_int := Int32.le_iff_toInt_le.mp h'
    have := not_lt_of_ge h'_int h_int
    contradiction
  case alloc_array_val.alloc_array_lt_zero h _ _ h' =>
    have h_int := Int32.le_iff_toInt_le.mp h
    have h'_int := Int32.lt_iff_toInt_lt.mp h'
    have := not_lt_of_ge h_int h'_int
    contradiction
  case alloc_array_val.alloc_array_val hd hadd _ _ _ _ hadd' hd' =>
    rw [Default.deterministic hd hd', hadd', Prod.mk.injEq] at hadd
    rw [hadd.left, hadd.right]
  case deref_val.deref_val h _ h' =>
    rw [h, Sum.inl.injEq] at h'
    rw [h']
  case deref_val.deref_exn h _ h' =>
    rw [h] at h'
    contradiction
  case deref_exn.deref_val h _ h' =>
    rw [h] at h'
    contradiction
  case deref_exn.deref_exn h _ h' =>
    rw [h, Sum.inr.injEq] at h'
    rw [h']
  case index_val.index_val h _ _ _ _ _ h' =>
    rw [h, Sum.inl.injEq, Value.arr.injEq] at h'
    simp only [Int32.toNat_toInt, List.get_eq_getElem, h']
  case index_val.index_lt_zero h _ _ h' _ =>
    have h_int := Int32.le_iff_toInt_le.mp h
    have h'_int := Int32.lt_iff_toInt_lt.mp h'
    have := not_lt_of_ge h_int h'_int
    contradiction
  case index_val.index_gt_length h _ hlen _ hlen' h' =>
    rw [h, Sum.inl.injEq, Value.arr.injEq] at h'
    rw [h'] at hlen
    have := not_lt_of_ge hlen' hlen
    contradiction
  case index_val.index_null h _ _ _ h' =>
    rw [h] at h'
    contradiction
  case index_lt_zero.index_val h _ h' _ _ =>
    have h_int := Int32.lt_iff_toInt_lt.mp h
    have h'_int := Int32.le_iff_toInt_le.mp h'
    have := not_lt_of_ge h'_int h_int
    contradiction
  case index_lt_zero.index_null h _ _ h' =>
    rw [h] at h'
    contradiction
  case index_gt_length.index_val h hlen _ _ hlen' h' =>
    rw [h, Sum.inl.injEq, Value.arr.injEq] at h'
    rw [h'] at hlen
    have := not_lt_of_ge hlen hlen'
    contradiction
  case index_gt_length.index_null h _ _ h'=>
    rw [h] at h'
    contradiction
  case index_null.index_val h _ _ _ _ h' =>
    rw [h] at h'
    contradiction
  case index_null.index_lt_zero h _ _ _ h' =>
    rw [h] at h'
    contradiction
  case index_null.index_gt_length h _ _ _ h' =>
    rw [h] at h'
    contradiction
  case index_null.index_null h _ h' =>
    rw [h, Sum.inr.injEq] at h'
    rw [h']

theorem Step.Stmt.deterministic {s s₁ s₂ : State}
    (h₁ : Step.Stmt s s₁)
    (h₂ : Step.Stmt s s₂)
    : s₁ = s₂ := by
  cases h₁ <;> (cases h₂; try rfl)

theorem Step.Nop.deterministic {s s₁ s₂ : State}
    (h₁ : Step.Nop s s₁)
    (h₂ : Step.Nop s s₂)
    : s₁ = s₂ := by
  cases h₁
  cases h₂
  rfl

theorem Step.Expr.not_step_stmt {s s₁ s₂ : State}
    (h₁ : Step.Expr s s₁)
    : ¬Step.Stmt s s₂ := by
  intro h₂
  cases h₁ <;> cases h₂

theorem Step.Expr.not_step_nop {s s₁ s₂ : State}
    (h₁ : Step.Expr s s₁)
    : ¬Step.Nop s s₂ := by
  intro h₂
  cases h₁ <;> cases h₂

theorem Step.Stmt.not_step_expr {s s₁ s₂ : State}
    (h₁ : Step.Stmt s s₁)
    : ¬Step.Expr s s₂ := by
  intro h₂
  cases h₁ <;> cases h₂

theorem Step.Stmt.not_step_nop {s s₁ s₂ : State}
    (h₁ : Step.Stmt s s₁)
    : ¬Step.Nop s s₂ := by
  intro h₂
  cases h₁ <;> cases h₂

theorem Step.Nop.not_step_expr {s s₁ s₂ : State}
    (h₁ : Step.Nop s s₁)
    : ¬Step.Expr s s₂ := by
  intro h₂
  cases h₁; cases h₂

theorem Step.Nop.not_step_stmt {s s₁ s₂ : State}
    (h₁ : Step.Nop s s₁)
    : ¬Step.Stmt s s₂ := by
  intro h₂
  cases h₁; cases h₂

theorem Step.deterministic {s s₁ s₂ : State}
    (h₁ : Step s s₁)
    (h₂ : Step s s₂)
    : s₁ = s₂ := by
  cases h₁ <;> cases h₂
  case expr.expr h₁ h₂ => exact Expr.deterministic h₁ h₂
  case stmt.stmt h₁ h₂ => exact Stmt.deterministic h₁ h₂
  case nop.nop h₁ h₂   => exact Nop.deterministic h₁ h₂
  case expr.stmt h₁ h₂ => exact absurd h₂ (Expr.not_step_stmt h₁)
  case expr.nop h₁ h₂  => exact absurd h₂ (Expr.not_step_nop h₁)
  case stmt.expr h₁ h₂ => exact absurd h₂ (Stmt.not_step_expr h₁)
  case stmt.nop h₁ h₂  => exact absurd h₂ (Stmt.not_step_nop h₁)
  case nop.expr h₁ h₂  => exact absurd h₂ (Nop.not_step_expr h₁)
  case nop.stmt h₁ h₂  => exact absurd h₂ (Nop.not_step_stmt h₁)

theorem StepsN.deterministic {s s₁ s₂ : State}
    (h₁ : StepsN n s s₁)
    (h₂ : StepsN m s s₂)
    (eq: n = m)
    : s₁ = s₂ := by
  rw [eq] at h₁
  induction m generalizing n s₁ s₂ with
  | zero => rw [StepsN] at h₁ h₂; rw [←h₁, h₂]
  | succ m ih =>
    match m with
    | 0 =>
      rw [StepsN] at h₁ h₂
      exact Step.deterministic h₁ h₂
    | m + 1 =>
      rw [StepsN] at h₁ h₂
      case x_1 =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, imp_self]
      case x_1 =>
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, imp_self]
      let ⟨_, h₁⟩ := h₁
      let ⟨_, h₂⟩ := h₂
      rw [ih h₁.left h₂.left (by rfl)] at h₁
      exact Step.deterministic h₁.right h₂.right
