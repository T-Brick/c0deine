/- C0deine - TST.Dynamics.CanonicalForms
   Canonical Form Lemmas
   - Thea Brick
 -/
import C0deine.Type.SyntaxTree.Dynamics.Step
import C0deine.Type.SyntaxTree.Dynamics.Notation

namespace C0deine.Tst.Dynamics

open Notation

/-
  If a `v : τ` is well typed, then:
    - τ = int → v = some i32
    - τ = bool → v = true or v = false
    - τ = string → v = some string
    - τ = char → v = some char
    - τ = τ'* → v = NULL or v is some valid memory location
    - τ = t[] → v = NULL or v is some valid memory location
    - τ = struct s → v is a record with the fields of s
-/

theorem canonf_int {e : Expr Δ Γ τ} (v : Expr.Value e) (hτ : τ = .prim .int)
    : ∃ n, e = Expr.num hτ n := by
  cases v
  case num m => exact ⟨m, rfl⟩
  case char hτ' _ => rw [hτ'] at hτ; contradiction
  case str hτ' _ => rw [hτ'] at hτ; contradiction
  case true hτ' => rw [hτ'] at hτ; contradiction
  case false hτ' => rw [hτ'] at hτ; contradiction
  case null hτ' => rw [hτ'] at hτ; contradiction

theorem canonf_char {e : Expr Δ Γ τ} (v : Expr.Value e) (hτ : τ = .prim .char)
    : ∃ c, e = Expr.char hτ c := by
  cases v
  case num hτ' _ => rw [hτ'] at hτ; contradiction
  case char c => exact ⟨c, rfl⟩
  case str hτ' _ => rw [hτ'] at hτ; contradiction
  case true hτ' => rw [hτ'] at hτ; contradiction
  case false hτ' => rw [hτ'] at hτ; contradiction
  case null hτ' => rw [hτ'] at hτ; contradiction

theorem canonf_str {e : Expr Δ Γ τ} (v : Expr.Value e) (hτ : τ = .prim .string)
    : ∃ s, e = Expr.str hτ s := by
  cases v
  case num hτ' _ => rw [hτ'] at hτ; contradiction
  case char hτ' _ => rw [hτ'] at hτ; contradiction
  case str s => exact ⟨s, rfl⟩
  case true hτ' => rw [hτ'] at hτ; contradiction
  case false hτ' => rw [hτ'] at hτ; contradiction
  case null hτ' => rw [hτ'] at hτ; contradiction

theorem canonf_bool {e : Expr Δ Γ τ} (v : Expr.Value e) (hτ : τ = .prim .bool)
    : e = Expr.true ht ∨ e = Expr.false hf := by
  cases v
  case num hτ' _ => rw [hτ'] at hτ; contradiction
  case char hτ' _ => rw [hτ'] at hτ; contradiction
  case str hτ' _ => rw [hτ'] at hτ; contradiction
  case true hτ' => exact Or.inl rfl
  case false hτ' => exact Or.inr rfl
  case null hτ' => rw [hτ'] at hτ; contradiction
