/- C0deine - Pst.Statics
   Definitions of what makes a PST valid (i.e. 'well-typed').
   Generally that means that a term in PST is valid if there exists a
   corresponding term in the TST (since the TST is definitionally well-typed).
   - Thea Brick
 -/

import C0deine.Type.Tst
import C0deine.Experimental.Prover.SyntaxTree.Pst

namespace C0deine.Pst

-- def Expr.All (P : Expr → Prop) : Expr → Prop
-- | .num n => P (.num n)
-- | .char c => P (.prim .char, .char c)
-- | .str s => P (.prim .string, .str s)
-- | .var x => P (.var x)
-- | .true => P (.true)
-- | .false => P (.false)
-- | .null => P (.null)
-- | .unop_int op te => P (.unop_int op te) ∧ P (te)

def Expr.valid (τ : Typ) (eₚ : Pst.Expr) : Prop :=
  ∃ (Δ : Tst.GCtx) (Γ : Tst.FCtx) (eₜ : Tst.Expr Δ Γ τ),
    Pst.Expr.ofTst eₜ = ⟨τ, eₚ⟩

def LValue.valid (lₚ : Pst.LValue) (τ : Typ) :=
  ∃ (Δ : Tst.GCtx) (Γ : Tst.FCtx) (lₜ : Tst.LValue Δ Γ τ),
    Pst.LValue.ofTst lₜ = ⟨τ, lₚ⟩

def Anno.valid (aₚ : Pst.Anno) :=
  ∃ (Δ : Tst.GCtx) (Γ : Tst.FCtx) (aₜ : Tst.Anno Δ Γ),
    Pst.Anno.ofTst aₜ = aₚ

def Stmt.valid (sₚ : Pst.Stmt) :=
  ∃ (Δ : Tst.GCtx) (Γ : Tst.FCtx) (ρ : Option Typ) (sₜ : Tst.Stmt Δ Γ ρ),
    Pst.Stmt.ofTst sₜ = sₚ
