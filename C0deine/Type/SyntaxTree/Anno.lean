/- C0deine - TST.Anno
   Annotations help with reasoning about C0 code. Structurally enforced to be
   well typed.
   - Thea Brick
 -/
module
public import C0deine.Type.SyntaxTree.Expr

namespace C0deine.Tst

open Typ

open Typ.Notation in
public inductive Anno (Δ : GCtx) (Γ : FCtx) : Type
| requires  : τ = (bool) → Expr.NoResult Δ Γ τ → Anno Δ Γ
| ensures   : τ = (bool) → Expr          Δ Γ τ → Anno Δ Γ
| loopInvar : τ = (bool) → Expr.NoResult Δ Γ τ → Anno Δ Γ
| assert    : τ = (bool) → Expr.NoResult Δ Γ τ → Anno Δ Γ

-- only requires/ensures can annotate functions
@[inline, reducible, expose]
public def Anno.function : Anno Δ Γ → Bool
  | .requires _ _   => true
  | .ensures _ _    => true
  | .loopInvar _ _ => false
  | .assert _ _     => false

-- only loopInvariant and assert can annotate loops
@[inline, reducible, expose]
public def Anno.loop : Anno Δ Γ  → Bool
  | .requires _ _  => false
  | .ensures _ _   => false
  | .loopInvar _ _ => true
  | .assert _ _    => false -- see language deviation

-- only assert can be not attatched to a loop/function
@[inline, reducible, expose]
public def Anno.free : Anno Δ Γ  → Bool
  | .requires _ _  => false
  | .ensures _ _   => false
  | .loopInvar _ _ => false
  | .assert _ _    => true

public abbrev Anno.Loop     Δ Γ := {a : Anno Δ Γ  // Anno.loop     a}
public abbrev Anno.Function Δ Γ := {a : Anno Δ Γ  // Anno.function a}
public abbrev Anno.Free     Δ Γ := {a : Anno Δ Γ  // Anno.free     a}

-- todo should we check annotation too? is that useful?
open Typ.Notation in
public inductive Anno.Fold
    : (P : (τ : Typ) → α → Expr Δ Γ τ → Option α)
    → α → Anno Δ Γ → α → Prop
| requires
  : {a₁ a₂ : α}
  → {hτ : τ = (bool)}
  → {e : Expr.NoResult Δ Γ τ}
  → Expr.Fold P a₁ e.val a₂
  → Anno.Fold P a₁ (.requires hτ e) a₂
| ensures
  : {a₁ a₂ : α}
  → {hτ : τ = (bool)}
  → {e : Expr Δ Γ τ}
  → Expr.Fold P a₁ e a₂
  → Anno.Fold P a₁ (.ensures hτ e) a₂
| loopInvar
  : {a₁ a₂ : α}
  → {hτ : τ = (bool)}
  → {e : Expr.NoResult Δ Γ τ}
  → Expr.Fold P a₁ e.val a₂
  → Anno.Fold P a₁ (.loopInvar hτ e) a₂
| assert
  : {a₁ a₂ : α}
  → {hτ : τ = (bool)}
  → {e : Expr.NoResult Δ Γ τ}
  → Expr.Fold P a₁ e.val a₂
  → Anno.Fold P a₁ (.assert hτ e) a₂

public inductive Anno.List.Fold
    : (P : (τ : Typ) → α → Expr Δ Γ τ → Option α)
    → α → List (Anno Δ Γ) → α → Prop
| nil : Anno.List.Fold P a [] a
| cons
  : Anno.Fold P a₁ anno a₂
  → Anno.List.Fold P a₂ annos a₃
  → Anno.List.Fold P a₁ (anno :: annos) a₃

public def Anno.toString : Anno Δ Γ → String
  | .requires _ e  => s!"//@requires {e}"
  | .ensures _ e   => s!"//@ensures {e}"
  | .loopInvar _ e => s!"//@loop_invariant {e}"
  | .assert _ e    => s!"//@assert {e}"
public instance : ToString (Anno Δ Γ) := ⟨Anno.toString⟩
public def Anno.listToString : List (Anno Δ Γ) → String
  | [] => ""
  | as => String.intercalate "\n  " (as.map Anno.toString) ++ "\n  "
public instance : ToString (List (Anno Δ Γ)) := ⟨Anno.listToString⟩
public instance : ToString (List (Anno.Function Δ Γ)) :=
  ⟨Anno.listToString ∘ .map (·.val)⟩
public instance : ToString (List (Anno.Loop Δ Γ)) :=
  ⟨Anno.listToString ∘ .map (·.val)⟩
public instance : ToString (List (Anno.Free Δ Γ)) :=
  ⟨Anno.listToString ∘ .map (·.val)⟩
