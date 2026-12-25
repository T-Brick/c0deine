/- C0deine - TST.Expr
   Expressions, these must be well typed by definition.
   - Thea Brick
 -/
module
public import C0deine.Type.SyntaxTree.Context
public import C0deine.Utils.Operators

namespace C0deine.Tst

open Typ Operators

-- todo move this???
-- @[inline] def UnOp.type : UnOp → Typ
--   | .int _  => .prim .int
--   | .bool _ => .prim .bool

/- TST expressions are similar to the AST expressions but they are also encoded
   with type information such that an ill-typed TST-expression cannot be
   constructed. Another way of thinking about it is that these are both a
   representation of the language and the static rules themselves.

   One difference from the traditional static semantic rules is that we use
   "Fording" in some places. A traditional rule would specify that would have
   some type (e.g. `binopInt : int → int → int`). In our case this can cause
   problems when generating the TST and proving properties about it. So instead
   we allow sub-expressions to be any type, and then later require a proof that
   they are equal/equivalent to the required type (e.g.
   `binopInt : τ₁ → τ₁ = int → τ₂ → τ₂ = int → int`). We are allowing any type,
   so long as it's the correct one ("Any color [...], so long as it's black").
 -/
open Typ.Notation in
public inductive Expr (Δ : GCtx) (Γ : FCtx) : (τ : Typ) → Type where
| num  : (hτ : τ = (int))    → Int32  → Expr Δ Γ τ
| char : (hτ : τ = (char))   → Char   → Expr Δ Γ τ
| str  : (hτ : τ = (string)) → String → Expr Δ Γ τ
| var
  : {τ : Typ}
  → (x : Symbol)
  → Γ.syms x = .some (.var τ)
  → Expr Δ Γ τ
| «true»  : (hτ : τ = (bool))  → Expr Δ Γ τ
| «false» : (hτ : τ = (bool))  → Expr Δ Γ τ
| null    : (hτ : τ = (any *)) → Expr Δ Γ τ
| unopInt
  : (hτ₁ : τ₁.equiv (int))
  → (hτ₂ : τ = (int))
  → (op : UnOp.Int)
  → (e : Expr Δ Γ τ₁)
  → Expr Δ Γ τ
| unopBool
  : (hτ₁ : τ₁.equiv (bool))
  → (hτ₂ : τ = (bool))
  → (op : UnOp.Bool)
  → (e : Expr Δ Γ τ₁)
  → Expr Δ Γ τ
| binopInt
  : (hτ₁ : τ₁ = (int))
  → (hτ₂ : τ₂ = (int))
  → (hτ  : τ  = (int))
  → (op : BinOp.Int)
  → (l : Expr Δ Γ τ₁)
  → (r : Expr Δ Γ τ₂)
  → Expr Δ Γ τ
| binopBool
  : (hτ₁ : τ₁ = (bool))
  → (hτ₂ : τ₂ = (bool))
  → (hτ  : τ  = (bool))
  → (op : BinOp.Bool)
  → (l : Expr Δ Γ τ₁)
  → (r : Expr Δ Γ τ₂)
  → Expr Δ Γ τ
| binopEq
  : (hτ : τ = (bool))
  → (op : BinOp.Cmp)
  → op.isEquality
  → (l : Expr Δ Γ τ₁)
  → (r : Expr Δ Γ τ₂)
  → τ₁.equiv τ₂
  → τ₁.isEqType ∨ τ₂.isEqType
  → Expr Δ Γ τ
| binopCmpInt
  : (hτ₁ : τ₁ = (int))
  → (hτ₂ : τ₂ = (int))
  → (hτ  : τ  = (bool))
  → (op : BinOp.Cmp)
  → ¬op.isEquality
  → (l : Expr Δ Γ τ₁)
  → (r : Expr Δ Γ τ₂)
  → Expr Δ Γ τ
| binopCmpChar
  : (hτ₁ : τ₁ = (char))
  → (hτ₂ : τ₂ = (char))
  → (hτ  : τ = (bool))
  → (op : BinOp.Cmp)
  → ¬op.isEquality
  → (l : Expr Δ Γ τ₁)
  → (r : Expr Δ Γ τ₂)
  → Expr Δ Γ τ
| ternop
  : (hτ₁ : τ₁ = (bool))
  → (hτ : τ = τ₂.intersect τ₃)
  → (cond : Expr Δ Γ τ₁)
  → (tt : Expr Δ Γ τ₂)
  → (ff : Expr Δ Γ τ₃)
  → τ₂.equiv τ₃
  → Expr Δ Γ τ
| app
  : (f : Symbol)
  → Γ.syms f = .some (.func status)
  → (τs : Fin status.type.arity → Typ)
  → (eq : ∀ i, (status.type.argTys i).equiv (τs i))
  → (args : (i : Fin status.type.arity) → Expr Δ Γ (τs i))
  → Expr Δ Γ status.type.retTy
| alloc : (τ : Typ) → Expr Δ Γ (τ*)
| allocArray
  : (hτ₁ : τ₁ = (int))
  → (τ : Typ)
  → Expr Δ Γ τ₁
  → Expr Δ Γ (τ[])
| dot
  : (hτ₁ : τ₁ = (struct s))
  → Expr Δ Γ τ₁
  → (field : Symbol)
  → Δ.struct s = .some ⟨structFields, true⟩
  → structFields field = .some τ
  → Expr Δ Γ τ
| deref
  : (hτ₁ : τ₁ = (τ*))
  → Expr Δ Γ τ₁
  → Expr Δ Γ τ
| index
  : (hτ₁ : τ₁ = (τ[]))
  → (hτ₂ : τ₂ = (int))
  → Expr Δ Γ τ₁
  → Expr Δ Γ τ₂
  → Expr Δ Γ τ
| result
  : Γ.ret = some τ
  → Expr Δ Γ τ
| length
  : (hτ₁ : τ₁ = (τ[]))
  → Expr Δ Γ τ₁
  → Expr Δ Γ (int)

namespace Expr
open Typ.Notation

public inductive Value : Expr Δ Γ τ → Prop where
| num : Value (.num h n)
| char : Value (.char h c)
| str : Value (.str h s)
| «true» : Value (.true h)
| «false» : Value (.false h)
| null : Value (.null h)

/- Assert that P can be folded to some value through every sub-expression -/
public inductive Fold {Δ : GCtx} {Γ : FCtx}
    : (P : (τ : Typ) → α → Expr Δ Γ τ → Option α)
    → α → Expr Δ Γ τ → α → Prop where
| num
  : {a₁ a₂ : α}
  → {hτ : τ = (int)}
  → P τ a₁ ((.num hτ v)) = some a₂
  → Fold P a₁ ((.num hτ v)) a₂
| char
  : {a₁ a₂ : α}
  → {hτ : τ = (char)}
  → P τ a₁ (.char hτ c) = some a₂
  → Fold P a₁ ((.char hτ c)) a₂
| str
  : {a₁ a₂ : α}
  → {hτ : τ = (string)}
  → P _ a₁ (.str hτ s) = some a₂
  → Fold P a₁ ((.str hτ s)) a₂
| var
  : {a₁ a₂ : α}
  → {h : Γ.syms x = .some (.var τ)}
  → P τ a₁ (.var x h) = some a₂
  → Fold P a₁ ((.var x h) : Expr Δ Γ _) a₂
| «true»
  : {a₁ a₂ : α}
  → {hτ : τ = (bool)}
  → P τ a₁ (.true hτ) = some a₂
  → Fold P a₁ (.true hτ) a₂
| «false»
  : {a₁ a₂ : α}
  → {hτ : τ = (bool)}
  → P τ a₁ (.false hτ) = some a₂
  → Fold P a₁ (.false hτ) a₂
| null
  : {a₁ a₂ : α}
  → {hτ : τ = (any *)}
  → P _ a₁ (.null hτ) = some a₂
  → Fold P a₁ (.null hτ) a₂
| unopInt
  : {a₁ a₂ a₃ : α}
  → {e : Expr Δ Γ τ₁}
  → {hτ₁ : τ₁.equiv (int)}
  → {hτ₂ : τ = (int)}
  → Fold P a₁ e a₂
  → P _ a₂ (.unopInt hτ₁ hτ₂ op e) = some a₃
  → Fold P a₁ (.unopInt hτ₁ hτ₂ op e) a₃
| unopBool
  : {a₁ a₂ a₃ : α}
  → {e : Expr Δ Γ τ₁}
  → {hτ₁ : τ₁.equiv (bool)}
  → {hτ₂ : τ = (bool)}
  → Fold P a₁ e a₂
  → P _ a₂ (.unopBool hτ₁ hτ₂ op e) = some a₃
  → Fold P a₁ (.unopBool hτ₁ hτ₂ op e) a₃
| binopInt
  : {a₁ a₂ a₃ a₄ : α}
  → {l : Expr Δ Γ τ₁}
  → {r : Expr Δ Γ τ₂}
  → {hτ₁ : τ₁ = (int)}
  → {hτ₂ : τ₂ = (int)}
  → {hτ  : τ = (int)}
  → Fold P a₁ l a₂
  → Fold P a₂ r a₃
  → P _ a₃ (.binopInt hτ₁ hτ₂ hτ op l r) = some a₄
  → Fold P a₁ (.binopInt hτ₁ hτ₂ hτ op l r) a₄
| binopBool
  : {a₁ a₂ a₃ a₄ : α}
  → {l : Expr Δ Γ τ₁}
  → {r : Expr Δ Γ τ₂}
  → {hτ₁ : τ₁ = (bool)}
  → {hτ₂ : τ₂ = (bool)}
  → {hτ  : τ = (bool)}
  → Fold P a₁ l a₂
  → Fold P a₂ r a₃
  → P _ a₃ (.binopBool hτ₁ hτ₂ hτ op l r) = some a₄
  → Fold P a₁ (.binopBool hτ₁ hτ₂ hτ op l r) a₄
| binopEq
  : {a₁ a₂ a₃ a₄ : α}
  → {hτ : τ = (bool)}
  → Fold P a₁ l a₂
  → Fold P a₂ r a₃
  → P _ a₃ (.binopEq hτ op eq l r h₁ h₂) = some a₄
  → Fold P a₁ (.binopEq hτ op eq l r h₁ h₂) a₄
| binopCmpInt
  : {a₁ a₂ a₃ a₄ : α}
  → {l : Expr Δ Γ τ₁}
  → {r : Expr Δ Γ τ₂}
  → {hτ₁ : τ₁ = (int)}
  → {hτ₂ : τ₂ = (int)}
  → {hτ  : τ = (bool)}
  → Fold P a₁ l a₂
  → Fold P a₂ r a₃
  → P _ a₃ (.binopCmpInt hτ₁ hτ₂ hτ op eq l r) = some a₄
  → Fold P a₁ (.binopCmpInt hτ₁ hτ₂ hτ op eq l r) a₄
| binopCmpChar
  : {a₁ a₂ a₃ a₄ : α}
  → {l : Expr Δ Γ τ₁}
  → {r : Expr Δ Γ τ₂}
  → {hτ₁ : τ₁ = (char)}
  → {hτ₂ : τ₂ = (char)}
  → {hτ  : τ = (bool)}
  → Fold P a₁ l a₂
  → Fold P a₂ r a₃
  → P _ a₃ (.binopCmpChar hτ₁ hτ₂ hτ op eq l r) = some a₄
  → Fold P a₁ (.binopCmpChar hτ₁ hτ₂ hτ op eq l r) a₄
| ternop
  : {a₁ a₂ a₃ a₄ a₅ : α}
  → {cc : Expr Δ Γ τ₁}
  → {tt : Expr Δ Γ τ₂}
  → {ff : Expr Δ Γ τ₃}
  → {hτ₁ : τ₁ = (bool)}
  → {hτ : τ = τ₂.intersect τ₃}
  → Fold P a₁ cc a₂
  → Fold P a₂ tt a₃
  → Fold P a₃ ff a₄
  → P _ a₄ (.ternop hτ₁ hτ cc tt ff h₂) = some a₅
  → Fold P a₁ (.ternop hτ₁ hτ cc tt ff h₂) a₅
| app
  : {a₁ a₂ a₃ : α}
  → {hsig : Γ.syms f = .some (.func status)}
  → {τs : Fin (status.type.arity) → Typ}
  → {eq : ∀ i, (status.type.argTys i).equiv (τs i)}
  → {args : (i : Fin status.type.arity) → Expr Δ Γ (τs i)}
  → (∀ i : Fin status.type.arity, -- nb not sequential nor joins
      Fold P a₁ (args i) a₂ )
  → P _ a₂ (.app f hsig τs eq args) = some a₃
  → Fold P a₁ (.app f hsig τs eq args) a₃
| alloc
  : {a₁ a₂ : α}
  → P _ a₁ (.alloc τ₁) = some a₂
  → Fold P a₁ (.alloc τ₁) a₂
| allocArray
  : {a₁ a₂ a₃ : α}
  → {e : Expr Δ Γ τ₁}
  → {hτ₁ : τ₁ = (int)}
  → Fold P a₁ e a₂
  → P _ a₂ (.allocArray hτ₁ τ e) = some a₃
  → Fold P a₁ (.allocArray hτ₁ τ e) a₃
| dot
  : {a₁ a₂ a₃ : α}
  → {e : Expr Δ Γ τ₁}
  → {hτ₁ : τ₁ = (struct s)}
  → Fold P a₁ e a₂
  → P _ a₂ (.dot hτ₁ e f h₁ h₂) = some a₃
  → Fold P a₁ (.dot hτ₁ e f h₁ h₂) a₃
| deref
  : {a₁ a₂ a₃ : α}
  → {e : Expr Δ Γ τ₁}
  → {hτ₁ : τ₁ = (τ*)}
  → Fold P a₁ e a₂
  → P _ a₂ (.deref hτ₁ e) = some a₃
  → Fold P a₁ (.deref hτ₁ e) a₃
| index
  : {a₁ a₂ a₃ : α}
  → {e : Expr Δ Γ τ₁}
  → {indx : Expr Δ Γ τ₂}
  → {hτ₁ : τ₁ = (τ[])}
  → {hτ₂ : τ₂ = (int)}
  → Fold P a₁ e a₂
  → Fold P a₂ indx a₃
  → P _ a₃ (.index hτ₁ hτ₂ e indx) = some a₄
  → Fold P a₁ (.index hτ₁ hτ₂ e indx) a₄
| result
  : {a₁ a₂ : α}
  → P (τ := τ) a₁ (.result h) = some a₂
  → Fold P a₁ (.result h : Expr Δ Γ τ) a₂
| length
  : {a₁ a₂ a₃ : α}
  → {e : Expr Δ Γ τ₁}
  → {hτ₁ : τ₁ = (τ[])}
  → Fold P a₁ e a₂
  → P _ a₂ (.length hτ₁ e) = some a₃
  → Fold P a₁ (.length hτ₁ e) a₃

@[expose] public def All
    (P : {τ : Typ} → Expr Δ Γ τ → Bool)
    (e : Expr Δ Γ τ)
    : Prop :=
  Expr.Fold (fun _ _ e => if P e then some () else none) () e ()

@[inline] public def onlyInContract : Expr Δ Γ τ → Bool
  | .result _   => .true
  | .length _ _ => .true
  | _           => .false
@[inline] public def hasResult : Expr Δ Γ τ → Bool
  | .result _  => .true
  | _          => .false

@[inline] public def noContract : Expr Δ Γ τ → Bool :=
  .not ∘ onlyInContract
@[inline] public def noResult   : Expr Δ Γ τ → Bool :=
  .not ∘ hasResult

public abbrev NoContract Δ Γ τ := {e : Expr Δ Γ τ // All noContract e}
public abbrev NoResult   Δ Γ τ := {e : Expr Δ Γ τ // All noResult   e}

end Expr

public def Expr.toString : Expr Δ Γ τ → String
  | .num _ v            => s!"({v} : {τ})"
  | .char _ c           => s!"('{c.toString.sanitise}' : {τ})"
  | .str _ s            => s!"(\"{s.sanitise}\" : {τ})"
  | .«true» _           => s!"(true : {τ})"
  | .«false» _          => s!"(false : {τ})"
  | .null _             => s!"(NULL : {τ})"
  | .unopInt _ _ op e  => s!"({op}{Expr.toString e} : {τ})"
  | .unopBool _ _ op e => s!"({op}{Expr.toString e} : {τ})"
  | .binopInt _ _ _ op l r
  | .binopBool _ _ _ op l r
  | .binopEq _ op _ l r _ _
  | .binopCmpInt _ _ _ op _ l r
  | .binopCmpChar _ _ _ op _ l r =>
    s!"({Expr.toString l} {op} {Expr.toString r} : {τ})"
  | .ternop _ _ cc tt ff _ =>
    s!"({Expr.toString cc} ? {Expr.toString tt} : {Expr.toString ff} : {τ})"
  | .app f _ _ _ args =>
    let str_args := ", ".intercalate
      (.ofFn (fun i => Expr.toString (args i)))
    s!"({f}({str_args}) : {τ})"
  | .alloc ty           => s!"(alloc({ty}) : {τ})"
  | .allocArray _ ty e => s!"(alloc_array({ty}, {Expr.toString e}) : {τ})"
  | .var name _         => s!"({name} : {τ})"
  | .dot _ e field _ _  => s!"({Expr.toString e}.{field} : {τ})"
  | .deref _ e          => s!"(*{Expr.toString e} : {τ})"
  | .index _ _ e i      => s!"({Expr.toString e}[{Expr.toString i}] : {τ})"
  | .result _           => s!"(\\result : {τ})"
  | .length _ e         => s!"(\\length {Expr.toString e} : {τ})"

public instance : ToString (Expr Δ Γ τ) := ⟨Expr.toString⟩
