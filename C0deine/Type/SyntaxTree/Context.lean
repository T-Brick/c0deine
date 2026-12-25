/- C0deine - TST.Context
   Utilies for implementing the TST, specifically different contexts.
   - Thea Brick
 -/
module
public import C0deine.Type.Typ

namespace C0deine.Tst

open Typ

public structure FuncSig where
  arity  : Nat
  argTys : Fin arity → Typ
  retTy  : Typ    -- use .any if void
deriving Inhabited, DecidableEq

public structure Status.Func where
  type    : FuncSig
  defined : Bool
deriving Inhabited, DecidableEq

public structure Status.Struct where
  fields  : Symbol → Option Typ
  defined : Bool
deriving Inhabited

public inductive Status.Symbol
| var   (v : Typ)
| func  (f : Status.Func)
| alias (t : Typ)
deriving Inhabited, DecidableEq

-- use Status.Symbol to prevent collisions with funcs/tydefs
public structure FCtx where
  syms : Symbol → Option Status.Symbol
  ret  : Option Typ
deriving Inhabited

public instance : EmptyCollection FCtx := ⟨fun _ => none, none⟩

public def FCtx.update (Γ : FCtx) (x : Symbol) (s : Status.Symbol) : FCtx :=
  { Γ with syms := Function.update Γ.syms x (some s) }
public def FCtx.updateVar (Γ : FCtx) (x : Symbol) (τ : Typ) : FCtx :=
  Γ.update x (.var τ)
public def FCtx.updateFunc
    (Γ : FCtx) (x : Symbol) (s : Status.Func) : FCtx :=
  Γ.update x (.func s)
public def FCtx.ofParams
    (ret : Option Typ) (params : List (Typed Symbol)) : FCtx :=
  ⟨(params.map (fun p => (p.data, .var p.type))).toMap, ret⟩
public def FCtx.addFunc
    (Γ : FCtx) (f : Symbol) (retTy : Typ) (params : List (Typed Symbol))
    : FCtx :=
  let params_Γ := FCtx.ofParams retTy params
  let args := fun i => params.get i |>.type
  let status := ⟨⟨params.length, args, retTy⟩, true⟩
  ⟨ fun x => -- re-add params bc they shadow the function definition
      match params_Γ.syms x with
      | some status => some status
      | none => if x = f then some (.func status) else Γ.syms x
  , retTy
  ⟩

public structure GCtx where
  symbols : Symbol → Option Status.Symbol := fun _ => none
  struct  : Symbol → Option Status.Struct := fun _ => none
deriving Inhabited

public def FCtx.init
    (Δ : GCtx)
    (ret : Option Typ)
    (params : List (Typed Symbol))
    : FCtx :=
  let params_Γ := FCtx.ofParams ret params
  ⟨ fun x =>
      match params_Γ.syms x with
      | some status => some status
      | none => Δ.symbols x
  , ret
  ⟩
