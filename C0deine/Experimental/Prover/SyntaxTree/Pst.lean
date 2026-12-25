module
public import Lean
public import C0deine.Utils.Operators
public import C0deine.Context.Symbol
public import C0deine.Type.Typ
public import C0deine.Type.Tst

namespace C0deine.Pst

open Operators

public inductive Expr
| num : Int32 → Expr
| char : Char → Expr
| str : String → Expr
| var : Symbol → Expr
| «true» : Expr
| «false» : Expr
| null : Expr
| unopInt : UnOp.Int → Typed Expr → Expr
| unopBool : UnOp.Bool → Typed Expr → Expr
| binopInt : BinOp.Int → Typed Expr → Typed Expr → Expr
| binopBool : BinOp.Bool → Typed Expr → Typed Expr → Expr
| binopEq : BinOp.Cmp → Typed Expr → Typed Expr → Expr
| binopCmpInt : BinOp.Cmp → Typed Expr → Typed Expr → Expr
| binopCmpChar : BinOp.Cmp → Typed Expr → Typed Expr → Expr
| ternop : Typed Expr → Typed Expr → Typed Expr → Expr
| app : Symbol → List (Typed Expr) → Expr
| alloc : Typ → Expr
| allocArray : Typ → Typed Expr → Expr
| dot : Typed Expr → Symbol → Expr
| deref : Typed Expr → Expr
| index : Typed Expr → Typed Expr → Expr
| result : Expr
| length : Typed Expr → Expr
deriving Inhabited, Lean.ToExpr

public inductive IsValue : Expr → Prop
| num : IsValue (.num n)
| char : IsValue (.char c)
| str : IsValue (.str s)
| «true» : IsValue (.true)
| «false» : IsValue (.false)
| null : IsValue (.null)

public inductive LValue
| var : Symbol → LValue
| dot : Typed LValue → Symbol → LValue
| deref : Typed LValue → LValue
| index : Typed LValue → Typed Expr → LValue
deriving Inhabited, Lean.ToExpr

public inductive Anno
| requires : Typed Expr → Anno
| ensures : Typed Expr → Anno
| loopInvar : Typed Expr → Anno
| assert : Typed Expr → Anno
deriving Inhabited, Lean.ToExpr

public inductive Stmt
| decl : Typed Symbol → List Stmt → Stmt
| declInit : Typed Symbol → Typed Expr → List Stmt → Stmt
| assignVar : Typed LValue → Typed Expr → Stmt
| assign : Typed LValue → Typed Expr → Stmt
| asnop : Typed LValue → BinOp.Int → Typed Expr → Stmt
| expr : Typed Expr → Stmt
| ite : Typed Expr → List Stmt → List Stmt → Stmt
| while : Typed Expr → List Anno → List Stmt → Stmt
| returnVoid : Stmt
| returnTau : Typed Expr → Stmt
| assert : Typed Expr → Stmt
| error : Typed Expr → Stmt
| anno : Anno → Stmt
deriving Inhabited, Lean.ToExpr

public structure SDef where
  name : Symbol
  fields : List (Typed Symbol)
deriving Inhabited, Repr, Lean.ToExpr

public structure FDecl where
  ret : Option Typ
  name : Symbol
  params : List (Typed Symbol)
  annos : List Anno
deriving Inhabited, Lean.ToExpr

public structure FDef extends FDecl where
  body : List Stmt
deriving Inhabited, Lean.ToExpr

public inductive GDecl
| fdecl : FDecl → GDecl
| fdef : FDef → GDecl
| sdef : SDef → GDecl
deriving Inhabited, Lean.ToExpr

public structure Call where
  name : Symbol
  pure : Bool
deriving Inhabited, Repr, Lean.ToExpr

public structure Prog where
  header : List GDecl
  body : List GDecl
  calls : List Call
  strings : List String
deriving Inhabited, Lean.ToExpr

public def LValue.toExpr : LValue → Expr
| .var x => .var x
| .dot ⟨τ, lv⟩ f => .dot ⟨τ, lv.toExpr⟩ f
| .deref ⟨τ, lv⟩ => .deref ⟨τ, lv.toExpr⟩
| .index ⟨τ₁, lv⟩ e => .index ⟨τ₁, lv.toExpr⟩ e

public def Expr.ofTst : Tst.Expr Δ Γ τ → Typed Expr
| .num _ i => ⟨τ, .num i.toInt.toInt32⟩
| .char _ c => ⟨τ, .char c⟩
| .str _ s => ⟨τ, .str s⟩
| .var x _ => ⟨τ, .var x⟩
| .true _ => ⟨τ, .true⟩
| .false _ => ⟨τ, .false⟩
| .null _ => ⟨τ, .null⟩
| .unopInt _ _ op e => ⟨τ, .unopInt op (ofTst e)⟩
| .unopBool _ _ op e => ⟨τ, .unopBool op (ofTst e)⟩
| .binopInt _ _ _ op l r => ⟨τ, .binopInt op (ofTst l) (ofTst r)⟩
| .binopBool _ _ _ op l r => ⟨τ, .binopBool op (ofTst l) (ofTst r)⟩
| .binopEq _ op _ l r _ _ => ⟨τ, .binopEq op (ofTst l) (ofTst r)⟩
| .binopCmpInt _ _ _ op _ l r => ⟨τ, .binopCmpInt op (ofTst l) (ofTst r)⟩
| .binopCmpChar _ _ _ op _ l r => ⟨τ, .binopCmpChar op (ofTst l) (ofTst r)⟩
| .ternop _ _ c t f _ => ⟨τ, .ternop (ofTst c) (ofTst t) (ofTst f)⟩
| .app (status:=status) _f _ _ _ args =>
    panic! "Currently, cannot convert function call"
| .alloc τ' => ⟨τ, .alloc τ'⟩
| .allocArray _ τ' e => ⟨τ, .allocArray τ' (ofTst e)⟩
| .dot _ e f _ _ => ⟨τ, .dot (ofTst e) f⟩
| .deref _ e => ⟨τ, .deref (ofTst e)⟩
| .index _ _ a i => ⟨τ, .index (ofTst a) (ofTst i)⟩
| .result _ => ⟨τ, .result⟩
| .length _ e => ⟨τ, .length (ofTst e)⟩

public def LValue.ofTst : Tst.LValue Δ Γ τ → Typed LValue
| .var x _ => ⟨τ, .var x⟩
| .dot _ lv field _ _ => ⟨τ, .dot (LValue.ofTst lv) field⟩
| .deref _ lv => ⟨τ, .deref (LValue.ofTst lv)⟩
| .index _ _ a i => ⟨τ, .index (LValue.ofTst a) (Expr.ofTst i.val)⟩

public def Anno.ofTst : Tst.Anno Δ Γ → Anno
| .requires _ e   => .requires (Expr.ofTst e.val)
| .ensures _ e    => .ensures (Expr.ofTst e)
| .loopInvar _ e => .loopInvar (Expr.ofTst e.val)
| .assert _ e     => .assert (Expr.ofTst e.val)

public partial def Stmt.ofTst : Tst.Stmt Δ Γ ρ → Stmt
| .decl name _ body => .decl name (body.toList.map (Stmt.ofTst))
| .declInit name init _ _ body => .declInit name (Expr.ofTst init.val) (body.toList.map (Stmt.ofTst))
| .assignVar l _ r _ => .assignVar (LValue.ofTst l) (Expr.ofTst r.val)
| .assign l _ r _ => .assign (LValue.ofTst l) (Expr.ofTst r.val)
| .asnop _ _ l op r => .asnop (LValue.ofTst l) op (Expr.ofTst r.val)
| .expr e => .expr (Expr.ofTst e.val)
| .ite _ c t f => .ite (Expr.ofTst c.val) (t.toList.map (Stmt.ofTst)) (f.toList.map (Stmt.ofTst))
| .while _ c annos body => .while (Expr.ofTst c.val) (annos.map (Anno.ofTst ·.val)) (body.toList.map (Stmt.ofTst))
| .returnVoid _ => .returnVoid
| .returnTau _ e => .returnTau (Expr.ofTst e.val)
| .assert _ e => .assert (Expr.ofTst e.val)
| .error _ e => .error (Expr.ofTst e.val)
| .anno a => .anno (Anno.ofTst a.val)

public def SDef.ofTst : Tst.SDef → SDef
| ⟨name, field⟩ => ⟨name, field⟩

public def FDecl.ofTst : Tst.FDecl Δ → FDecl
| {ret, name, params, annos, ..} =>
    { ret, name, params, annos := annos.map (Anno.ofTst ·.val)}

public def FDef.ofTst : Tst.FDef Δ → FDef
| {ret, name, params, annos, body, ..} =>
    { ret, name, params,
      annos := annos.map (Anno.ofTst ·.val),
      body := body.toList.map (Stmt.ofTst)
    }

public def Gdecl.ofTst : Tst.GDecl Δ₁ Δ₂ → GDecl
| .fdecl f => .fdecl (FDecl.ofTst f)
| .fdef f => .fdef (FDef.ofTst f)
| .sdef s => .sdef (SDef.ofTst s)

-- TODO!!!
public def Prog.ofTst : Tst.Prog → Prog
| { header, body, strings, .. } => {
    header := []
    body := []
    calls := []
    strings := strings
  }

mutual
public partial def Expr.toString : Expr → String
| .num i => s!"{i}"
| .char c => s!"'${c}'"
| .str s => s!"\"${s}\""
| .var x => s!"{x}"
| .«true» => "true"
| .«false» => "false"
| .null => "null"
| .unopInt op i => s!"{op} {typedToString i}"
| .unopBool op b => s!"{op} {typedToString b}"
| .binopInt op l r => s!"{typedToString l} {op} {typedToString r}"
| .binopBool op l r => s!"{typedToString l} {op} {typedToString r}"
| .binopEq op l r => s!"{typedToString l} {op} {typedToString r}"
| .binopCmpInt op l r => s!"{typedToString l} {op} {typedToString r}"
| .binopCmpChar op l r => s!"{typedToString l} {op} {typedToString r}"
| .ternop c t f => s!"{typedToString c} ? {typedToString t} : {typedToString f}"
| .app f args => s!"{f}({args.map typedToString |>.concat ", "})"
| .alloc τ => s!"alloc({τ})"
| .allocArray τ i => s!"alloc_array({τ}, {typedToString i})"
| .dot e f => s!"{typedToString e}.{f}"
| .deref e => s!"{typedToString e}"
| .index a i => s!"{typedToString a}[{typedToString i}]"
| .result => s!"\\result"
| .length e => s!"\\length({typedToString e})"

public partial def Expr.typedToString (texpr : Typed Expr) : String :=
  s!"({Expr.toString texpr.data} : {texpr.type})"
end

public instance : ToString Expr := ⟨Expr.toString⟩
public instance : ToString (Typed Expr) := ⟨Expr.typedToString⟩
public instance : Repr Expr := ⟨fun e _ => Expr.toString e⟩
public instance : Repr (Typed Expr) := ⟨fun te _ => Expr.typedToString te⟩

public def Expr.toTst (τ : Typ) (e : Expr) : Except String (Tst.Expr Δ Γ τ) := do
  match (dependent := true) τ, e with
  | .prim .int, .num i => return .num rfl i
  | .prim .char, .char c => return .char rfl c
  | .prim .string, .str s => return .str rfl s
  | τ, .var x =>
    if h : Γ.syms x = some (.var τ) then
      return .var x h
    else throw s!"variable not defined ${x} or does not have type ${τ}"
  | .prim .bool, .true => return .true rfl
  | .prim .bool, .false => return .false rfl
  | .mem (.pointer .any), .null => return .null rfl -- is this correct?
  | .prim .int, .unopInt op ⟨.prim .int, e⟩ =>
    return .unopInt rfl rfl op (← e.toTst (.prim .int))
  | .prim .bool, .unopBool op ⟨.prim .bool, e⟩ =>
    return .unopBool rfl rfl op (← e.toTst (.prim .bool))
  | .prim .int, .binopInt op ⟨.prim .int, l⟩ ⟨.prim .int, r⟩ =>
    return .binopInt rfl rfl rfl op (← l.toTst (.prim .int)) (← r.toTst (.prim .int))
  | .prim .bool, .binopBool op ⟨.prim .bool, l⟩ ⟨.prim .bool, r⟩ =>
    return .binopBool rfl rfl rfl op (← l.toTst (.prim .bool)) (← r.toTst (.prim .bool))
  | .prim .bool, .binopEq op ⟨τl, l⟩ ⟨τr, r⟩ =>
    if h₁ : op.isEquality then
      if h₂ : τl.equiv τr then
        if h₃ : τl.isEqType ∨ τr.isEqType then
          return .binopEq rfl op h₁ (← l.toTst τl) (← r.toTst τr) h₂ h₃
        else throw s!"binopEq sides must be an equality type"
      else throw s!"binopEq sides do not have equivalent types"
    else throw s!"binopEq operator ${op} is not an equality operator"
  | .prim .bool, .binopCmpInt op ⟨.prim .int, l⟩ ⟨.prim .int, r⟩ =>
    if h : ¬op.isEquality then
      return .binopCmpInt rfl rfl rfl op h (← l.toTst (.prim .int)) (← r.toTst (.prim .int))
    else throw s!"binopCmpInt operator ${op} is an equality operator"
  | .prim .bool, .binopCmpChar op ⟨.prim .char, l⟩ ⟨.prim .char, r⟩ =>
    if h : ¬op.isEquality then
      return .binopCmpChar rfl rfl rfl op h (← l.toTst (.prim .char)) (← r.toTst (.prim .char))
    else throw s!"binopCmpChar operator ${op} is an equality operator"
  | τ, .ternop ⟨.prim .bool, c⟩ ⟨τt, t⟩ ⟨τf, f⟩ => do
    if h₁ : τ = τt.intersect τf then
      if h₂ : τt.equiv τf then
        return .ternop rfl h₁ (← c.toTst (.prim .bool)) (← t.toTst τt) (← f.toTst τf) h₂
      else throw s!"ternop branches not equivalent type"
    else throw "ternop result type doesn't equal intersection of branches"
  | _, .app _f _args => throw "app not implemented"
  | .mem (.pointer τ), .alloc τ' =>
    if τ = τ' then
      return .alloc τ
    else throw "alloc type is not equal"
  | .mem (.array τ), .allocArray τ' ⟨.prim .int, e⟩ =>
    if τ = τ' then
      return .allocArray rfl τ (← e.toTst (.prim .int))
    else throw "allocArray type is not equal"
  | τ, .dot ⟨.mem (.struct s), e⟩ f =>
    match h₁ : Δ.struct s with
    | .some ⟨struct_fields, Bool.true⟩ =>
      if h₂ : struct_fields f = .some τ then
        return .dot rfl (← e.toTst (.mem (.struct s))) f h₁ h₂
      else throw s!"dot expr does not have field ${f} in struct ${s}"
    | .some ⟨_, Bool.false⟩ =>
      throw s!"dot expr type, struct ${s}, isn't defined yet"
    | .none =>
      throw s!"dot expr type is an unknown struct ${s}"
  | τ, .deref ⟨.mem (.pointer τ'), e⟩ =>
    if τ = τ' then
      return .deref rfl (← e.toTst (.mem (.pointer τ)))
    else throw "deref type is not equal"
  | τ, .index ⟨.mem (.array τ'), a⟩ ⟨.prim .int, i⟩ =>
    if τ = τ' then
      return .index rfl rfl (← a.toTst (.mem (.array τ))) (← i.toTst (.prim .int))
    else throw "index type is not equal"
  | τ, .result =>
    if h : Γ.ret = some τ then
      return .result h
    else throw "result type does not match return type"
  | .prim .int, .length ⟨.mem (.array τ'), a⟩ =>
    if τ = τ' then
      return .length rfl (← a.toTst (.mem (.array τ)))
    else throw "length type is not equal"
  | _, _ =>
    throw s!"could not build a TST expr from the provided type and PST {e} : {τ}"

public def Expr.toTstNoContract (τ : Typ) (e : Expr) : Except String (Tst.Expr.NoContract Δ Γ τ) := do
  let tst ← e.toTst τ
  -- todo actually check that no contracts are used
  return ⟨tst, sorry⟩

public def Expr.toTstNoResult (τ : Typ) (e : Expr) : Except String (Tst.Expr.NoResult Δ Γ τ) := do
  let tst ← e.toTst τ
  -- todo actually check that no results are used
  return ⟨tst, sorry⟩

public def LValue.toTst (τ : Typ) (l : LValue) : Except String (Tst.LValue Δ Γ τ) := do
  match (dependent := true) τ, l with
  | τ, .var x =>
    if h : Γ.syms x = some (.var τ) then
      return .var x h
    else throw s!"variable not defined ${x} or does not have type ${τ}"
  | τ, .dot ⟨.mem (.struct s), e⟩ f =>
    match h₁ : Δ.struct s with
    | .some ⟨struct_fields, Bool.true⟩ =>
      if h₂ : struct_fields f = .some τ then
        return .dot rfl (← e.toTst (.mem (.struct s))) f h₁ h₂
      else throw s!"dot expr does not have field ${f} in struct ${s}"
    | .some ⟨_, Bool.false⟩ =>
      throw s!"dot expr type, struct ${s}, isn't defined yet"
    | .none =>
      throw s!"dot expr type is an unknown struct ${s}"
  | τ, .deref ⟨.mem (.pointer τ'), e⟩ =>
    if τ = τ' then
      return .deref rfl (← e.toTst (.mem (.pointer τ)))
    else throw "deref type is not equal"
  | τ, .index ⟨.mem (.array τ'), a⟩ ⟨.prim .int, i⟩ =>
    if τ = τ' then
      return .index rfl rfl (← a.toTst (.mem (.array τ))) (← i.toTstNoContract (.prim .int))
    else throw "index type is not equal"
  | _, _ =>
    throw s!"could not build a TST from the provided type and PST lvalue"

public def Anno.toTst (a : Anno) : Except String (Tst.Anno Δ Γ) := do
  match a with
  | .requires ⟨.prim .bool, e⟩    => return .requires rfl (← e.toTstNoResult (.prim .bool))
  | .ensures ⟨.prim .bool, e⟩     => return .ensures rfl (← e.toTst (.prim .bool))
  | .loopInvar ⟨.prim .bool, e⟩  => return .loopInvar rfl (← e.toTstNoResult (.prim .bool))
  | .assert ⟨.prim .bool, e⟩      => return .assert rfl (← e.toTstNoResult (.prim .bool))
  | _ => throw "type of anno expression is not bool"

public def Anno.Function.toTst (a : Anno) : Except String (Tst.Anno.Function Δ Γ) := do
  let res ← Anno.toTst a
  if h : Tst.Anno.function res then return ⟨res, h⟩
  else throw "expected a function annotation"

public partial def Stmt.toTst (Γ : Tst.FCtx) (s : Stmt) : Except String (Tst.Stmt Δ Γ ρ) := do
  match s with
  | .decl x body =>
    let Γ' := Γ.updateVar x.data x.type
    let newBody ← body.foldlM (fun acc s => do return (← s.toTst Γ') :: acc) []
    return .decl x rfl (Tst.Stmt.List.ofList newBody.reverse)
  | .declInit x ⟨τ, e⟩ body =>
    let Γ' := Γ.updateVar x.data x.type
    let tstBody ← body.foldlM (fun acc s => do return (← s.toTst Γ') :: acc) []
    let tstExpr ← e.toTstNoContract τ
    if h : x.type.equiv τ then
      return .declInit x tstExpr h rfl (Tst.Stmt.List.ofList tstBody.reverse)
    else throw "assignVar and init expr types do not match"
  | .assignVar ⟨τl, l⟩ ⟨τe, e⟩ =>
    let tstLval ← l.toTst τl
    let tstExpr ← e.toTstNoContract τe
    if h₁ : tstLval.isVar then
      if h₂ : τl.equiv τe then
        return .assignVar tstLval h₁ tstExpr h₂
      else throw "assignVar lval and expr types not equiv"
    else throw "assignVar lval is not a var"
  | .assign ⟨τl, l⟩ ⟨τe, e⟩ =>
    let tstLval ← l.toTst τl
    let tstExpr ← e.toTstNoContract τe
    if h₁ : ¬tstLval.isVar then
      if h₂ : τl.equiv τe then
        return .assign tstLval h₁ tstExpr h₂
      else throw "assign lval and expr types not equiv"
    else throw "assign lval is a var"
  | .asnop ⟨.prim .int, l⟩ op ⟨.prim .int, e⟩ =>
    let tstLval ← l.toTst (.prim .int)
    let tstExpr ← e.toTstNoContract (.prim .int)
    return .asnop rfl rfl tstLval op tstExpr
  | .expr ⟨τe, e⟩ =>
    return .expr (← e.toTstNoContract τe)
  | .ite ⟨.prim .bool, c⟩ t f =>
    let tstCond ← c.toTstNoContract (.prim .bool)
    let tstTrue ← t.foldlM (fun acc s => do return (← s.toTst Γ) :: acc) []
    let tstFalse ← f.foldlM (fun acc s => do return (← s.toTst Γ) :: acc) []
    return .ite rfl tstCond
      (Tst.Stmt.List.ofList tstTrue.reverse)
      (Tst.Stmt.List.ofList tstFalse.reverse)
  | .while ⟨.prim .bool, c⟩ annos body =>
    let tstCond ← c.toTstNoContract (.prim .bool)
    let tstAnnos ← annos.foldlM (s := List (Tst.Anno.Loop Δ Γ)) (fun acc a => do
        let tst ← a.toTst
        if h : tst.loop then
          return ⟨tst, h⟩ :: acc
        else throw "while annotations must only be loop invariant"
      ) []
    let tstBody ← body.foldlM (fun acc s => do return (← s.toTst Γ) :: acc) []
    return .while rfl tstCond (tstAnnos.reverse) (Tst.Stmt.List.ofList tstBody.reverse)
  | .returnVoid =>
    if h : ρ.isNone then
      return .returnVoid h
    else throw s!"returnVoid but function has return type ${ρ}"
  | .returnTau ⟨τe, e⟩ =>
    let tst ← e.toTstNoContract τe
    if h : Typ.equivOpt ρ (some τe) then
      return .returnTau h tst
    else throw "returnTau expression type not same as return type"
  | .assert ⟨.prim .bool, e⟩ =>
    return .assert rfl (← e.toTstNoContract (.prim .bool))
  | .error ⟨.prim .string, e⟩ =>
    return .error rfl (← e.toTstNoContract (.prim .string))
  | .anno a =>
    let tstAnno ← a.toTst
    if h : tstAnno.free then
      return .anno ⟨tstAnno, h⟩
    else throw "can only use assert annotations in statements"
  | _ => throw "could not build a TST from the provided type and PST stmt"

public def SDef.toTst : SDef → Tst.SDef
| ⟨name, field⟩ => ⟨name, field⟩

public def FDecl.toTst : FDecl → Except String (Tst.FDecl Δ)
| { ret, name, params, annos } => do
    return {
      ret
      name
      params
      annos := ← annos.mapM (Anno.Function.toTst ·)
      startingFCtx := Tst.FCtx.init Δ ret params
      annos_initialised := sorry
    }

public def FDef.toTst : FDef → Except String (Tst.FDef Δ)
| { ret, name, params, annos, body } => do
    let startingFCtx := Tst.FCtx.init Δ ret params
    let Γ := startingFCtx.addFunc name (Typ.flattenOpt ret) params
    return {
      ret,
      name,
      params,
      annos := ← annos.mapM (Anno.Function.toTst ·),
      body := .ofList <| ← body.mapM (Stmt.toTst Γ)
      startingFCtx
      annos_initialised := sorry
      endingInitialiser := sorry
      body_initialised := sorry
      body_returns := sorry
    }
