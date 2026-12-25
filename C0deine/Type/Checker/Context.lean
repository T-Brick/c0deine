/- C0deine - Type.Checker.Context
   Contexts, Error, and other utilities for typechecking
   - Thea Brick
 -/
module
public import C0deine.Type.Checker.Error
public import C0deine.Ast.Ast
public import C0deine.Type.Tst

namespace C0deine.Typechecker

public structure FuncType where
  ret : Option Typ
  args : List Typ

public structure Status.Var where
  type        : Typ
  initialised : Bool

public structure Status.Func where
  type    : FuncType
  defined : Bool

public structure Status.Struct where
  fields  : Symbol.Map Typ
  defined : Bool

public inductive Status.Symbol
| var   (v : Status.Var)
| func  (f : Status.Func)
| alias (type : Typ)

@[expose] public def SymbolTable := Symbol.Map Status.Symbol
@[expose] public def StructTable := Symbol.Map Status.Struct

public class Ctx (α : Type) where
  symbols    : α → SymbolTable
  structs    : α → StructTable
  calls      : α → Tst.Calls
  strings    : α → List String

public structure FuncCtx where
  name       : Symbol
  symbols    : SymbolTable
  structs    : StructTable
  calls      : Tst.Calls
  strings    : List String
  ret_type   : Option Typ
  returns    : Bool
public instance : Ctx FuncCtx where
  symbols    := FuncCtx.symbols
  structs    := FuncCtx.structs
  calls      := FuncCtx.calls
  strings    := FuncCtx.strings

public structure GlobalCtx where
  symbols    : SymbolTable
  structs    : StructTable
  calls      : Tst.Calls
  funcCalls  : Symbol.Map Tst.Calls
  strings    : List String

public instance : Ctx GlobalCtx where
  symbols    := GlobalCtx.symbols
  structs    := GlobalCtx.structs
  calls      := GlobalCtx.calls
  strings    := GlobalCtx.strings


-- defaults to not returning
public def GlobalCtx.toFuncCtx
    (name : Symbol)
    (ret : Option Typ)
    (ctx : GlobalCtx)
    : FuncCtx :=
  { name     := name
  , symbols  := ctx.symbols
  , structs  := ctx.structs
  , calls    := ctx.calls
  , strings  := ctx.strings
  , ret_type := ret
  , returns  := false
  }

public def FuncCtx.toGlobalCtx (ctx : FuncCtx) : GlobalCtx :=
  { symbols   := ctx.symbols
  , structs   := ctx.structs
  , calls     := ctx.calls
  , funcCalls := Std.HashMap.emptyWithCapacity.insert ctx.name ctx.calls
  , strings   := ctx.strings
  }

-- joins two contexts together, assuming non-variables are the same
public def FuncCtx.join (ctx1 ctx2 : FuncCtx) : FuncCtx :=
  let returns := ctx1.returns && ctx2.returns
  let calls := ctx1.calls.merge ctx2.calls
  let intersect :=
    fun var status =>
      match status, ctx2.symbols.get? var with
      | .var v1, some (.var v2) =>
        some (.var ⟨v1.type, v1.initialised && v2.initialised⟩)
      | _, none => none
      | _, _    => some status
  let symbols := ctx1.symbols.filterMap intersect
  let strings := ctx1.strings ∪ ctx2.strings
  { name     := ctx1.name
  , symbols  := symbols
  , structs  := ctx1.structs
  , calls    := calls
  , strings  := strings
  , ret_type := ctx1.ret_type
  , returns  := returns
  }

namespace Error

@[inline] public def func (name : Symbol) (message : String) : Error :=
  ⟨message, none, none, some name⟩

@[inline] public def stmt (stmt : Ast.Stmt) (message : String) : Error :=
  ⟨message, none, some stmt, none⟩

@[inline] public def expr (expr : Ast.Expr) (message : String) : Error :=
  ⟨message, some (.inl <| .inl expr), none, none⟩
@[inline] public def texpr
    (expr : Tst.Expr Δ Γ τ)
    (message : String)
    : Error :=
  ⟨message, some (.inl <| .inr ⟨Δ, Γ, τ, expr⟩), none, none⟩

@[inline] public def noContract
    (texpr : Tst.Expr Δ Γ τ)
    (_np : ¬(Tst.Expr.noContract texpr))
    : Error :=
  Error.texpr texpr <| "Expression can only occur in contracts"

@[inline] public def noResult
    (texpr : Tst.Expr Δ Γ τ)
    (_np : ¬(Tst.Expr.noResult texpr))
    : Error :=
  Error.texpr texpr <| "Result expression can only occur in ensures clauses"

@[inline] public def lval (lv : Ast.LValue) (message : String) : Error :=
  ⟨message, some (.inr lv), none, none⟩

@[inline] public def msg (message : String) : Error :=
  ⟨message, none, none, none⟩

end Error
