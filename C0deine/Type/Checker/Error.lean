/- C0deine - Type.Checker.Error
   Definitions for returning type checking errors. These definitions are
   exposed outside the typechecker. Type.Checker.Context defines helper
   functions for making errors that are not exposed outside the typechecker.
   - Thea Brick
 -/
module
public import C0deine.Ast.Ast
public import C0deine.Type.Tst

namespace C0deine.Typechecker

public structure Error.TExpr where
  Δ : Tst.GCtx
  Γ : Tst.FCtx
  τ : Typ
  e : Tst.Expr Δ Γ τ

public structure Error where
  message : String
  expression : Option ((Ast.Expr ⊕ Error.TExpr) ⊕ Ast.LValue)
  statement : Option Ast.Stmt
  function : Option Symbol
deriving Inhabited

public def Error.toString (err : Error) : String :=
  let funcMsg :=
    match err.function with
    | some f => s!" in function '{f}'"
    | none => ""
  let eMsg :=
    match err.expression with
    | some (.inl <| .inr d) => s!"in expression {d.e} with type {d.τ}\n  "
    | some (.inl <| .inl e) => s!"in expression {e}\n  "
    | some (.inr lv)        => s!"in lvalue {lv}\n  "
    | none                  => s!""
  let sMsg :=
    match err.statement with
    | some s => s!"at statement '{s.toPrettyString}'\n  "
    | none => s!""
  s!"Type error occurred{funcMsg}\n  {sMsg}{eMsg}  {err.message}"

public instance : ToString Error := ⟨Error.toString⟩
