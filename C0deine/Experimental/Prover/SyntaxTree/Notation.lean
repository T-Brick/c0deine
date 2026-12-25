module
public import Lean
public import C0deine.Experimental.Prover.SyntaxTree.Pst
public meta import C0deine.AuxDefs

namespace C0deine.Pst.Notation

declare_syntax_cat c0_symbol
scoped syntax ident : c0_symbol
scoped syntax "c0_symbol% " c0_symbol : term

declare_syntax_cat c0_type
scoped syntax "int"                          : c0_type
scoped syntax "bool"                         : c0_type
scoped syntax "char"                         : c0_type
scoped syntax "string"                       : c0_type
scoped syntax "any"                          : c0_type
scoped syntax "any" ppHardSpace "*"          : c0_type
scoped syntax c0_type ppHardSpace "*"        : c0_type
scoped syntax c0_type "[]"                   : c0_type
scoped syntax "struct" ppHardSpace c0_symbol : c0_type
scoped syntax "c0_type% " c0_type            : term

declare_syntax_cat c0_tsymbol -- typed symbol, used in decls
scoped syntax:40 ppRealFill(c0_symbol:40 " :ₛ " c0_type:41) : c0_tsymbol
scoped syntax:40 "(" c0_tsymbol ")" : c0_tsymbol
scoped syntax "c0_tsymbol% " c0_tsymbol : term

declare_syntax_cat c0_binopInt
scoped syntax " + "  : c0_binopInt
scoped syntax " - "  : c0_binopInt
scoped syntax " * "  : c0_binopInt
scoped syntax " / "  : c0_binopInt
scoped syntax " % "  : c0_binopInt
scoped syntax " & "  : c0_binopInt
scoped syntax " | "  : c0_binopInt
scoped syntax " ^ "  : c0_binopInt
scoped syntax " >> " : c0_binopInt
scoped syntax " << " : c0_binopInt

declare_syntax_cat c0_expr
declare_syntax_cat c0_texpr
declare_syntax_cat c0_args

/- TODO: make the precedences make sense -/
scoped syntax "(" c0_expr ")" : c0_expr
scoped syntax num : c0_expr
scoped syntax Lean.Parser.charLit : c0_expr
scoped syntax str : c0_expr
scoped syntax c0_symbol : c0_expr
scoped syntax "true" : c0_expr
scoped syntax "false" : c0_expr
scoped syntax "null" : c0_expr
scoped syntax:20 "~" c0_texpr:20 : c0_expr
scoped syntax:20 "-" c0_texpr:20 : c0_expr
scoped syntax:20 "!" c0_texpr:20 : c0_expr
scoped syntax:30 c0_texpr:30 c0_binopInt c0_texpr:31 : c0_expr
scoped syntax:30 c0_texpr:30 " && " c0_texpr:31 : c0_expr
scoped syntax:30 c0_texpr:30 " || " c0_texpr:31 : c0_expr
scoped syntax:30 c0_texpr:30 " == " c0_texpr:31 : c0_expr
scoped syntax:30 c0_texpr:30 " != " c0_texpr:31 : c0_expr
scoped syntax:30 c0_texpr:30 " <ᵢ " c0_texpr:31 : c0_expr
scoped syntax:30 c0_texpr:30 " <=ᵢ " c0_texpr:31 : c0_expr
scoped syntax:30 c0_texpr:30 " >ᵢ " c0_texpr:31 : c0_expr
scoped syntax:30 c0_texpr:30 " >=ᵢ " c0_texpr:31 : c0_expr
scoped syntax:30 c0_texpr:30 " < " c0_texpr:31 : c0_expr
scoped syntax:30 c0_texpr:30 " <= " c0_texpr:31 : c0_expr
scoped syntax:30 c0_texpr:30 " > " c0_texpr:31 : c0_expr
scoped syntax:30 c0_texpr:30 " >= " c0_texpr:31 : c0_expr
scoped syntax:30 c0_texpr:31 " ? " c0_texpr:31 " : " c0_texpr:31 : c0_expr
scoped syntax c0_symbol "(-)" : c0_expr
scoped syntax c0_symbol "(" c0_args ")" : c0_expr
scoped syntax "alloc(" c0_type ")" : c0_expr
scoped syntax "alloc_array(" c0_type ", " c0_texpr ")" : c0_expr
scoped syntax:30 c0_texpr:30 "." c0_symbol : c0_expr
scoped syntax:40 "*" c0_texpr:40 : c0_expr
scoped syntax:30 c0_texpr:30 "[" c0_texpr:31 "]" : c0_expr
scoped syntax "\\result" : c0_expr
scoped syntax "\\length " c0_texpr : c0_expr

scoped syntax:40 ppRealFill(c0_expr:40 " : " c0_type:41) : c0_texpr
scoped syntax:40 "(" c0_texpr ")" : c0_texpr

scoped syntax c0_texpr : c0_args
scoped syntax c0_texpr ", " c0_args : c0_args

scoped syntax ">>c0_expr| " c0_expr " <<" : term
scoped syntax ">>c0_texpr| " c0_texpr " <<" : term
scoped syntax ">>c0_args| " c0_args " <<" : term

declare_syntax_cat c0_lvalue
declare_syntax_cat c0_tlvalue

scoped syntax "(" c0_lvalue ")" : c0_lvalue
scoped syntax c0_symbol : c0_lvalue
scoped syntax:30 c0_tlvalue:30 "." c0_symbol : c0_lvalue
scoped syntax:20 "*" c0_tlvalue:20 : c0_lvalue
scoped syntax:30 c0_tlvalue:30 "[" c0_texpr:31 "]" : c0_lvalue

scoped syntax:40 c0_lvalue:40 " : " c0_type:41 : c0_tlvalue
scoped syntax:40 "(" c0_tlvalue ")" : c0_tlvalue

scoped syntax ">>c0_lvalue| " c0_lvalue " <<" : term
scoped syntax ">>c0_tlvalue| " c0_tlvalue " <<" : term

declare_syntax_cat c0_anno

scoped syntax "//@requires " c0_texpr ";\n"       : c0_anno
scoped syntax "//@ensures " c0_texpr ";\n"        : c0_anno
scoped syntax "//@loop_invariant " c0_texpr ";\n" : c0_anno
scoped syntax "//@assert " c0_texpr               : c0_anno
scoped syntax ">>c0_anno| " c0_anno " <<" : term
scoped syntax ">>c0_annos| " c0_anno* " <<" : term

declare_syntax_cat c0_stmt
declare_syntax_cat c0_stmts

scoped syntax:40 ppRealFill(c0_type:40 c0_symbol:41 ppHardSpace ppDedent(c0_stmts:41)) : c0_stmt
scoped syntax:10 ppRealFill(c0_type:10 c0_symbol:11 ppHardSpace "=" ppHardSpace c0_texpr:12 ppHardSpace ppDedent(c0_stmts:12)) : c0_stmt
scoped syntax:40 ppRealFill(c0_tlvalue:40 " = " c0_texpr:41) : c0_stmt
scoped syntax:40 ppRealFill(c0_tlvalue:40 c0_binopInt:41 noWs "= " c0_texpr:41) : c0_stmt
scoped syntax c0_texpr : c0_stmt
scoped syntax "if(" c0_texpr ")" ppHardSpace c0_stmts "else" ppHardSpace c0_stmts : c0_stmt
scoped syntax "while(" c0_texpr ")" ppDedent((ppLine c0_anno)* ppLine c0_stmts) : c0_stmt
scoped syntax "return" : c0_stmt
scoped syntax "return " c0_texpr : c0_stmt
scoped syntax "assert(" c0_texpr ")" : c0_stmt
scoped syntax "error(" c0_texpr ")" : c0_stmt
scoped syntax c0_anno : c0_stmt

scoped syntax "{" ppLine sepBy(c0_stmt, ";\n") ppDedent("\n}") : c0_stmts

scoped syntax ">>c0_stmt| " c0_stmt " <<" : term
scoped syntax ">>c0_stmts| " c0_stmts " <<" : term

macro_rules
| `(c0_symbol% $ident:ident) =>
  let identStr := toString ident.getId
  let id := identStr.dropWhile (fun (c : Char) => ¬c.isSubscriptNat) |> Nat.ofSubscriptString!
  let x := identStr.takeWhile (fun (c : Char) => ¬c.isSubscriptNat) |>.copy
  `(Symbol.mk $(Lean.quote x) $(Lean.quote id))

macro_rules
| `(c0_type% int)                 => `(Typ.prim Typ.Primitive.int)
| `(c0_type% bool)                => `(Typ.prim Typ.Primitive.bool)
| `(c0_type% char)                => `(Typ.prim Typ.Primitive.char)
| `(c0_type% string)              => `(Typ.prim Typ.Primitive.string)
| `(c0_type% any)                 => `(Typ.any)
| `(c0_type% any*)                => `(Typ.mem (Typ.Memory.pointer Typ.any))
| `(c0_type% $τ:c0_type*)         => `(Typ.mem (Typ.Memory.pointer (c0_type% $τ)))
| `(c0_type% $τ:c0_type[])        => `(Typ.mem (Typ.Memory.array (c0_type% $τ)))
| `(c0_type% struct $s:c0_symbol) => `(Typ.mem (Typ.Memory.struct (c0_symbol% $s)))

macro_rules
| `(c0_tsymbol% $x:c0_symbol :ₛ $τ) => `(Typed.mk (c0_type% $τ) (c0_symbol% $x))
| `(c0_tsymbol% ($x:c0_tsymbol))    => `(c0_tsymbol% $x)

/-
  Expr Macros
-/
macro_rules
| `(>>c0_expr| ($e:c0_expr)<<)            => `(>>c0_expr| $e <<)
| `(>>c0_expr| $n:num <<)                 => `(Expr.num $n)
| `(>>c0_expr| $c:char <<)                => `(Expr.char $c)
| `(>>c0_expr| $s:str <<)                 => `(Expr.str $s)
| `(>>c0_expr| $x:c0_symbol <<)           => `(Expr.var (c0_symbol% $x))
| `(>>c0_expr| true <<)                   => `(Expr.true)
| `(>>c0_expr| false <<)                  => `(Expr.false)
| `(>>c0_expr| null <<)                   => `(Expr.null)
| `(>>c0_expr| ~ $e <<)                   => `(Expr.unopInt .not >>c0_texpr| $e <<)
| `(>>c0_expr| - $e <<)                   => `(Expr.unopInt .neg >>c0_texpr| $e <<)
| `(>>c0_expr| ! $e <<)                   => `(Expr.unopBool .not >>c0_texpr| $e <<)
| `(>>c0_expr| $l:c0_texpr + $r <<)       => `(Expr.binopInt .plus >>c0_texpr| $l << >>c0_texpr| $r <<)
| `(>>c0_expr| $l:c0_texpr - $r <<)       => `(Expr.binopInt .minus >>c0_texpr| $l << >>c0_texpr| $r <<)
| `(>>c0_expr| $l:c0_texpr * $r <<)       => `(Expr.binopInt .times >>c0_texpr| $l << >>c0_texpr| $r <<)
| `(>>c0_expr| $l:c0_texpr / $r <<)       => `(Expr.binopInt .div >>c0_texpr| $l << >>c0_texpr| $r <<)
| `(>>c0_expr| $l:c0_texpr % $r <<)       => `(Expr.binopInt .mod >>c0_texpr| $l << >>c0_texpr| $r <<)
| `(>>c0_expr| $l:c0_texpr & $r <<)       => `(Expr.binopInt .and >>c0_texpr| $l << >>c0_texpr| $r <<)
| `(>>c0_expr| $l:c0_texpr | $r <<)       => `(Expr.binopInt .or >>c0_texpr| $l << >>c0_texpr| $r <<)
| `(>>c0_expr| $l:c0_texpr ^ $r <<)       => `(Expr.binopInt .xor >>c0_texpr| $l << >>c0_texpr| $r <<)
| `(>>c0_expr| $l:c0_texpr << $r <<)      => `(Expr.binopInt .lsh >>c0_texpr| $l << >>c0_texpr| $r <<)
| `(>>c0_expr| $l:c0_texpr >> $r <<)      => `(Expr.binopInt .rsh >>c0_texpr| $l << >>c0_texpr| $r <<)
| `(>>c0_expr| $l:c0_texpr && $r <<)      => `(Expr.binopBool .and >>c0_texpr| $l << >>c0_texpr| $r <<)
| `(>>c0_expr| $l:c0_texpr || $r <<)      => `(Expr.binopBool .or >>c0_texpr| $l << >>c0_texpr| $r <<)
| `(>>c0_expr| $l:c0_texpr == $r <<)      => `(Expr.binopEq .eq >>c0_texpr| $l << >>c0_texpr| $r <<)
| `(>>c0_expr| $l:c0_texpr != $r <<)      => `(Expr.binopEq .ne >>c0_texpr| $l << >>c0_texpr| $r <<)
| `(>>c0_expr| $l:c0_texpr <ᵢ $r <<)      => `(Expr.binopCmpInt .lt >>c0_texpr| $l << >>c0_texpr| $r <<)
| `(>>c0_expr| $l:c0_texpr <=ᵢ $r <<)     => `(Expr.binopCmpInt .le >>c0_texpr| $l << >>c0_texpr| $r <<)
| `(>>c0_expr| $l:c0_texpr >ᵢ $r <<)      => `(Expr.binopCmpInt .gt >>c0_texpr| $l << >>c0_texpr| $r <<)
| `(>>c0_expr| $l:c0_texpr >=ᵢ $r <<)     => `(Expr.binopCmpInt .ge >>c0_texpr| $l << >>c0_texpr| $r <<)
| `(>>c0_expr| $l:c0_texpr < $r <<)       => `(Expr.binopCmpChar .lt >>c0_texpr| $l << >>c0_texpr| $r <<)
| `(>>c0_expr| $l:c0_texpr <= $r <<)      => `(Expr.binopCmpChar .le >>c0_texpr| $l << >>c0_texpr| $r <<)
| `(>>c0_expr| $l:c0_texpr > $r <<)       => `(Expr.binopCmpChar .gt >>c0_texpr| $l << >>c0_texpr| $r <<)
| `(>>c0_expr| $l:c0_texpr >= $r <<)      => `(Expr.binopCmpChar .ge >>c0_texpr| $l << >>c0_texpr| $r <<)
| `(>>c0_expr| $c:c0_texpr ? $t : $f <<)  => `(Expr.ternop >>c0_texpr| $c << >>c0_texpr| $t << >>c0_texpr| $f <<)
| `(>>c0_expr| $f:c0_symbol(-) <<)        => `(Expr.app (c0_symbol% $f) .nil)
| `(>>c0_expr| $f:c0_symbol($args) <<)    => `(Expr.app (c0_symbol% $f) (>>c0_args| $args <<).reverse)
| `(>>c0_expr| alloc($τ) <<)              => `(Expr.alloc (c0_type% $τ))
| `(>>c0_expr| alloc_array($τ, $e) <<)    => `(Expr.allocArray (c0_type% $τ) >>c0_texpr| $e <<)
| `(>>c0_expr| $e:c0_texpr . $f <<)       => `(Expr.dot >>c0_texpr| $e << (c0_symbol% $f))
| `(>>c0_expr| * $e <<)                   => `(Expr.deref >>c0_texpr| $e <<)
| `(>>c0_expr| $a:c0_texpr[$i] <<)        => `(Expr.index >>c0_texpr| $a << >>c0_texpr| $i <<)
| `(>>c0_expr| \result <<)                => `(Expr.result)
| `(>>c0_expr| \length $e <<)             => `(Expr.length >>c0_texpr| $e <<)

macro_rules
| `(>>c0_texpr| $e:c0_expr : $τ:c0_type <<) => `(Typed.mk (c0_type% $τ) >>c0_expr| $e <<)
| `(>>c0_texpr| ($e:c0_texpr) <<)           => `(>>c0_texpr| $e <<)

macro_rules
| `(>>c0_args| $e:c0_texpr <<)                => `(List.cons >>c0_texpr| $e << .nil)
| `(>>c0_args| $e:c0_texpr, $args:c0_args <<) => `(List.cons >>c0_texpr| $e << >>c0_args| $args <<)

/-
  LValue Macros
-/
macro_rules
| `(>>c0_lvalue| ($l:c0_lvalue) <<)     => `(>>c0_lvalue| $l <<)
| `(>>c0_lvalue| $x:c0_symbol <<)       => `(LValue.var (c0_symbol% $x))
| `(>>c0_lvalue| $l:c0_tlvalue . $f <<) => `(LValue.dot >>c0_tlvalue| $l << (c0_symbol% $f))
| `(>>c0_lvalue| * $l <<)               => `(LValue.deref >>c0_tlvalue| $l <<)
| `(>>c0_lvalue| $a:c0_tlvalue[$i] <<)  => `(LValue.index >>c0_tlvalue| $a << >>c0_texpr| $i <<)

macro_rules
| `(>>c0_tlvalue| $e:c0_lvalue : $τ:c0_type <<) => `(Typed.mk (c0_type% $τ) >>c0_lvalue| $e <<)
| `(>>c0_tlvalue| ($e:c0_tlvalue) <<)           => `(>>c0_tlvalue| $e <<)

/-
  Annotation Macros
-/
macro_rules
| `(>>c0_anno| //@requires $e:c0_texpr; <<)       => `(Anno.requires >>c0_texpr| $e <<)
| `(>>c0_anno| //@ensures $e:c0_texpr; <<)        => `(Anno.ensures >>c0_texpr| $e <<)
| `(>>c0_anno| //@loop_invariant $e:c0_texpr; <<) => `(Anno.loopInvar >>c0_texpr| $e <<)
| `(>>c0_anno| //@assert $e:c0_texpr <<)         => `(Anno.assert >>c0_texpr| $e <<)

macro_rules
| `(>>c0_annos| <<) => `(.nil)
| `(>>c0_annos| $a:c0_anno <<) => `(.cons >>c0_anno| $a << .nil)
| `(>>c0_annos| $a:c0_anno $annos:c0_anno* <<) =>
    `(.cons >>c0_anno| $a << >>c0_annos| $annos:c0_anno* <<)

/-
  Statements Macros
-/
macro_rules
| `(>>c0_stmts| { } <<) => `(.nil)
| `(>>c0_stmts| { $s:c0_stmt } <<) => `(.cons >>c0_stmt| $s << .nil)
| `(>>c0_stmts| { $s:c0_stmt; $ss:c0_stmt;* } <<) =>
    `(.cons >>c0_stmt| $s << >>c0_stmts| { $ss:c0_stmt;* } <<)

macro_rules
| `(>>c0_stmt| $τ:c0_type $x:c0_symbol $ss:c0_stmts <<) =>
    `(Stmt.decl (Typed.mk (c0_type% $τ) (c0_symbol% $x)) >>c0_stmts| $ss <<)
| `(>>c0_stmt| $τ:c0_type $x = $e $ss:c0_stmts <<) =>
    `(Stmt.declInit (Typed.mk (c0_type% $τ) (c0_symbol% $x)) >>c0_texpr| $e << >>c0_stmts| $ss <<)
| `(>>c0_stmt| $x:c0_symbol : $τ = $e <<) =>
    `(Stmt.assignVar (Typed.mk (c0_type% $τ) (LValue.var (c0_symbol% $x))) >>c0_texpr| $e <<)
| `(>>c0_stmt| $l:c0_tlvalue = $e <<) =>
    `(Stmt.assignVar >>c0_tlvalue| $l << >>c0_texpr| $e <<)
| `(>>c0_stmt| $l:c0_tlvalue += $e <<) =>
    `(Stmt.asnop >>c0_tlvalue| $l << .plus >>c0_texpr| $e <<)
| `(>>c0_stmt| $l:c0_tlvalue -= $e <<) =>
    `(Stmt.asnop >>c0_tlvalue| $l << .minus >>c0_texpr| $e <<)
| `(>>c0_stmt| $l:c0_tlvalue *= $e <<) =>
    `(Stmt.asnop >>c0_tlvalue| $l << .times >>c0_texpr| $e <<)
| `(>>c0_stmt| $l:c0_tlvalue /= $e <<) =>
    `(Stmt.asnop >>c0_tlvalue| $l << .div >>c0_texpr| $e <<)
| `(>>c0_stmt| $l:c0_tlvalue %= $e <<) =>
    `(Stmt.asnop >>c0_tlvalue| $l << .mod >>c0_texpr| $e <<)
| `(>>c0_stmt| $l:c0_tlvalue &= $e <<) =>
    `(Stmt.asnop >>c0_tlvalue| $l << .and >>c0_texpr| $e <<)
| `(>>c0_stmt| $l:c0_tlvalue |= $e <<) =>
    `(Stmt.asnop >>c0_tlvalue| $l << .or >>c0_texpr| $e <<)
| `(>>c0_stmt| $l:c0_tlvalue ^= $e <<) =>
    `(Stmt.asnop >>c0_tlvalue| $l << .xor >>c0_texpr| $e <<)
| `(>>c0_stmt| $l:c0_tlvalue <<= $e <<) =>
    `(Stmt.asnop >>c0_tlvalue| $l << .lsh >>c0_texpr| $e <<)
| `(>>c0_stmt| $l:c0_tlvalue $_= $e:c0_texpr <<) =>
    `(Stmt.asnop >>c0_tlvalue| $l << .rsh >>c0_texpr| $e <<)
| `(>>c0_stmt| $e:c0_texpr <<) => `(Stmt.expr >>c0_texpr| $e <<)
| `(>>c0_stmt| if($e) $t else $f <<) =>
    `(Stmt.ite >>c0_texpr| $e << >>c0_stmts| $t << >>c0_stmts| $f <<)
| `(>>c0_stmt| while($c:c0_texpr)
               $annos:c0_anno* $body:c0_stmts <<) =>
    `(Stmt.while >>c0_texpr| $c << >>c0_annos| $annos* << >>c0_stmts| $body <<)
| `(>>c0_stmt| return <<) => `(Stmt.returnVoid)
| `(>>c0_stmt| return $e <<) => `(Stmt.returnTau >>c0_texpr| $e <<)
| `(>>c0_stmt| assert($e) <<) => `(Stmt.assert >>c0_texpr| $e <<)
| `(>>c0_stmt| error($e) <<) => `(Stmt.error >>c0_texpr| $e <<)
| `(>>c0_stmt| $a:c0_anno <<) => `(Stmt.anno >>c0_anno| $a <<)

@[app_unexpander Symbol.mk]
public meta def unexpandSymbol : Lean.PrettyPrinter.Unexpander
| `($_ $x:str $n:num) =>
  let str := s!"{x.getString}{n.getNat.toSubscriptString}"
  let name := Lean.mkIdent $ Lean.Name.mkSimple str
  `(c0_symbol% $name:ident)
| _ => throw ()

@[inline]
public meta partial def unexpandC0SymbolUtil
    : Lean.TSyntax `term → Lean.PrettyPrinter.UnexpandM (Lean.TSyntax `c0_symbol)
| `(c0_symbol% $x) => return x
| `(($x)) => unexpandC0SymbolUtil x
| _ => throw ()

@[inline]
public meta partial def unexpandC0TypedSymbolUtil
    : Lean.TSyntax `term
    → Lean.PrettyPrinter.UnexpandM (Lean.TSyntax `c0_symbol × Lean.TSyntax `c0_type)
| `(c0_tsymbol% $x:c0_symbol :ₛ $τ) => return ⟨x, τ⟩
| `(($x)) => unexpandC0TypedSymbolUtil x
| _ => throw ()

@[app_unexpander Typ.any]
public meta def unexpandTypAny : Lean.PrettyPrinter.Unexpander
| `($_) => `((c0_type% any))

@[app_unexpander Typ.prim]
public meta def unexpandTypPrim : Lean.PrettyPrinter.Unexpander
| `($_ $τ) =>
  match τ.raw.getId with
  | `Primitive.int    | `Typ.Primitive.int    => `((c0_type% int))
  | `Primitive.bool   | `Typ.Primitive.bool   => `((c0_type% bool))
  | `Primitive.char   | `Typ.Primitive.char   => `((c0_type% char))
  | `Primitive.string | `Typ.Primitive.string => `((c0_type% string))
  | _ => throw ()
| _ => throw ()

@[app_unexpander Typ.Memory.pointer]
public meta def unexpandTypMemPointer : Lean.PrettyPrinter.Unexpander
| `($_ (c0_type% $τ)) => `((c0_type% $τ *))
| _ => throw ()

@[app_unexpander Typ.Memory.array]
public meta def unexpandTypMemArray : Lean.PrettyPrinter.Unexpander
| `($_ (c0_type% $τ)) => `((c0_type% $τ[]))
| _ => throw ()

@[app_unexpander Typ.Memory.struct]
public meta def unexpandTypMemStruct: Lean.PrettyPrinter.Unexpander
| `($_ $s) => do `(c0_type% struct $(← unexpandC0SymbolUtil s))
| _ => throw ()

@[app_unexpander Typ.mem]
public meta def unexpandTypMem : Lean.PrettyPrinter.Unexpander
| `($_ (c0_type% $τ)) => `((c0_type% $τ))
| _ => throw ()

@[app_unexpander Typed.mk]
public meta def unexpandTyped : Lean.PrettyPrinter.Unexpander
| `($_ (c0_type% $τ) >>c0_expr| $e <<) =>
    `(>>c0_texpr| $e:c0_expr : $τ:c0_type <<)
| `($_ (c0_type% $τ) >>c0_lvalue| $l <<) =>
    `(>>c0_tlvalue| $l:c0_lvalue : $τ:c0_type <<)
| `($_ (c0_type% $τ) $x) => do
    `(c0_tsymbol% $(← unexpandC0SymbolUtil x):c0_symbol :ₛ $τ)
| _ => throw ()

/-
  Expr Unexpanders
-/
@[app_unexpander Expr.num]
public meta def unexpandExprNum : Lean.PrettyPrinter.Unexpander
| `($_ $x:num) => `(>>c0_expr| $x:num <<)
| _ => throw ()

@[app_unexpander Expr.char]
public meta def unexpandExprChar : Lean.PrettyPrinter.Unexpander
| `($_ $c:char) => `(>>c0_expr| $c:char <<)
| _ => throw ()

@[app_unexpander Expr.str]
public meta def unexpandExprStr : Lean.PrettyPrinter.Unexpander
| `($_ $s:str) => `(>>c0_expr| $s:str <<)
| _ => throw ()

@[app_unexpander Expr.var]
public meta def unexpandExprVar : Lean.PrettyPrinter.Unexpander
| `($_ $x) => do `(>>c0_expr| $(← unexpandC0SymbolUtil x):c0_symbol <<)
| _ => throw ()

@[app_unexpander Expr.true]
public meta def unexpandExprTrue : Lean.PrettyPrinter.Unexpander
| `($_) => `(>>c0_expr| true <<)

@[app_unexpander Expr.false]
public meta def unexpandFalse : Lean.PrettyPrinter.Unexpander
| `($_) => `(>>c0_expr| false <<)

@[app_unexpander Expr.null]
public meta def unexpandExprNull : Lean.PrettyPrinter.Unexpander
| `($_) => `(>>c0_expr| null <<)

@[app_unexpander Expr.unopInt]
public meta def unexpandExprUnopInt : Lean.PrettyPrinter.Unexpander
| `($_ $op >>c0_texpr| $e <<) =>
  match op.raw.getId with
  | `Operators.UnOp.Int.not => `(>>c0_expr| ~ $e <<)
  | `Operators.UnOp.Int.neg => `(>>c0_expr| - $e <<)
  | _ => throw ()
| _ => throw ()

@[app_unexpander Expr.unopBool]
public meta def unexpandExprUnopBool : Lean.PrettyPrinter.Unexpander
| `($_ $op >>c0_texpr| $e <<) =>
  match op.raw.getId with
  | `Operators.UnOp.Bool.not => `(>>c0_expr| ! $e <<)
  | _ => throw ()
| _ => throw ()

@[app_unexpander Expr.binopInt]
public meta def unexpandExprBinopInt : Lean.PrettyPrinter.Unexpander
| `($_ $op >>c0_texpr| $l << >>c0_texpr| $r <<) =>
  match op.raw.getId with
  | `Operators.BinOp.Int.plus   => `(>>c0_expr| ($l:c0_texpr + $r) <<)
  | `Operators.BinOp.Int.minus  => `(>>c0_expr| ($l:c0_texpr - $r) <<)
  | `Operators.BinOp.Int.times  => `(>>c0_expr| ($l:c0_texpr * $r) <<)
  | `Operators.BinOp.Int.div    => `(>>c0_expr| ($l:c0_texpr / $r) <<)
  | `Operators.BinOp.Int.mod    => `(>>c0_expr| ($l:c0_texpr % $r) <<)
  | `Operators.BinOp.Int.and    => `(>>c0_expr| ($l:c0_texpr & $r) <<)
  | `Operators.BinOp.Int.or     => `(>>c0_expr| ($l:c0_texpr | $r) <<)
  | `Operators.BinOp.Int.xor    => `(>>c0_expr| ($l:c0_texpr ^ $r) <<)
  | `Operators.BinOp.Int.lsh    => `(>>c0_expr| ($l:c0_texpr << $r) <<)
  | `Operators.BinOp.Int.rsh    => `(>>c0_expr| ($l:c0_texpr >> $r) <<)
  | _ => throw ()
| _ => throw ()

@[app_unexpander Expr.binopBool]
public meta def unexpandExprBinopBool : Lean.PrettyPrinter.Unexpander
| `($_ $op >>c0_texpr| $l << >>c0_texpr| $r <<) =>
  match op.raw.getId with
  | `Operators.BinOp.Bool.and => `(>>c0_expr| ($l:c0_texpr && $r) <<)
  | `Operators.BinOp.Bool.or  => `(>>c0_expr| ($l:c0_texpr || $r) <<)
  | _ => throw ()
| _ => throw ()

@[app_unexpander Expr.binopEq]
public meta def unexpandExprBinopEq : Lean.PrettyPrinter.Unexpander
| `($_ $op >>c0_texpr| $l << >>c0_texpr| $r <<) =>
  match op.raw.getId with
  | `Operators.BinOp.Cmp.eq => `(>>c0_expr| ($l:c0_texpr == $r) <<)
  | `Operators.BinOp.Cmp.ne => `(>>c0_expr| ($l:c0_texpr != $r) <<)
  | _ => throw ()
| _ => throw ()

@[app_unexpander Expr.binopCmpInt]
public meta def unexpandBinopCmpInt : Lean.PrettyPrinter.Unexpander
| `($_ $op >>c0_texpr| $l << >>c0_texpr| $r <<) =>
  match op.raw.getId with
  | `Operators.BinOp.Cmp.lt => `(>>c0_expr| ($l:c0_texpr <ᵢ $r) <<)
  | `Operators.BinOp.Cmp.le => `(>>c0_expr| ($l:c0_texpr <=ᵢ $r) <<)
  | `Operators.BinOp.Cmp.gt => `(>>c0_expr| ($l:c0_texpr >ᵢ $r) <<)
  | `Operators.BinOp.Cmp.ge => `(>>c0_expr| ($l:c0_texpr >=ᵢ $r) <<)
  | _ => throw ()
| _ => throw ()

@[app_unexpander Expr.binopCmpChar]
public meta def unexpandExprBinopCmpChar : Lean.PrettyPrinter.Unexpander
| `($_ $op >>c0_texpr| $l << >>c0_texpr| $r <<) =>
  match op.raw.getId with
  | `Operators.BinOp.Cmp.lt => `(>>c0_expr| ($l:c0_texpr < $r) <<)
  | `Operators.BinOp.Cmp.le => `(>>c0_expr| ($l:c0_texpr <= $r) <<)
  | `Operators.BinOp.Cmp.gt => `(>>c0_expr| ($l:c0_texpr > $r) <<)
  | `Operators.BinOp.Cmp.ge => `(>>c0_expr| ($l:c0_texpr >= $r) <<)
  | _ => throw ()
| _ => throw ()

@[app_unexpander Expr.ternop]
public meta def unexpandExprTernop : Lean.PrettyPrinter.Unexpander
| `($_ >>c0_texpr| $c << >>c0_texpr| $t << >>c0_texpr| $f <<) =>
    `(>>c0_expr| ($c:c0_texpr ? $t : $f) <<)
| _ => throw ()

@[app_unexpander Expr.app]
public meta def unexpandExprApp : Lean.PrettyPrinter.Unexpander
| `($_ $f [ ]) => do `(>>c0_expr| $(← unexpandC0SymbolUtil f):c0_symbol(-) <<)
-- | `($_ $f $args) => unexpandC0SymbolUtil (fun f => `(>>c0_expr| $f:c0_symbol(-) <<)) f
| _ => throw ()
-- todo function app

@[app_unexpander Expr.alloc]
public meta def unexpandExprAlloc : Lean.PrettyPrinter.Unexpander
| `($_ (c0_type% $τ)) => `(>>c0_expr| alloc($τ) <<)
| _ => throw ()

@[app_unexpander Expr.allocArray]
public meta def unexpandExprAllocArray : Lean.PrettyPrinter.Unexpander
| `($_ (c0_type% $τ) >>c0_texpr| $e <<) =>
    `(>>c0_expr| alloc_array($τ, $e) <<)
| _ => throw ()

@[app_unexpander Expr.dot]
public meta def unexpandExprDot : Lean.PrettyPrinter.Unexpander
| `($_ >>c0_texpr| $e << $f) => do
    `(>>c0_expr| $e:c0_texpr. $(← unexpandC0SymbolUtil f)<<)
| _ => throw ()

@[app_unexpander Expr.deref]
public meta def unexpandExprDeref : Lean.PrettyPrinter.Unexpander
| `($_ >>c0_texpr| $e <<) => `(>>c0_expr| *$e <<)
| _ => throw ()

@[app_unexpander Expr.index]
public meta def unexpandExprIndex : Lean.PrettyPrinter.Unexpander
| `($_ >>c0_texpr| $a << >>c0_texpr| $i <<) =>
    `(>>c0_expr| $a:c0_texpr[$i] <<)
| _ => throw ()

@[app_unexpander Expr.result]
public meta def unexpandExprResult : Lean.PrettyPrinter.Unexpander
| `($_) => `(>>c0_expr| \result <<)

@[app_unexpander Expr.length]
public meta def unexpandExprLength : Lean.PrettyPrinter.Unexpander
| `($_ >>c0_texpr| $e <<) => `(>>c0_expr| *$e <<)
| _ => throw ()

/-
  LValue Unexpanders
-/
@[app_unexpander LValue.var]
public meta def unexpandLValueVar : Lean.PrettyPrinter.Unexpander
| `($_ $x) => do `(>>c0_lvalue| $(← unexpandC0SymbolUtil x):c0_symbol <<)
| _ => throw ()

@[app_unexpander LValue.dot]
public meta def unexpandLValueDot : Lean.PrettyPrinter.Unexpander
| `($_ >>c0_tlvalue| $l << $f) => do
    `(>>c0_lvalue| $l:c0_tlvalue. $(← unexpandC0SymbolUtil f)<<)
| _ => throw ()

@[app_unexpander LValue.deref]
public meta def unexpandLValueDeref : Lean.PrettyPrinter.Unexpander
| `($_ >>c0_tlvalue| $l <<) => `(>>c0_lvalue| *$l <<)
| _ => throw ()

@[app_unexpander LValue.index]
public meta def unexpandLValueIndex : Lean.PrettyPrinter.Unexpander
| `($_ >>c0_tlvalue| $a << >>c0_texpr| $i <<) =>
    `(>>c0_lvalue| $a:c0_tlvalue[$i] <<)
| _ => throw ()

/-
  Annotation Unexpanders
-/
@[app_unexpander Anno.requires]
public meta def unexpandAnnoRequires : Lean.PrettyPrinter.Unexpander
| `($_ >>c0_texpr| $e <<) => `(>>c0_anno| //@requires $e; <<)
| _ => throw ()

@[app_unexpander Anno.ensures]
public meta def unexpandAnnoEnsures : Lean.PrettyPrinter.Unexpander
| `($_ >>c0_texpr| $e <<) => `(>>c0_anno| //@ensures $e; <<)
| _ => throw ()

@[app_unexpander Anno.loopInvar]
public meta def unexpandAnnoLoopInvar : Lean.PrettyPrinter.Unexpander
| `($_ >>c0_texpr| $e <<) => `(>>c0_anno| //@loop_invariant $e; <<)
| _ => throw ()

@[app_unexpander Anno.assert]
public meta def unexpandAnnoAssert : Lean.PrettyPrinter.Unexpander
| `($_ >>c0_texpr| $e <<) => `(>>c0_anno| //@assert $e <<)
| _ => throw ()

/-
  Statement Unexpanders
-/
@[inline]
public meta def unexpandStmts
    (stmtTermList : Lean.Syntax.TSepArray `term s)
    : Lean.PrettyPrinter.UnexpandM (Lean.Syntax.TSepArray `c0_stmt ";") := do
  let stmtArray ← stmtTermList.getElems.mapM (
      fun | `(>>c0_stmt| $s <<) => return s
          | _ => throw ()
    )
  return Lean.Syntax.TSepArray.ofElems stmtArray

@[inline]
public meta def unexpandAnnos
    (annoTermList : Lean.Syntax.TSepArray `term s)
    : Lean.PrettyPrinter.UnexpandM (Lean.TSyntaxArray `c0_anno) := do
  let annoArray ← annoTermList.getElems.mapM (
      fun | `(>>c0_anno| $a <<) => return a
          | _ => throw ()
    )
  return  Lean.TSyntaxArray.mk annoArray

@[app_unexpander Stmt.decl]
public meta def unexpandStmtDecl : Lean.PrettyPrinter.Unexpander
| `($_ $x [ $stmtTermList,* ]) => do
  let (x, τ) ← unexpandC0TypedSymbolUtil x
  let sepStmtArray ← unexpandStmts stmtTermList
  `(>>c0_stmt| $τ:c0_type $x { $sepStmtArray;* } <<)
| _ => throw ()

@[app_unexpander Stmt.declInit]
public meta def unexpandStmtDeclInit : Lean.PrettyPrinter.Unexpander
| `($_ $x >>c0_texpr| $e << [ $stmtTermList,* ]) => do
  let (x, τ) ← unexpandC0TypedSymbolUtil x
  let sepStmtArray ← unexpandStmts stmtTermList
  `(>>c0_stmt| $τ:c0_type $x = $e { $sepStmtArray;* } <<)
| _ => throw ()

@[app_unexpander Stmt.assignVar]
public meta def unexpandStmtAssignVar : Lean.PrettyPrinter.Unexpander
| `($_ >>c0_tlvalue| $x:c0_symbol : $τ:c0_type << >>c0_texpr| $e <<) =>
    `(>>c0_stmt| $x:c0_symbol : $τ:c0_type = $e <<)
| _ => throw ()

@[app_unexpander Stmt.assign]
public meta def unexpandStmtAssign : Lean.PrettyPrinter.Unexpander
| `($_ >>c0_tlvalue| $l << >>c0_texpr| $e <<) =>
    `(>>c0_stmt| $l:c0_tlvalue = $e <<)
| _ => throw ()

@[app_unexpander Stmt.asnop]
public meta def unexpandStmtAsnop : Lean.PrettyPrinter.Unexpander
| `($_ >>c0_tlvalue| $l << $op >>c0_texpr| $e <<) =>
  match op.raw.getId with
  | `Operators.BinOp.Int.plus   => `(>>c0_stmt| $l:c0_tlvalue += $e <<)
  | `Operators.BinOp.Int.minus  => `(>>c0_stmt| $l:c0_tlvalue -= $e <<)
  | `Operators.BinOp.Int.times  => `(>>c0_stmt| $l:c0_tlvalue *= $e <<)
  | `Operators.BinOp.Int.div    => `(>>c0_stmt| $l:c0_tlvalue /= $e <<)
  | `Operators.BinOp.Int.mod    => `(>>c0_stmt| $l:c0_tlvalue %= $e <<)
  | `Operators.BinOp.Int.and    => `(>>c0_stmt| $l:c0_tlvalue &= $e <<)
  | `Operators.BinOp.Int.or     => `(>>c0_stmt| $l:c0_tlvalue |= $e <<)
  | `Operators.BinOp.Int.xor    => `(>>c0_stmt| $l:c0_tlvalue ^= $e <<)
  | `Operators.BinOp.Int.lsh    => `(>>c0_stmt| $l:c0_tlvalue <<= $e <<)
  | `Operators.BinOp.Int.rsh    => throw ()
    -- let test : Lean.TSyntax `c0_binopInt := (Lean.quote ">>")
    -- `(>>c0_stmt| $l:c0_tlvalue $test:c0_binopInt= $e <<)
  | _ => throw ()
| _ => throw ()

@[app_unexpander Stmt.expr]
public meta def unexpandStmtExpr : Lean.PrettyPrinter.Unexpander
| `($_ >>c0_texpr| $e <<) => `(>>c0_stmt| $e:c0_texpr <<)
| _ => throw ()

@[app_unexpander Stmt.ite]
public meta def unexpandStmtIte : Lean.PrettyPrinter.Unexpander
| `($_ >>c0_texpr| $e << [ $t,* ] [ $f,* ]) => do
  let sepThenArray ← unexpandStmts t
  let sepElseArray ← unexpandStmts f
  `(>>c0_stmt| if($e:c0_texpr) { $sepThenArray;* } else { $sepElseArray;* } <<)
| _ => throw ()

@[app_unexpander Stmt.while]
public meta def unexpandStmtWhile : Lean.PrettyPrinter.Unexpander
| `($_ >>c0_texpr| $e << [$annos,*] [ $b,* ]) => do
  let sepAnnoArray ← unexpandAnnos annos
  let sepBodyArray ← unexpandStmts b
  `(>>c0_stmt| while($e:c0_texpr)
               $sepAnnoArray* { $sepBodyArray;* } <<)
| _ => throw ()

@[app_unexpander Stmt.returnVoid]
public meta def unexpandStmtReturnVoid : Lean.PrettyPrinter.Unexpander
| `($_) => `(>>c0_stmt| return <<)

@[app_unexpander Stmt.returnTau]
public meta def unexpandStmtReturnTau : Lean.PrettyPrinter.Unexpander
| `($_ >>c0_texpr| $e <<) => `(>>c0_stmt| return $e <<)
| _ => throw ()

@[app_unexpander Stmt.assert]
public meta def unexpandStmtAssert : Lean.PrettyPrinter.Unexpander
| `($_ >>c0_texpr| $e <<) => `(>>c0_stmt| assert($e) <<)
| _ => throw ()

@[app_unexpander Stmt.error]
public meta def unexpandStmtError : Lean.PrettyPrinter.Unexpander
| `($_ >>c0_texpr| $e <<) => `(>>c0_stmt| error($e) <<)
| _ => throw ()

@[app_unexpander Stmt.anno]
public meta def unexpandStmtAnno : Lean.PrettyPrinter.Unexpander
| `($_ >>c0_anno| $a <<) => `(>>c0_stmt| $a:c0_anno <<)
| _ => throw ()

#check >>c0_texpr| (x₅ : int + 5 : int) : int <<
#check >>c0_expr| (5 : int) >= (5 : int) <<
#check >>c0_expr| f₀(x₁ : int) <<

#check Typed.mk (c0_type% int) (c0_symbol% x₁)
#check Expr.app ⟨"f", 0⟩ .nil

#check Pst.Stmt.decl (c0_tsymbol% x₁ :ₛ int) .nil
#check Pst.Stmt.declInit (c0_tsymbol% x₁ :ₛ int) (>>c0_texpr| (100 : int + ((5 : int) * 10 : int) : int) : int <<) .nil
#check Pst.Stmt.declInit (c0_tsymbol% x₁ :ₛ int) (>>c0_texpr| (100 : int + ((5 : int) * 10 : int) : int) : int <<)
      [Pst.Stmt.anno (>>c0_anno| //@assert (x₁ : int == 150 : int) : bool <<),
        Pst.Stmt.returnTau (>>c0_texpr| x₁ : int <<)]
#check Pst.Stmt.declInit (c0_tsymbol% x₁ :ₛ int) (>>c0_texpr| (100 : int + ((5 : int) * 10 : int) : int) : int <<)
      [ Pst.Stmt.declInit (c0_tsymbol% x₁ :ₛ int) (>>c0_texpr| (100 : int + ((5 : int) * 10 : int) : int) : int <<) [ ]
      , Pst.Stmt.declInit (c0_tsymbol% x₁ :ₛ int) (>>c0_texpr| (100 : int + ((5 : int) * 10 : int) : int) : int <<) [ ]
      ]

#check Pst.Expr.binopInt Operators.BinOp.Int.plus (Typed.mk (Typ.prim Typ.Primitive.int) (Pst.Expr.num 100))
          (Typed.mk (Typ.prim Typ.Primitive.int) (Pst.Expr.num 50))
#check Pst.Stmt.while (>>c0_texpr| (k₄ : int <ᵢ y₃ : int) : bool <<)
                  [>>c0_anno| //@loop_invariant (res₅ : int == ((k₄ : int) * x₂ : int) : int) : bool; <<,
                  >>c0_anno| //@loop_invariant (res₅ : int == ((k₄ : int) * x₂ : int) : int) : bool; <<]
                  [
                    Pst.Stmt.declInit (c0_tsymbol% x₁ :ₛ int) (>>c0_texpr| (100 : int + ((5 : int) * 10 : int) : int) : int <<) .nil
                  ]
