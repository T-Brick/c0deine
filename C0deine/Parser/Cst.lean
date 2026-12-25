/- C0deine - CST
   Representation for the Concrete Syntax Tree which is what the Parser directly
   parses into. This representation is the closest to the source code.
   - James Gallicchio
   - Thea Brick
 -/
module
public import C0deine.Context.Symbol
public import C0deine.Utils.Operators
import C0deine.AuxDefs

namespace C0deine.Cst

open Operators

@[expose] public def Ident := Symbol
deriving ToString, Repr

public inductive Typ
| int
| bool
| char
| string
| void
| tydef (name : Ident)
| ptr : Typ → Typ
| arr : Typ → Typ
| struct (name : Ident)
deriving Repr, Inhabited

public inductive AsnOp
| eq | aseq (op : BinOp.Int)
deriving Repr

public inductive PostOp
| incr | decr
deriving Repr

public inductive Expr
| num  (v : Int32)
| char (c : Char)
| str  (s : String)
| «true» | «false»
| null
| unop (op : UnOp) (e : Expr)
| binop (op : BinOp) (l r : Expr)
| ternop (cond : Expr) (tt : Expr) (ff : Expr)
| app (f : Ident) (args : List Expr)
| alloc (ty : Typ)
| allocArray (ty : Typ) (e : Expr)
| var (name : Ident)
| dot (e : Expr) (field : Ident)
| arrow (e : Expr) (field : Ident)
| deref (e : Expr)
| index (e : Expr) (index : Expr)
| result
| length (e : Expr)
deriving Repr, Inhabited

public inductive LValue
| var (name : Ident)
| dot (lv : LValue) (field : Ident)
| arrow (lv : LValue) (field : Ident)
| deref (lv : LValue)
| index (lv : LValue) (index : Expr)

public def LValue.toExpr : LValue → Expr
| .var name => .var name
| .dot lv field => .dot lv.toExpr field
| .arrow lv field => .arrow lv.toExpr field
| .deref lv => .deref lv.toExpr
| .index lv idx => .index lv.toExpr idx

public inductive Spec
| requires   : Expr → Spec
| ensures    : Expr → Spec
| loopInvar  : Expr → Spec
| assert     : Expr → Spec

public inductive Anno
| line  : List Spec → Anno
| block : List Spec → Anno

mutual
public inductive Control
| ite (cond : Expr) (tt : Stmt) (ff : Stmt)
| while (cond : Expr) (body : Stmt)
| «for» (init : Option Simp) (cond : Expr) (step : Option Simp) (body : Stmt)
| «return» (e : Option Expr)
| assert (e : Expr)
| error (e : Expr)

public inductive Simp
| assn (lv : LValue) (op : AsnOp) (v : Expr)
| post (lv : LValue) (op : PostOp)
| decl (type : Typ) (name : Ident) (init : Option Expr)
| exp (e : Expr)

public inductive Stmt
| simp  : Simp → Stmt
| ctrl  : Control → Stmt
| block : List Stmt → List Anno → Stmt
| anno  : Anno → Stmt → Stmt
end

public structure Field where
  type : Typ
  name : Ident

public structure SDef where
  name : Ident
  fields : List Field

public structure SDecl where
  name : Ident

public structure TyDef where
  type : Typ
  name : Ident

public structure Param where
  type : Typ
  name : Ident

public structure FDecl where
  type : Typ
  name : Ident
  params : List Param
  annos : List Anno

public structure FDef extends FDecl where
  body : Stmt

public inductive Directive
| useLib : String → Directive
| useStr : String → Directive
| unknown : Directive

public inductive GDecl
| fdecl : FDecl → GDecl
| fdef  : FDef  → GDecl
| tydef : TyDef → GDecl
| sdecl : SDecl → GDecl
| sdef  : SDef  → GDecl
| cdir  : Directive → GDecl

@[expose] public def Prog := List GDecl
deriving Inhabited
public instance : HAppend Prog Prog Prog := ⟨List.append⟩

-- directives must appear at the start of file so this removes them
public def splitDirectives : Prog → List Directive × Prog
  | [] => ([], [])
  | (.cdir d) :: rest =>
    let (dirs, prog) := splitDirectives rest
    (d::dirs, prog)
  | prog => ([], prog)

public def Typ.toString : Typ → String
  | .int => "int"
  | .bool => "bool"
  | .char => "char"
  | .string => "string"
  | .void => "'void"
  | .tydef (name : Ident) => s!"alias {name}"
  | .ptr ty => s!"{ty.toString}*"
  | .arr ty => s!"{ty.toString}[]"
  | .struct (name : Ident) => s!"struct {name}"
public instance : ToString Typ where toString := Typ.toString

public def AsnOp.toString : AsnOp → String
  | eq  => s!"="
  | aseq op  => s!"{op}="
instance : ToString AsnOp where toString := AsnOp.toString

public def PostOp.toString : PostOp → String
  | incr => "++"
  | decr => "--"
instance : ToString PostOp where toString := PostOp.toString


mutual
public def Expr.toString : Expr → String
  | .num v  => s!"{v}"
  | .char c => s!"'{c.toString.sanitise}'"
  | .str s  => s!"\"{s.sanitise}\""
  | .true   => "true"
  | .false  => "false"
  | .null   => "NULL"
  | .unop op e => s!"{op}({e.toString})"
  | .binop op l r => s!"({l.toString}) {op} ({r.toString})"
  | .ternop c tt ff => s!"({c.toString}) ? ({tt.toString}) : ({ff.toString})"
  | .app f args => s!"{f}({Expr.argsToString args})"
  | .alloc ty => s!"alloc({ty})"
  | .allocArray ty e => s!"alloc_array({ty}, {e.toString})"
  | .var name => s!"{name}"
  | .dot e field => s!"({e.toString}).{field}"
  | .arrow e field => s!"({e.toString})->{field}"
  | .deref e => s!"*({e.toString})"
  | .index e i => s!"({e.toString})[{i.toString}]"
  | .result => "\\result"
  | .length e => s!"\\length({e.toString})"

public def Expr.argsToString : List Expr → String
  | [] => ""
  | arg :: [] => s!"{arg.toString}"
  | arg :: args => s!"{arg.toString}, {Expr.argsToString args}"
end
public instance : ToString Expr where toString := Expr.toString


public def LValue.toString : LValue → String
  | .var name      => s!"{name}"
  | .dot e field   => s!"({e.toString}).{field}"
  | .arrow e field => s!"({e.toString})->{field}"
  | .deref e       => s!"*({e.toString})"
  | .index e i     => s!"({e.toString})[{i.toString}]"
public instance : ToString LValue where toString := LValue.toString

public def Spec.toString : Spec → String
  | .requires e   => s!"requires {e.toString};"
  | .ensures e    => s!"ensures {e.toString};"
  | .loopInvar e  => s!"loop_invariant {e.toString};"
  | .assert e     => s!"assert {e.toString};"
public instance : ToString Spec := ⟨Spec.toString⟩

public def Anno.toString : Anno → String
  | .line s  => s!"//@ {String.intercalate " " (s.map Spec.toString)}\n"
  | .block s => s!"/*@ {String.intercalate " " (s.map Spec.toString)} @*/"
public instance : ToString Anno := ⟨Anno.toString⟩

mutual
public def Stmt.toString (s : Stmt) : String :=
  match s with
  | .simp s    => Simp.toString s
  | .ctrl c    => Control.toString c
  | .block b a =>
    let sb := Stmt.listToString b |>.replace "\n" "\n  "
    let sa := String.intercalate "\n  " (a.map Anno.toString)
    "{\n  " ++ sb ++ "\n  " ++ sa ++ "\n}"
  | .anno a s  => Anno.toString a ++ "\n" ++ Stmt.toString s

public def Stmt.listToString (stmts : List Stmt) : String :=
  match stmts with
  | []            => ""
  | stmt::[]      => Stmt.toString stmt
  | stmt :: stmts => s!"{Stmt.toString stmt}\n{Stmt.listToString stmts}"

public def Control.toString (c : Control) : String :=
  match c with
  | .ite cond tt ff =>
    let stt := Stmt.toString tt |>.replace "\n" "\n  "
    let sff := Stmt.toString ff |>.replace "\n" "\n  "
    s!"if({cond})\n  {stt}\n  {sff}\n"
  | .while cond body =>
    let sbody := Stmt.toString body |>.replace "\n" "\n  "
    s!"while({cond})\n  {sbody}\n"
  | .«for» init cond step body =>
    let initStr :=
      match init with
      | none => ""
      | some i => Simp.toString i
    let stepStr :=
      match step with
      | none => ""
      | some s => Simp.toString s
    let sbody := Stmt.toString body |>.replace "\n" "\n  "
    s!"for({initStr}; {cond}; {stepStr})\n  {sbody}\n"
  | .«return» (.none) => "return;"
  | .«return» (.some e) => s!"return {e};"
  | .assert e => s!"assert({e});"
  | .error e  => s!"error({e});"

public def Simp.toString (s : Simp) : String :=
  match s with
  | .assn lv op v => s!"{lv} {op} {v}"
  | .post lv op => s!"({lv}){op}"
  | .decl type name init =>
    let initStr :=
      match init with
      | none => ""
      | some i => s!" = {i}"
    s!"{type} {name} {initStr};"
  | .exp e => s!"{e};"
end
public instance : ToString Stmt        where toString := Stmt.toString
public instance : ToString (List Stmt) where toString := Stmt.listToString
public instance : ToString Control     where toString := Control.toString
public instance : ToString Simp        where toString := Simp.toString


public instance : ToString Field where toString f := s!"{f.type} {f.name};"
public instance : ToString (List Field) where
  toString fs := "{".append (fs.foldr (fun f acc => s!"\t{f}\n{acc}") "}")

public instance : ToString SDef where
  toString s := s!"struct {s.name} {s.fields};"
public instance : ToString SDecl where
  toString s := s!"struct {s.name};"

public instance : ToString TyDef where
  toString t := s!"typedef {t.type} {t.name};"

public instance : ToString Param where toString p := s!"{p.type} {p.name}"
public instance : ToString (List Param) where
  toString ps := String.intercalate ", " (ps.map (fun p => s!"{p}"))

public instance : ToString FDecl where toString f :=
  let sa := String.intercalate "\n  " (f.annos.map Anno.toString)
  s!"{f.type} {f.name}({f.params})\n  {sa}"
public instance : ToString FDef where
  toString f := s!"{f.type} {f.name}({f.params}) {f.body}"

public def Directive.toString : Directive → String
  | .useLib s => s!"#use <{s}>"
  | .useStr s => s!"#use \"{s}\""
  | .unknown   => s!"#unknown compiler directive!"
public instance : ToString Directive := ⟨Directive.toString⟩

public def GDecl.toString : GDecl → String
  | .fdecl f => s!"{f}"
  | .fdef  f => s!"{f}"
  | .tydef t => s!"{t}"
  | .sdecl s => s!"{s}"
  | .sdef  s => s!"{s}"
  | .cdir  d => s!"{d}"
public instance : ToString GDecl where toString := GDecl.toString

public instance : ToString Prog where
  toString prog := String.intercalate "\n\n" (prog.map GDecl.toString)
