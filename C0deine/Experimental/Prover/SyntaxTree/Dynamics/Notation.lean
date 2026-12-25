/- C0deine - PST.Dynamics.Notation
   Notation for the dynamic semantics of C0 (specifically the PST).
   - Thea Brick
 -/
import C0deine.Experimental.Prover.SyntaxTree.Dynamics.Step
import C0deine.Experimental.Prover.SyntaxTree.Notation

namespace C0deine.Pst.Dynamics.Notation

open C0deine.Pst.Notation

declare_syntax_cat c0_value
scoped syntax num : c0_value
scoped syntax Lean.Parser.charLit : c0_value
scoped syntax str : c0_value
scoped syntax "true" : c0_value
scoped syntax "false" : c0_value
scoped syntax "null" : c0_value
scoped syntax "nothing" : c0_value
-- todo address
-- todo struct
-- todo arr
scoped syntax "num"    ppHardSpace term : c0_value
scoped syntax "char"   ppHardSpace term : c0_value
scoped syntax "string" ppHardSpace term : c0_value
scoped syntax "bool"   ppHardSpace term : c0_value
scoped syntax "c0_value% " c0_value  : term

declare_syntax_cat c0_binding
declare_syntax_cat c0_environment
scoped syntax c0_symbol ppHardSpace "↦" ppHardSpace c0_value : c0_binding
scoped syntax sepBy(c0_binding, "; ") : c0_environment
scoped syntax "c0_environment[" c0_environment "]" : term

declare_syntax_cat c0_cont
syntax c0_contSeq := ((ppLine colEq) <|> (";" ppDedent(ppSpace))) ppDedent(c0_cont)

scoped syntax "(" c0_cont ")" : c0_cont
scoped syntax term : c0_cont
scoped syntax "·" : c0_cont
scoped syntax:20 withPosition("~ " "_" c0_contSeq) : c0_cont
scoped syntax:20 withPosition("- " "_" c0_contSeq) : c0_cont
scoped syntax:20 withPosition("! " "_" c0_contSeq) : c0_cont

scoped syntax:30 withPosition("_" c0_binopInt c0_expr:31 c0_contSeq) : c0_cont
scoped syntax:30 withPosition("_" " == "      c0_expr:31 c0_contSeq) : c0_cont
scoped syntax:30 withPosition("_" " != "      c0_expr:31 c0_contSeq) : c0_cont
scoped syntax:30 withPosition("_" " <ᵢ "      c0_expr:31 c0_contSeq) : c0_cont
scoped syntax:30 withPosition("_" " <=ᵢ "     c0_expr:31 c0_contSeq) : c0_cont
scoped syntax:30 withPosition("_" " >ᵢ "      c0_expr:31 c0_contSeq) : c0_cont
scoped syntax:30 withPosition("_" " >=ᵢ "     c0_expr:31 c0_contSeq) : c0_cont
scoped syntax:30 withPosition("_" " < "       c0_expr:31 c0_contSeq) : c0_cont
scoped syntax:30 withPosition("_" " <= "      c0_expr:31 c0_contSeq) : c0_cont
scoped syntax:30 withPosition("_" " > "       c0_expr:31 c0_contSeq) : c0_cont
scoped syntax:30 withPosition("_" " >= "      c0_expr:31 c0_contSeq) : c0_cont
scoped syntax:30 withPosition("_" " && "      c0_expr:31 c0_contSeq) : c0_cont
scoped syntax:30 withPosition("_" " || "      c0_expr:31 c0_contSeq) : c0_cont

scoped syntax:30 withPosition(c0_value:30 c0_binopInt "_" c0_contSeq) : c0_cont
scoped syntax:30 withPosition(c0_value:30 " == "      "_" c0_contSeq) : c0_cont
scoped syntax:30 withPosition(c0_value:30 " != "      "_" c0_contSeq) : c0_cont
scoped syntax:30 withPosition(c0_value:30 " <ᵢ "      "_" c0_contSeq) : c0_cont
scoped syntax:30 withPosition(c0_value:30 " <=ᵢ "     "_" c0_contSeq) : c0_cont
scoped syntax:30 withPosition(c0_value:30 " >ᵢ "      "_" c0_contSeq) : c0_cont
scoped syntax:30 withPosition(c0_value:30 " >=ᵢ "     "_" c0_contSeq) : c0_cont
scoped syntax:30 withPosition(c0_value:30 " < "       "_" c0_contSeq) : c0_cont
scoped syntax:30 withPosition(c0_value:30 " <= "      "_" c0_contSeq) : c0_cont
scoped syntax:30 withPosition(c0_value:30 " > "       "_" c0_contSeq) : c0_cont
scoped syntax:30 withPosition(c0_value:30 " >= "      "_" c0_contSeq) : c0_cont

-- scoped syntax:30 "_" " ? " c0_texpr:31 " : " c0_texpr:31 : c0_cont
-- scoped syntax "alloc_array(" c0_type ", " "_" ")" : c0_cont
-- scoped syntax:30 "_" "." c0_symbol : c0_cont -- todo change the notation
-- scoped syntax:30 "_" "[" c0_texpr:31 "]" : c0_cont -- todo change the notation
-- scoped syntax:30 "_" "[" c0_texpr:31 "]" : c0_cont -- todo FIX
-- todo stmt
-- todo seq_stmt
scoped syntax:30 withPosition(c0_stmt:31 c0_contSeq) : c0_cont
scoped syntax:30 withPosition("_" " = " c0_expr:31 c0_contSeq) : c0_cont
-- todo assn₂ address
scoped syntax:30 withPosition(c0_symbol:30 " = " "_" c0_contSeq) : c0_cont
-- todo if
-- todo while
scoped syntax:30 "return " "_" : c0_cont
scoped syntax:30 withPosition("assert(_)" c0_contSeq) : c0_cont
scoped syntax:30 withPosition("error(_)" c0_contSeq) : c0_cont
scoped syntax:30 withPosition("discard" c0_contSeq) : c0_cont
scoped syntax "c0_cont% " c0_cont : term

declare_syntax_cat c0_dynResult
scoped syntax:30 withPosition(c0_value:30 ppDedent(ppSpace ppRealFill("◁" ppHardSpace c0_cont:31))) : c0_dynResult
scoped syntax:30 withPosition(c0_expr:30  ppDedent(ppSpace ppRealFill("▷" ppHardSpace c0_cont:31))) : c0_dynResult
scoped syntax:30 withPosition(c0_stmt:30  ppDedent(ppSpace ppRealFill("▶" ppHardSpace c0_cont:31))) : c0_dynResult
scoped syntax:30 withPosition("nop" ppDedent(ppSpace ppRealFill("◀" ppHardSpace c0_cont:31))) : c0_dynResult
scoped syntax:30 ppRealFill("\\result" ppHardSpace "=" ppHardSpace c0_value:31) : c0_dynResult
scoped syntax "c0_dynres% " c0_dynResult : term

declare_syntax_cat c0_state
scoped syntax:50 ppRealFill(term:51 ppSpace ";" ppSpace term:51 ppSpace ";" ppSpace "[" c0_environment:51 "]") ppSpace ppRealGroup("⊨" ppHardSpace c0_dynResult) : c0_state
scoped syntax:50 ppRealFill(term:51 ppSpace ";" ppSpace term:51 ppSpace ";" ppSpace "[" c0_environment:51 "]") ppSpace ppRealGroup("⊨" ppHardSpace term) : c0_state
scoped syntax:50 ppRealFill(term:51 ppSpace ";" ppSpace term:51 ppSpace ";" ppSpace term:51) ppSpace ppRealGroup("⊨" ppHardSpace c0_dynResult) : c0_state
scoped syntax:50 ppRealFill(term:51 ppSpace ";" ppSpace term:51 ppSpace ";" ppSpace term:51) ppSpace ppRealGroup("⊨" ppHardSpace term) : c0_state
scoped syntax "(" c0_state ")" : c0_state
scoped syntax "c0_state% " c0_state : term

declare_syntax_cat c0_dynSemantics
scoped syntax:50 c0_state:51 ppDedent(ppLine ppRealFill("==>" ppHardSpace c0_state:51)) : c0_dynSemantics
scoped syntax:50 c0_state:51 ppDedent(ppLine ppRealFill("==>*" ppHardSpace c0_state:51)) : c0_dynSemantics
scoped syntax:50 c0_dynSemantics : term

macro_rules
| `(c0_value% $n:num)         => `(Value.num $n)
| `(c0_value% $c:char)        => `(Value.char $c)
| `(c0_value% $s:str)         => `(Value.str $s)
| `(c0_value% true)           => `(Value.true)
| `(c0_value% false)          => `(Value.false)
| `(c0_value% nothing)        => `(Value.nothing)
| `(c0_value% num $t:term)    => `(Value.num $t)
| `(c0_value% char $t:term)   => `(Value.char $t)
| `(c0_value% string $t:term) => `(Value.str $t)
| `(c0_value% bool $t:term)   => `(Value.ofBool $t)

macro_rules
| `(c0_environment[ ]) => `(Pst.Dynamics.Environment.empty)
| `(c0_environment[ $x:c0_symbol ↦ $v:c0_value ]) =>
  `(Pst.Dynamics.Environment.update (Pst.Dynamics.Environment.empty) (c0_symbol% $x) (c0_value% $v))
| `(c0_environment[ $x:c0_symbol ↦ $v:c0_value; $bs;* ]) =>
  `(Pst.Dynamics.Environment.update (c0_environment[ $bs:c0_binding;* ]) (c0_symbol% $x) (c0_value% $v))

macro_rules
| `(c0_cont% ($k:c0_cont)) => `(c0_cont% $k)
| `(c0_cont% ($t:term))    => `($t)
| `(c0_cont% $t:term)      => `($t)
| `(c0_cont% ·)            => `(Cont.nil)
| `(c0_cont% - _; $k:c0_cont)      => `(Cont.unop_int  UnOp.Int.neg  (c0_cont% $k:c0_cont))
| `(c0_cont% ~ _; $k:c0_cont)      => `(Cont.unop_int  UnOp.Int.not  (c0_cont% $k:c0_cont))
| `(c0_cont% ! _; $k:c0_cont)      => `(Cont.unop_bool UnOp.Bool.neg (c0_cont% $k:c0_cont))

| `(c0_cont% _ +  $r:c0_expr; $k) => `(Cont.binop_int₁ .plus  >>c0_expr| $r << (c0_cont% $k))
| `(c0_cont% _ -  $r:c0_expr; $k) => `(Cont.binop_int₁ .minus >>c0_expr| $r << (c0_cont% $k))
| `(c0_cont% _ *  $r:c0_expr; $k) => `(Cont.binop_int₁ .times >>c0_expr| $r << (c0_cont% $k))
| `(c0_cont% _ /  $r:c0_expr; $k) => `(Cont.binop_int₁ .div   >>c0_expr| $r << (c0_cont% $k))
| `(c0_cont% _ %  $r:c0_expr; $k) => `(Cont.binop_int₁ .mod   >>c0_expr| $r << (c0_cont% $k))
| `(c0_cont% _ &  $r:c0_expr; $k) => `(Cont.binop_int₁ .and   >>c0_expr| $r << (c0_cont% $k))
| `(c0_cont% _ |  $r:c0_expr; $k) => `(Cont.binop_int₁ .or    >>c0_expr| $r << (c0_cont% $k))
| `(c0_cont% _ ^  $r:c0_expr; $k) => `(Cont.binop_int₁ .xor   >>c0_expr| $r << (c0_cont% $k))
| `(c0_cont% _ << $r:c0_expr; $k) => `(Cont.binop_int₁ .lsh   >>c0_expr| $r << (c0_cont% $k))
| `(c0_cont% _ >> $r:c0_expr; $k) => `(Cont.binop_int₁ .rsh   >>c0_expr| $r << (c0_cont% $k))

| `(c0_cont% _ ==  $r:c0_expr; $k) => `(Cont.binop_eq₁        .equal        >>c0_expr| $r << (c0_cont% $k))
| `(c0_cont% _ !=  $r:c0_expr; $k) => `(Cont.binop_eq₁        .ne    >>c0_expr| $r << (c0_cont% $k))
| `(c0_cont% _ <ᵢ  $r:c0_expr; $k) => `(Cont.binop_rel_int₁  .lt          >>c0_expr| $r << (c0_cont% $k))
| `(c0_cont% _ <=ᵢ $r:c0_expr; $k) => `(Cont.binop_rel_int₁  .le    >>c0_expr| $r << (c0_cont% $k))
| `(c0_cont% _ >ᵢ  $r:c0_expr; $k) => `(Cont.binop_rel_int₁  .gt       >>c0_expr| $r << (c0_cont% $k))
| `(c0_cont% _ >=ᵢ $r:c0_expr; $k) => `(Cont.binop_rel_int₁  .ge >>c0_expr| $r << (c0_cont% $k))
| `(c0_cont% _ <   $r:c0_expr; $k) => `(Cont.binop_rel_char₁ .lt          >>c0_expr| $r << (c0_cont% $k))
| `(c0_cont% _ <=  $r:c0_expr; $k) => `(Cont.binop_rel_char₁ .le    >>c0_expr| $r << (c0_cont% $k))
| `(c0_cont% _ >   $r:c0_expr; $k) => `(Cont.binop_rel_char₁ .gt       >>c0_expr| $r << (c0_cont% $k))
| `(c0_cont% _ >=  $r:c0_expr; $k) => `(Cont.binop_rel_char₁ .ge >>c0_expr| $r << (c0_cont% $k))

| `(c0_cont% $l:c0_value +  _; $k) => `(Cont.binop_int₂ .plus  (c0_value% $l) (c0_cont% $k))
| `(c0_cont% $l:c0_value -  _; $k) => `(Cont.binop_int₂ .minus (c0_value% $l) (c0_cont% $k))
| `(c0_cont% $l:c0_value *  _; $k) => `(Cont.binop_int₂ .times (c0_value% $l) (c0_cont% $k))
| `(c0_cont% $l:c0_value /  _; $k) => `(Cont.binop_int₂ .div   (c0_value% $l) (c0_cont% $k))
| `(c0_cont% $l:c0_value %  _; $k) => `(Cont.binop_int₂ .mod   (c0_value% $l) (c0_cont% $k))
| `(c0_cont% $l:c0_value &  _; $k) => `(Cont.binop_int₂ .and   (c0_value% $l) (c0_cont% $k))
| `(c0_cont% $l:c0_value |  _; $k) => `(Cont.binop_int₂ .or    (c0_value% $l) (c0_cont% $k))
| `(c0_cont% $l:c0_value ^  _; $k) => `(Cont.binop_int₂ .xor   (c0_value% $l) (c0_cont% $k))
| `(c0_cont% $l:c0_value << _; $k) => `(Cont.binop_int₂ .lsh   (c0_value% $l) (c0_cont% $k))
| `(c0_cont% $l:c0_value >> _; $k) => `(Cont.binop_int₂ .rsh   (c0_value% $l) (c0_cont% $k))

| `(c0_cont% $l:c0_value ==  _; $k) => `(Cont.binop_eq₂        .equal        (c0_value% $l) (c0_cont% $k))
| `(c0_cont% $l:c0_value !=  _; $k) => `(Cont.binop_eq₂        .ne    (c0_value% $l) (c0_cont% $k))
| `(c0_cont% $l:c0_value <ᵢ  _; $k) => `(Cont.binop_rel_int₂  .lt          (c0_value% $l) (c0_cont% $k))
| `(c0_cont% $l:c0_value <=ᵢ _; $k) => `(Cont.binop_rel_int₂  .le    (c0_value% $l) (c0_cont% $k))
| `(c0_cont% $l:c0_value >ᵢ  _; $k) => `(Cont.binop_rel_int₂  .gt       (c0_value% $l) (c0_cont% $k))
| `(c0_cont% $l:c0_value >=ᵢ _; $k) => `(Cont.binop_rel_int₂  .ge (c0_value% $l) (c0_cont% $k))
| `(c0_cont% $l:c0_value <   _; $k) => `(Cont.binop_rel_char₂ .lt          (c0_value% $l) (c0_cont% $k))
| `(c0_cont% $l:c0_value <=  _; $k) => `(Cont.binop_rel_char₂ .le    (c0_value% $l) (c0_cont% $k))
| `(c0_cont% $l:c0_value >   _; $k) => `(Cont.binop_rel_char₂ .gt       (c0_value% $l) (c0_cont% $k))
| `(c0_cont% $l:c0_value >=  _; $k) => `(Cont.binop_rel_char₂ .ge (c0_value% $l) (c0_cont% $k))

| `(c0_cont% _ && $r:c0_expr; $k) => `(Cont.and >>c0_expr| $r << (c0_cont% $k))
| `(c0_cont% _ || $r:c0_expr; $k) => `(Cont.or  >>c0_expr| $r << (c0_cont% $k))

| `(c0_cont% $s:c0_stmt;
             $k)       => `(Cont.stmt >>c0_stmt| $s << (c0_cont% $k))
| `(c0_cont% _ = $e:c0_expr;
             $k)   => `(Cont.assn₁ >>c0_expr| $e << (c0_cont% $k))
| `(c0_cont% $x:c0_symbol = _;
             $k) => `(Cont.assn_var (c0_symbol% $x) (c0_cont% $k))

| `(c0_cont% return _)          => `(Cont.return)
| `(c0_cont% assert(_);
             $k)     => `(Cont.assert (c0_cont% $k))
| `(c0_cont% error(_);
             $k)      => `(Cont.error (c0_cont% $k))
| `(c0_cont% discard;
             $k)       => `(Cont.discard (c0_cont% $k))

macro_rules
| `(c0_dynres% $v:c0_value ◁ $k)      => `(DynResult.val (c0_value% $v) (c0_cont% $k))
| `(c0_dynres% $e:c0_expr ▷ $k)       => `(DynResult.eval >>c0_expr| $e << (c0_cont% $k))
| `(c0_dynres% $s:c0_stmt ▶ $k)       => `(DynResult.exec >>c0_stmt| $s << (c0_cont% $k))
| `(c0_dynres% nop ◀ $k)              => `(DynResult.nop (c0_cont% $k))
| `(c0_dynres% \result = $v:c0_value) => `(DynResult.res (c0_value% $v))

macro_rules
| `(c0_state% $H:term; $S; [ $η:c0_environment ]  ⊨ $r:c0_dynResult) =>
  `(State.mk $H $S (c0_environment[ $η ]) (c0_dynres% $r))
| `(c0_state% $H:term; $S; $η ⊨ $r:c0_dynResult) =>
  `(State.mk $H $S $η (c0_dynres% $r))
| `(c0_state% $H:term; $S; [ $η:c0_environment ] ⊨ $r:term) =>
  `(State.mk $H $S (c0_environment[ $η ]) $r)
| `(c0_state% $H:term; $S; $η ⊨ $r:term) =>
  `(State.mk $H $S $η $r)
| `(c0_state% ($s:c0_state)) => `(c0_state% $s)

macro_rules
| `($s₀:c0_state ==> $s₁:c0_state) => `(Step (c0_state% $s₀) (c0_state% $s₁))
| `($s₀:c0_state ==>* $s₁:c0_state) => `(Steps (c0_state% $s₀) (c0_state% $s₁))

/-
  Value unexpanders
-/

@[app_unexpander Value.num]
def unexpandValueNum : Lean.PrettyPrinter.Unexpander
| `($_ $x:num)  => `(c0_value% $x:num)
| `($_ $t:term) => `(c0_value% num $t:term)
| _ => throw ()

@[app_unexpander Value.char]
def unexpandValueChar : Lean.PrettyPrinter.Unexpander
| `($_ $c:char) => `(c0_value% $c:char)
| `($_ $t:term) => `(c0_value% char $t:term)
| _ => throw ()

@[app_unexpander Value.str]
def unexpandValueStr : Lean.PrettyPrinter.Unexpander
| `($_ $s:str) => `(c0_value% $s:str)
| `($_ $t:term) => `(c0_value% string $t:term)
| _ => throw ()

@[app_unexpander Value.true]
def unexpandValueTrue : Lean.PrettyPrinter.Unexpander
| `($_) => `(c0_value% true)

@[app_unexpander Value.false]
def unexpandValueFalse : Lean.PrettyPrinter.Unexpander
| `($_) => `(c0_value% false)

@[app_unexpander Value.nothing]
def unexpandValueNothing : Lean.PrettyPrinter.Unexpander
| `($_) => `(c0_value% nothing)

@[app_unexpander Value.ofBool]
def unexpandValueOfBool : Lean.PrettyPrinter.Unexpander
| `($_ $t:term) => `(c0_value% bool $t:term)
| _ => throw ()

/-
  Environment unexpanders
-/
@[app_unexpander Environment.empty]
def unexpandEnvironmentEmpty : Lean.PrettyPrinter.Unexpander
| `($_) => `(c0_environment[ ])

@[app_unexpander Environment.update]
def unexpandEnvironmentUpdate : Lean.PrettyPrinter.Unexpander
| `($_ $η $x $v) =>
  match η, x, v with
  | `(c0_environment[ ]), `(c0_symbol% $x), `(c0_value% $v) =>
    `(c0_environment[ $x:c0_symbol ↦ $v:c0_value ])
  | `(c0_environment[ $η:c0_binding;* ]), `(c0_symbol% $x), `(c0_value% $v) =>
    `(c0_environment[ $x:c0_symbol ↦ $v ; $η:c0_binding;* ])
  | _, _, _ => throw ()
| _ => throw ()

/-
  Cont unexpanders
-/

@[app_unexpander Cont.nil]
def unexpandContNil : Lean.PrettyPrinter.Unexpander
| `($_) => `(c0_cont% ·)

@[app_unexpander Cont.unop_int]
def unexpandContUnOpInt : Lean.PrettyPrinter.Unexpander
| `($_ $op $k) =>
  match k with
  | `(c0_cont% $k) =>
    match op.raw.getId with
    | `Operators.UnOp.Int.not => `(c0_cont% ~ _; $k)
    | `Operators.UnOp.Int.neg => `(c0_cont% - _; $k)
    | _ => throw ()
  | _ => throw ()
| _ => throw ()

@[app_unexpander Cont.unop_bool]
def unexpandContUnOpBool : Lean.PrettyPrinter.Unexpander
| `($_ $op $k) =>
  match k with
  | `(c0_cont% $k) =>
    match op.raw.getId with
    | `Operators.UnOp.Bool.not => `(c0_cont% ! _; $k)
    | _ => throw ()
  | _ => throw ()
| _ => throw ()

@[app_unexpander Cont.binop_int₁]
def unexpandContBinOpInt₁ : Lean.PrettyPrinter.Unexpander
| `($_ $op >>c0_expr| $r << $k) =>
  match k with
  | `(c0_cont% $k) =>
    match op.raw.getId with
    | `Operators.BinOp.Int.plus   =>
      `(c0_cont% _ +  $r:c0_expr
                 $k:c0_cont)
    | `Operators.BinOp.Int.minus  =>
      `(c0_cont% _ -  $r:c0_expr
                 $k:c0_cont)
    | `Operators.BinOp.Int.times  =>
      `(c0_cont% _ *  $r:c0_expr
                 $k:c0_cont)
    | `Operators.BinOp.Int.div    =>
      `(c0_cont% _ /  $r:c0_expr
                 $k:c0_cont)
    | `Operators.BinOp.Int.mod    =>
      `(c0_cont% _ %  $r:c0_expr
                 $k:c0_cont)
    | `Operators.BinOp.Int.and    =>
      `(c0_cont% _ &  $r:c0_expr
                 $k:c0_cont)
    | `Operators.BinOp.Int.or     =>
      `(c0_cont% _ |  $r:c0_expr
                 $k:c0_cont)
    | `Operators.BinOp.Int.xor    =>
      `(c0_cont% _ ^  $r:c0_expr
                 $k:c0_cont)
    | `Operators.BinOp.Int.lsh    =>
      `(c0_cont% _ << $r:c0_expr
                 $k:c0_cont)
    | `Operators.BinOp.Int.rsh    =>
      `(c0_cont% _ >> $r:c0_expr
                 $k:c0_cont)
    | _ => throw ()
  | _ => throw ()
| _ => throw ()

@[app_unexpander Cont.binop_eq₁]
def unexpandContBinOpEq₁ : Lean.PrettyPrinter.Unexpander
| `($_ $op >>c0_expr| $r << $k) =>
  match k with
  | `(c0_cont% $k) =>
    match op.raw.getId with
    | `Operators.BinOp.Cmp.eq     =>
      `(c0_cont% _ == $r:c0_expr
                 $k:c0_cont)
    | `Operators.BinOp.Cmp.ne =>
      `(c0_cont% _ != $r:c0_expr
                 $k:c0_cont)
    | _ => throw ()
  | _ => throw ()
| _ => throw ()

@[app_unexpander Cont.binop_rel_int₁]
def unexpandContBinOpRelInt₁ : Lean.PrettyPrinter.Unexpander
| `($_ $op >>c0_expr| $r << $k) =>
  match k with
  | `(c0_cont% $k) =>
    match op.raw.getId with
    | `Operators.BinOp.Cmp.lt          =>
      `(c0_cont% _ <ᵢ  $r:c0_expr
                 $k:c0_cont)
    | `Operators.BinOp.Cmp.le    =>
      `(c0_cont% _ <=ᵢ $r:c0_expr
                 $k:c0_cont)
    | `Operators.BinOp.Cmp.gt       =>
      `(c0_cont% _ >ᵢ  $r:c0_expr
                 $k:c0_cont)
    | `Operators.BinOp.Cmp.ge =>
      `(c0_cont% _ >=ᵢ $r:c0_expr
                 $k:c0_cont)
    | _ => throw ()
  | _ => throw ()
| _ => throw ()

@[app_unexpander Cont.binop_rel_char₁]
def unexpandContBinOpRelChar₁ : Lean.PrettyPrinter.Unexpander
| `($_ $op >>c0_expr| $r << $k) =>
  match k with
  | `(c0_cont% $k) =>
    match op.raw.getId with
    | `Operators.BinOp.Cmp.lt          =>
      `(c0_cont% _  <  $r:c0_expr
                 $k:c0_cont)
    | `Operators.BinOp.Cmp.le    =>
      `(c0_cont% _  <= $r:c0_expr
                 $k:c0_cont)
    | `Operators.BinOp.Cmp.gt       =>
      `(c0_cont% _  >  $r:c0_expr
                 $k:c0_cont)
    | `Operators.BinOp.Cmp.ge =>
      `(c0_cont% _  >= $r:c0_expr
                 $k:c0_cont)
    | _ => throw ()
  | _ => throw ()
| _ => throw ()

@[app_unexpander Cont.binop_int₂]
def unexpandContBinOpInt₂ : Lean.PrettyPrinter.Unexpander
| `($_ $l $op $k) =>
  match l, k with
  | `(c0_value% $l), `(c0_cont% $k) =>
    match op.raw.getId with
    | `Operators.BinOp.Int.plus   =>
      `(c0_cont% $l:c0_value +  _
                 $k:c0_cont)
    | `Operators.BinOp.Int.minus  =>
      `(c0_cont% $l:c0_value -  _
                 $k:c0_cont)
    | `Operators.BinOp.Int.times  =>
      `(c0_cont% $l:c0_value *  _
                 $k:c0_cont)
    | `Operators.BinOp.Int.div    =>
      `(c0_cont% $l:c0_value /  _
                 $k:c0_cont)
    | `Operators.BinOp.Int.mod    =>
      `(c0_cont% $l:c0_value %  _
                 $k:c0_cont)
    | `Operators.BinOp.Int.and    =>
      `(c0_cont% $l:c0_value &  _
                 $k:c0_cont)
    | `Operators.BinOp.Int.or     =>
      `(c0_cont% $l:c0_value |  _
                 $k:c0_cont)
    | `Operators.BinOp.Int.xor    =>
      `(c0_cont% $l:c0_value ^  _
                 $k:c0_cont)
    | `Operators.BinOp.Int.lsh    =>
      `(c0_cont% $l:c0_value << _
                 $k:c0_cont)
    | `Operators.BinOp.Int.rsh    =>
      `(c0_cont% $l:c0_value >> _
                 $k:c0_cont)
    | _ => throw ()
  | _, _ => throw ()
| _ => throw ()

@[app_unexpander Cont.binop_eq₂]
def unexpandContBinOpEq₂ : Lean.PrettyPrinter.Unexpander
| `($_ $l $op $k) =>
  match l, k with
  | `(c0_value% $l), `(c0_cont% $k) =>
    match op.raw.getId with
    | `Operators.BinOp.Cmp.eq     =>
      `(c0_cont% $l:c0_value == _
                 $k:c0_cont)
    | `Operators.BinOp.Cmp.ne =>
      `(c0_cont% $l:c0_value != _
                 $k:c0_cont)
    | _ => throw ()
  | _, _ => throw ()
| _ => throw ()

@[app_unexpander Cont.binop_rel_int₂]
def unexpandContBinOpRelInt₂ : Lean.PrettyPrinter.Unexpander
| `($_ $l $op $k) =>
  match l, k with
  | `(c0_value% $l), `(c0_cont% $k) =>
    match op.raw.getId with
    | `Operators.BinOp.Cmp.lt          =>
      `(c0_cont% $l:c0_value  <ᵢ  _
                 $k:c0_cont)
    | `Operators.BinOp.Cmp.le    =>
      `(c0_cont% $l:c0_value  <=ᵢ _
                 $k:c0_cont)
    | `Operators.BinOp.Cmp.gt       =>
      `(c0_cont% $l:c0_value  >ᵢ  _
                 $k:c0_cont)
    | `Operators.BinOp.Cmp.ge =>
      `(c0_cont% $l:c0_value  >=ᵢ _
                 $k:c0_cont)
    | _ => throw ()
  | _, _ => throw ()
| _ => throw ()

@[app_unexpander Cont.binop_rel_char₂]
def unexpandContBinOpRelChar₂ : Lean.PrettyPrinter.Unexpander
| `($_ $l $op $k) =>
  match l, k with
  | `(c0_value% $l), `(c0_cont% $k) =>
    match op.raw.getId with
    | `Operators.BinOp.Cmp.lt          =>
      `(c0_cont% $l:c0_value  <  _
                 $k:c0_cont)
    | `Operators.BinOp.Cmp.le    =>
      `(c0_cont% $l:c0_value  <= _
                 $k:c0_cont)
    | `Operators.BinOp.Cmp.gt       =>
      `(c0_cont% $l:c0_value  >  _
                 $k:c0_cont)
    | `Operators.BinOp.Cmp.ge =>
      `(c0_cont% $l:c0_value  >= _
                 $k:c0_cont)
    | _ => throw ()
  | _, _ => throw ()
| _ => throw ()

@[app_unexpander Cont.and]
def unexpandContAnd : Lean.PrettyPrinter.Unexpander
| `($_ >>c0_expr| $e << $k) =>
  match k with
  | `(c0_cont% $k) => `(c0_cont% _ && $e; $k)
  | _ => throw ()
| _ => throw ()

@[app_unexpander Cont.or]
def unexpandContOr : Lean.PrettyPrinter.Unexpander
| `($_ >>c0_expr| $e << $k) =>
  match k with
  | `(c0_cont% $k) => `(c0_cont% _ || $e; $k)
  | _ => throw ()
| _ => throw ()

@[app_unexpander Cont.stmt]
def unexpandContStmt : Lean.PrettyPrinter.Unexpander
| `($_ >>c0_stmt| $s << $k) =>
  match k with
  | `(c0_cont% $k) =>
    `(c0_cont% $s:c0_stmt
               $k:c0_cont)
  | _ => throw ()
| _ => throw ()

@[app_unexpander Cont.assn₁]
def unexpandContAssn₁ : Lean.PrettyPrinter.Unexpander
| `($_ >>c0_expr| $e << $k) =>
  match k with
  | `(c0_cont% $k) =>
    `(c0_cont% _ = $e:c0_expr
               $k:c0_cont)
  | _ => throw ()
| _ => throw ()

@[app_unexpander Cont.assn_var]
def unexpandContAssnVar : Lean.PrettyPrinter.Unexpander
| `($_ $x $k) =>
  match x, k with
  | `(c0_symbol% $x), `(c0_cont% $k) =>
    `(c0_cont% $x:c0_symbol = _
               $k:c0_cont)
  | _, _ => throw ()
| _ => throw ()

@[app_unexpander Cont.return]
def unexpandContReturn : Lean.PrettyPrinter.Unexpander
| `($_) => `(c0_cont% return _)

@[app_unexpander Cont.assert]
def unexpandContAssert : Lean.PrettyPrinter.Unexpander
| `($_ $k) =>
  match k with
  | `(c0_cont% $k) =>
    `(c0_cont% assert(_)
               $k:c0_cont)
  | _ => throw ()
| _ => throw ()

@[app_unexpander Cont.error]
def unexpandContError : Lean.PrettyPrinter.Unexpander
| `($_ $k) =>
  match k with
  | `(c0_cont% $k) =>
    `(c0_cont% error(_)
               $k:c0_cont)
  | _ => throw ()
| _ => throw ()

@[app_unexpander Cont.discard]
def unexpandContDiscard : Lean.PrettyPrinter.Unexpander
| `($_ $k) =>
  match k with
  | `(c0_cont% $k) =>
    `(c0_cont% discard
               $k:c0_cont)
  | _ => throw ()
| _ => throw ()

/-
  DynResult unexpanders `(c0_dynres% $e:c0_expr ▷ $k)
-/
@[app_unexpander DynResult.val]
def unexpandDynResultVal : Lean.PrettyPrinter.Unexpander
| `($_ $v $k) =>
  match v, k with
  | `(c0_value% $v), `(c0_cont% $k) => `(c0_dynres% $v:c0_value ◁ $k)
  | `(c0_value% $v), _ => `(c0_dynres% $v:c0_value ◁ $k:term)
  | _, _ => throw ()
| _ => throw ()

@[app_unexpander DynResult.eval]
def unexpandDynResultEval : Lean.PrettyPrinter.Unexpander
| `($_ >>c0_expr| $e << $k) =>
  match k with
  | `(c0_cont% $k) => `(c0_dynres% $e:c0_expr ▷ $k)
  | _ => `(c0_dynres% $e:c0_expr ▷ $k:term)
| _ => throw ()

@[app_unexpander DynResult.exec]
def unexpandDynResultExec : Lean.PrettyPrinter.Unexpander
| `($_ >>c0_stmt| $s << $k) =>
  match k with
  | `(c0_cont% $k) => `(c0_dynres% $s:c0_stmt ▶ $k)
  | _ => `(c0_dynres% $s:c0_stmt ▶ $k:term)
| _ => throw ()

@[app_unexpander DynResult.nop]
def unexpandDynResultNop : Lean.PrettyPrinter.Unexpander
| `($_ $k) =>
  match k with
  | `(c0_cont% $k) => `(c0_dynres% nop ◀ $k)
  | _ => `(c0_dynres% nop ◀ $k:term)
| _ => throw ()

@[app_unexpander DynResult.res]
def unexpandDynResultRes : Lean.PrettyPrinter.Unexpander
| `($_ $v) =>
  match v with
  | `(c0_value% $v) => `(c0_dynres% \result = $v)
  | _ => throw ()
| _ => throw ()

@[app_unexpander State.mk]
def unexpandStateMk : Lean.PrettyPrinter.Unexpander
| `($_ $H $S $η $r) =>
  match η, r with
  | `(c0_environment[$η]), `(c0_dynres% $r) =>
    `(c0_state% $H:term; $S; [ $η:c0_environment ] ⊨ $r:c0_dynResult)
  | _, `(c0_dynres% $r) =>
    `(c0_state% $H:term; $S; $η ⊨ $r:c0_dynResult)
  | `(c0_environment[$η]), _ =>
    `(c0_state% $H:term; $S; [ $η:c0_environment ] ⊨ $r:term)
  | _, _ => `(c0_state% $H:term; $S; $η ⊨ $r:term)
| _ => throw ()

@[app_unexpander Step]
def unexpandStep : Lean.PrettyPrinter.Unexpander
| `($_ $s₀ $s₁) =>
  match s₀, s₁ with
  | `(c0_state% $s₀), `(c0_state% $s₁) => `($s₀:c0_state ==> $s₁)
  | _, _ => throw ()
| _ => throw ()

@[app_unexpander Steps]
def unexpandSteps : Lean.PrettyPrinter.Unexpander
| `($_ $s₀ $s₁) =>
  match s₀, s₁ with
  | `(c0_state% $s₀), `(c0_state% $s₁) => `($s₀:c0_state ==>* $s₁)
  | _, _ => throw ()
| _ => throw ()
