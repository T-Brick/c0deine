/- C0deine - Operator
   Basic operators that are used in numerous IRs.
   - Thea Brick
 -/
module
public import Lean
namespace C0deine.Operators

public inductive BinOp.Cmp
| lt
| gt
| eq
| ne
| le
| ge
deriving Inhabited, Lean.ToExpr, Repr, DecidableEq

public inductive UnOp.Int  | neg | not
deriving Inhabited, Lean.ToExpr, Repr, DecidableEq

public inductive UnOp.Bool | not
deriving Inhabited, Lean.ToExpr, Repr, DecidableEq

public inductive UnOp
| int (op : UnOp.Int)
| bool (op : UnOp.Bool)
deriving Inhabited, Lean.ToExpr, Repr, DecidableEq

public inductive BinOp.Int
| plus | minus | times | div | mod | and | xor | or | lsh | rsh
deriving Inhabited, Lean.ToExpr, Repr, DecidableEq

public inductive BinOp.Bool
| and | or
deriving Inhabited, Lean.ToExpr, Repr

public inductive BinOp
| int (op : BinOp.Int)
| cmp (op : BinOp.Cmp)
| bool (op : BinOp.Bool)
deriving Inhabited, Lean.ToExpr, Repr

public def BinOp.Cmp.isEquality : BinOp.Cmp → _root_.Bool
  | .eq => true
  | .ne => true
  | _   => false

public def BinOp.Cmp.toString : BinOp.Cmp → String
  | .lt => "<"
  | .gt => ">"
  | .eq => "=="
  | .ne => "!="
  | .le => "<="
  | .ge => ">="
public instance : ToString BinOp.Cmp where toString := BinOp.Cmp.toString


public def UnOp.Int.toString : UnOp.Int → String
  | .neg => "-"
  | .not => "~"
public instance : ToString UnOp.Int where toString := UnOp.Int.toString

public def UnOp.Bool.toString : UnOp.Bool → String
  | .not => "!"
public instance : ToString UnOp.Bool where toString := UnOp.Bool.toString

public nonrec def UnOp.toString : UnOp → String
  | .int op  => toString op
  | .bool op => toString op
public instance : ToString UnOp where toString := UnOp.toString


public def BinOp.Int.toString : BinOp.Int → String
  | .plus  => "+"
  | .minus => "-"
  | .times => "*"
  | .div   => "/"
  | .mod   => "%"
  | .and   => "&"
  | .xor   => "^"
  | .or    => "|"
  | .lsh   => "<<"
  | .rsh   => ">>"
public instance : ToString BinOp.Int where toString := BinOp.Int.toString

public def BinOp.Bool.toString : BinOp.Bool → String
  | .and => "&&"
  | .or  => "||"
public instance : ToString BinOp.Bool where toString := BinOp.Bool.toString

public def BinOp.toString : BinOp → String
  | .int op  => s!"{op}"
  | .cmp op  => s!"{op}"
  | .bool op => s!"{op}"
public instance : ToString BinOp where toString := BinOp.toString
