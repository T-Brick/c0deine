/- C0deine - ValueSize
   Annotation for indicating what the size of some register/temp/variable should
   be.
   - Thea Brick
 -/
module
namespace C0deine

public inductive ValueSize
| byte
| word
| double
| quad
deriving DecidableEq

namespace ValueSize

public def bytes : ValueSize → Nat
  | .byte   => 1
  | .word   => 2
  | .double => 4
  | .quad   => 8

public def bits : ValueSize → Nat
  | .byte   => 8
  | .word   => 16
  | .double => 32
  | .quad   => 64

public def toString : ValueSize → String
  | byte   => "b"
  | word   => "w"
  | double => "l"
  | quad   => "q"
public instance : ToString ValueSize where toString := ValueSize.toString

end ValueSize

public structure Sized (α : Type) where
  size : ValueSize
  data : α
deriving DecidableEq
