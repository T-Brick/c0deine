/- C0deine - Label
   Utilities for generating fresh labels.
   - Thea Brick
 -/
module
public import Batteries

namespace C0deine

public structure Label where
  id : Nat
  name : Option String
deriving DecidableEq, Inhabited

namespace Label

@[inline] public def toString (l : Label) : String :=
  match l.name with
  | none => s!"L{l.id}"
  | some name => name

public instance : ToString Label := ⟨toString⟩
public instance : Repr Label := ⟨fun l _ => toString l⟩
public instance : Ord Label where compare l1 l2 := Ord.compare l1.id l2.id
public instance : Hashable Label where hash l := hash l.id


public def main   : Label := ⟨0, "main"⟩
public def calloc : Label := ⟨1, "calloc"⟩
public def free   : Label := ⟨2, "free"⟩
public def abort  : Label := ⟨3, "abort"⟩
public def error  : Label := ⟨4, "error"⟩
public def debug  : Label := ⟨5, "debug"⟩

public def startId := 6

@[inline, reducible, expose] public def Map (α : Type) := Std.HashMap Label α
public def Map.empty : Map α := Std.HashMap.emptyWithCapacity

end Label
