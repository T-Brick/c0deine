/- C0deine - Symbol
   Utilities for creating fresh symbols.
   - James Gallicchio
 -/
module
public import Lean
import C0deine.AuxDefs

namespace C0deine

public structure Symbol where
  name : String
  id : UInt64
deriving DecidableEq, Inhabited, Repr, Lean.ToExpr

public instance : ToString Symbol where toString s := s.name
public instance : Hashable Symbol where hash s := hash s.id
public instance : Ord Symbol where compare s1 s2 := Ord.compare s1.id s2.id

public def Symbol.main : Symbol := ⟨"main", 0⟩

@[reducible, expose] public def Symbol.Map (α : Type) := Std.HashMap Symbol α
public def Symbol.Map.empty : Symbol.Map α  := Std.HashMap.emptyWithCapacity
