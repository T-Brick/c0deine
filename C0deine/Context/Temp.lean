/- C0deine - Temp
   Utilities for creating fresh temps.
   - Thea Brick
 -/
module
public import Batteries
public import C0deine.Utils.ValueSize

namespace C0deine

public structure Temp where
  id : Nat
  name : Option String
  ssa_number : Option Nat := .none
deriving DecidableEq, Inhabited, Hashable

namespace Temp

@[inline] public def toRawString (t : Temp) : String :=
  match t.name, t.ssa_number with
  | .none, .none => s!"t{t.id}"
  | .some n, .none => s!"t{t.id}_{n}"
  | .none, .some m => s!"t{t.id}{m.toSubscriptString}"
  | .some n, .some m => s!"t{t.id}_{n}{m.toSubscriptString}"

@[inline] public def toString (t : Temp) : String := "%" ++ t.toRawString

public instance : ToString Temp := ⟨toString⟩
public instance : Repr Temp := ⟨fun t _ => toString t⟩

-- reserved temps (useful for WASM)
public def general : Temp := { id := 0, name := .none } -- general purpose
public def index   : Temp := { id := 1, name := .none } -- indexing into arrays

public def startId := 2

def toNat : Temp → Nat := Temp.id
def toUInt64 : Temp → UInt64 := Nat.toUInt64 ∘ Temp.id

@[expose] public def Map (α : Type) := Std.HashMap Temp α
public def Map.empty : Map α := Std.HashMap.emptyWithCapacity

end Temp

@[reducible, expose] public def SizedTemp := Sized Temp
deriving DecidableEq

-- todo make this a debug flag?
@[inline] def SizedTemp.showSizeInString := false

@[inline, expose]
public def SizedTemp.temp (stemp : SizedTemp) : Temp := stemp.data
@[inline] public def SizedTemp.toString (stemp : SizedTemp) : String :=
  if showSizeInString
  then s!"{stemp.temp}^{stemp.size}"
  else stemp.temp.toString
public instance : ToString SizedTemp := ⟨SizedTemp.toString⟩
public instance : Repr SizedTemp := ⟨fun st _ => SizedTemp.toString st⟩
