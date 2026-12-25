/- C0deine - Targets
   Target languages for c0deine as well as config settings for them.
   - Thea Brick
 -/
module
namespace C0deine

public inductive Target
| wasm  -- web assembly binary format
| wat   -- web assembly text format
| x64
| c
| c0bc  -- c0 bytecode
deriving Repr
public instance : Inhabited Target where default := .wat

public def Target.toString : Target → String
  | .wasm => "wasm"
  | .wat  => "wat"
  | .x64  => "x86-64"
  | .c    => "c"
  | .c0bc => "c0bc"
public instance : ToString Target := ⟨Target.toString⟩

public def Target.ofString (t : String) : Option Target :=
  match t.toLower with
  | "x86" | "x64" | "x86-64" | "x86_64" | "amd64" | "intel64"
           => some .x64
  | "wasm" => some .wasm
  | "wat"  => some .wat
  | "c"    => some .c
  | "c0bc" => some .c0bc
  | _      => none

public def Target.supported : List Target := [wasm, wat]
public def Target.supportedStr : String :=
  s!"Supported targets: '{"', '".intercalate (supported.map toString)}'"

public def Target.isBinaryFormat : Target → Bool
  | .wasm => true
  | .wat  => false
  | .x64  => false
  | .c    => false
  | .c0bc => true -- is this correct?

public def Target.isWasmFormat : Target → Bool
  | .wasm
  | .wat  => true
  | _     => false

namespace Wasm

public inductive Config.Main
| start    -- calls imported `conio.println` with the result
| «import» -- user must define a `c0deine.main` function that calls `_c0_main`
| «return» -- the `main` function simply returns the result of `_c0_main`

public structure Config where
  /- WASM allows users to define functions to be imported from external
      sources without having to be defined in the file.
  -/
  import_calloc : Bool
  import_abort  : Bool
  main          : Config.Main
  include_debug : Bool

public instance : Inhabited Config where default :=
  { import_calloc := false
  , import_abort  := true
  , main          := .start
  , include_debug := false
  }

end Wasm
