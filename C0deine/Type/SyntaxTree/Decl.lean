/- C0deine - TST.Decl
   Typed gloal declarations.
   - Thea Brick
 -/
module
public import C0deine.Type.SyntaxTree.Stmt

namespace C0deine.Tst

open Typ

public structure SDef where
  name : Symbol
  fields : List (Typed Symbol)

public structure FDecl (Δ : GCtx) where
  ret          : Option Typ
  name         : Symbol
  params       : List (Typed Symbol)
  startingFCtx : FCtx
  annos        : List (Anno.Function Δ startingFCtx)
  startingInitialiser : Initialised.Acc
    := Initialised.Acc.ofList (params.map (·.data))
  annos_initialised
    : Initialised.Anno.List (annos.map (·.val)) startingInitialiser

public structure FDef (Δ : GCtx) extends FDecl Δ where
  body : Stmt.List Δ (startingFCtx.addFunc name (Typ.flattenOpt ret) params) ret
  endingInitialiser : Initialised.Acc
  body_initialised : Initialised.Stmt.List body startingInitialiser endingInitialiser
  body_returns : Returns.Stmt.List body false true

public def GCtx.updateStruct (Δ : GCtx) (s : SDef) : GCtx :=
  let sig := ⟨Typed.toMap s.fields, true⟩
  { Δ with struct := Function.update Δ.struct s.name (some sig) }

public def GCtx.updateFunc (Δ : GCtx) (f : FDecl Δ) (defined : Bool) : GCtx :=
  let arity  := f.params.length
  let argTys := fun i => (f.params.get i).type
  let retTy := match f.ret with | none => .any | some τ => τ

  let defined' := -- can declare a function after defining it
    if let some (.func status) := Δ.symbols f.name then
      defined || status.defined
    else defined

  let sig : Status.Func := ⟨⟨arity, argTys, retTy⟩, defined'⟩
  { Δ with symbols := (FCtx.updateFunc ⟨Δ.symbols, retTy⟩ f.name sig).syms }

public inductive GDecl (Δ : GCtx) : GCtx → Type
| fdecl : (f : FDecl Δ) → GDecl Δ (Δ.updateFunc f false)
| fdef  : (f : FDef Δ)  → GDecl Δ (Δ.updateFunc f.toFDecl true)
| sdef  : (s : SDef)    → GDecl Δ (Δ.updateStruct s)

public inductive GDecl.List : GCtx → GCtx → Type
| nil    : GDecl.List Δ Δ
| cons   : GDecl.List Δ₁ Δ₂ → (g : GDecl Δ₂ Δ₃) → GDecl.List Δ₁ Δ₃
| update : GDecl.List Δ₁ Δ₂ → GDecl.List Δ₁ Δ₃

public instance : Inhabited (GDecl.List Δ Δ) := ⟨.nil⟩

public def GDecl.List.findFDef (lst : GDecl.List Δ₁ Δ₂) (f : Symbol)
    : Option ((Δ : GCtx) ×' (FDef Δ)) :=
  match lst with
  | .nil => none
  | .cons gs (.fdef fd) =>
    if f = fd.name then some ⟨_, fd⟩ else findFDef gs f
  | .cons gs _ => findFDef gs f
  | .update gs => findFDef gs f

public def GDecl.List.findFDecl (lst : GDecl.List Δ₁ Δ₂) (f : Symbol)
    : Option ((Δ : GCtx) ×' (FDecl Δ)) :=
  match lst with
  | .nil => none
  | .cons gs (.fdecl fd) =>
    if f = fd.name then some ⟨_, fd⟩ else findFDecl gs f
  | .cons gs _ => findFDecl gs f
  | .update gs => findFDecl gs f


/- Functions calls that a program makes
    True means the call is used in a contract, so the function must be pure.
-/
@[expose] public def Calls := Symbol.Map Bool
deriving Inhabited, EmptyCollection, Repr

public def Calls.merge (calls1 calls2 : Calls) : Calls :=
  calls1.mergeWith (fun _ x y => x || y) calls2


public structure Prog where
  headerGCtx    : GCtx
  header        : GDecl.List {} headerGCtx
  bodyGCtx      : GCtx
  body          : GDecl.List headerGCtx bodyGCtx
  pureFunctions : Calls
  functionCalls : Symbol.Map Calls
  strings       : List String

public instance : Inhabited Prog :=
  ⟨{ headerGCtx    := {}
   , header        := .nil
   , bodyGCtx      := {}
   , body          := .nil
   , pureFunctions := {}
   , functionCalls := {}
   , strings       := []
   }⟩

@[inline] public def Prog.findFuncDef (p : Prog) (f : Symbol)
    : Option ((Δ : GCtx) ×' (FDef Δ)) :=
  GDecl.List.findFDef p.body f

@[inline] public def Prog.findExternDecl (p : Prog) (f : Symbol)
    : Option ((Δ : GCtx) ×' (FDecl Δ)) :=
  GDecl.List.findFDecl p.header f


public instance : ToString SDef where
  toString s :=
    s!"struct {s.name}".append ("{".append ( s!"{s.fields}".append "};"))

public instance : ToString (FDecl Δ) where toString f :=
  s!"{f.ret} {f.name}({f.params})\n  {toString f.annos}"
public instance : ToString (FDef Δ) where
  toString f :=
    let str_anno := toString f.annos
    let str_body := (toString f.body).replace "\n" "\n  "
    s!"{f.ret} {f.name}({f.params})\n  {str_anno}{str_body}\nend {f.name}"

public def GDecl.toString : (GDecl Δ Δ') → String
  | .fdecl f => s!"{f}"
  | .fdef  f => s!"{f}"
  | .sdef  s => s!"{s}"
public instance : ToString (GDecl Δ Δ') where toString := GDecl.toString

public def GDecl.List.toStrings : GDecl.List Δ Δ' → _root_.List String
  | .nil => []
  | .cons gs g => g.toString :: gs.toStrings
  | .update gs => gs.toStrings

public instance : ToString Prog where
  toString prog :=
    let calls_str  := prog.functionCalls.toList.map (fun (f, calls) =>
        let is_pure := prog.pureFunctions.getD f false
        let calleeStr := calls.toList.map (fun (g, in_contract) =>
          if in_contract then s!"{g}*" else toString g
        ) |> String.intercalate ", "
        let callerStr := if is_pure then s!"{f}*" else toString f
        s!"{callerStr} --> {calleeStr}"
      )
      |> String.intercalate "\n  "
    let string_str := prog.strings.map (·.sanitise)
      |> String.intercalate "\n  - "
    let prog_str := prog.header.toStrings.reverse ++ prog.body.toStrings.reverse
      |> "\n\n".intercalate
    s!"-----  Calls  -----\n  {calls_str}\n
----- Strings -----\n  - {string_str}\n
----- Program -----\n\n{prog_str}\n
----- ------- -----\n"
