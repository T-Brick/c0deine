module
public import C0deine.Type.Tst

namespace C0deine.Type.Purity

abbrev TyVar := Nat

inductive Tag
| atom      -- data that doesn't make sense to have read/write (e.g. ints)
| readonly  -- readonly data
| mutable   -- read/write data
| unknown : TyVar → Tag -- tyvar to be resolved later
deriving DecidableEq, Hashable

def Tag.toString : Tag → String
  | .atom => "atom"
  | .readonly => "readonly"
  | .mutable => "mutable"
  | .unknown x => s!"unknown {x}"
instance : ToString Tag where toString := Tag.toString

inductive Constraint
| eq : Tag → Tag → Constraint
| max : Tag → Tag → Tag → Constraint -- the first is the most restrictive

def Constraint.contradiction : Constraint → Bool
  | .eq .readonly .mutable => true
  | .eq .mutable .readonly => true
  | _ => false -- todo: am i missing some?

/- Replaces t₁ with t₂ in the constraint -/
def Constraint.rewrite (t₁ t₂ : Tag) : Constraint → Constraint
  | .eq ct₁ ct₂ =>
    let ct₁' := if ct₁ == t₁ then t₂ else ct₁
    let ct₂' := if ct₂ == t₁ then t₂ else ct₂
    .eq ct₁' ct₂'
  | .max ct₁ ct₂ ct₃ =>
    let ct₁' := if ct₁ == t₁ then t₂ else ct₁
    let ct₂' := if ct₂ == t₁ then t₂ else ct₂
    let ct₃' := if ct₃ == t₁ then t₂ else ct₃
    .max ct₁' ct₂' ct₃'

def Constraint.reduceMax : Constraint → Constraint
  | .max t .mutable .mutable => .eq t .mutable
  | .max t .readonly _ => .eq t .readonly
  | .max t _ .readonly => .eq t .readonly
  | .max t₁ .atom t₂ => .eq t₁ t₂
  | .max t₁ t₂ .atom => .eq t₁ t₂
  | c => c

def Constraint.toString : Constraint → String
  | .eq t₁ t₂ => s!"{t₁} = {t₂}"
  | .max t t₁ t₂ => s!"{t} = max({t₁}, {t₂})"
instance : ToString Constraint where toString := Constraint.toString

def VarCtx := Symbol.Map Tag
def VarCtx.empty : VarCtx := Symbol.Map.empty

def PureSet := Symbol.Map Unit
def PureSet.empty : PureSet := Symbol.Map.empty

public abbrev Error := String
@[inline] def Error.hint :=
  "Functions that are used in contracts must be pure, i.e. \
   they may only modify memory that they create."

end Purity

structure Purity.State where
  vars : VarCtx
  fresh_ty_var : TyVar
  constraints : List Constraint

def Purity := ExceptT Purity.Error (StateM Purity.State)
instance : Monad Purity := show Monad (ExceptT _ _) from inferInstance
instance : MonadStateOf Purity.State Purity where
  get s         := ⟨.ok s, s⟩
  set s _       := ⟨.ok (), s⟩
  modifyGet f s := (f s).map .ok id

namespace Purity

open Tst

def newUnknown : Purity Tag := fun s =>
  (pure (.unknown s.fresh_ty_var), { s with fresh_ty_var := s.fresh_ty_var + 1})

def getVar (x : Symbol) : Purity Tag := do
  let s ← get
  match s.vars.get? x with
  | .some t => return t
  | .none =>
    let t := .unknown s.fresh_ty_var
    let vars := s.vars.insert x t
    let fresh_ty_var := s.fresh_ty_var + 1
    set { s with vars, fresh_ty_var }
    return t

def setVar (x : Symbol) (t : Tag) : Purity Unit := fun s =>
  (pure (), { s with vars := s.vars.insert x t })

def addConstraint (c : Constraint) (err : Unit → String) : Purity Unit :=
  fun s =>
    let c := c.reduceMax
    if ¬c.contradiction then
      (pure (), { s with constraints := c :: s.constraints })
    else (throw (err ()), s)

def exprConstraints (expr : Expr Δ Γ τ) : Purity Tag := do
  match (dependent := true) expr with
  | .num _ _  => return .atom
  | .char _ _ => return .atom
  | .str _ _  => return .atom
  | .var x _  =>
    if τ.isMem then getVar x else return .atom
  | .true _   => return .atom
  | .false _  => return .atom
  | .null _   => return .mutable
  | .unopInt _ _ _ e => return .atom
  | .unopBool _ _ _ e => return .atom
  | .binopInt _ _ _ _ _ r
  | .binopBool _ _ _ _ _ r
  | .binopEq _ _ _ _ _ _ _
  | .binopCmpInt _ _ _ _ _ _ r
  | .binopCmpChar _ _ _ _ _ _ r => return .atom
  | .ternop (τ₂ := τ) _ _ _ tt ff _ =>
    if τ.isMem then
      let restt ← exprConstraints tt
      let resff ← exprConstraints ff
      let t ← newUnknown
      let _ ← addConstraint (.max t restt resff) (fun () => toString expr)
      return t
    return .atom
  | .app _ _ _ _ _ => return .atom
  | .alloc _ => return .mutable
  | .allocArray _ _ _ => return .mutable
  | .dot _ e _ _ _ => exprConstraints e
  | .deref _ e => exprConstraints e
  | .index _ _ e _ => exprConstraints e
  | .result _ => return .atom
  | .length _ _ => return .atom

def lvalueConstraints (lval : LValue Δ Γ τ) : Purity Tag := do
  match lval with
  | .var x _ => getVar x
  | .dot _ l _ _ _ => lvalueConstraints l
  | .deref _ l => lvalueConstraints l    -- todo check this
  | .index _ _ l _ => lvalueConstraints l -- todo check this

partial def stmtConstraints (stmt : Stmt Δ Γ ρ) : Purity Unit := do
  match stmt with
  | .decl _ _ body => body.toList.foldlM (fun _ => stmtConstraints) ()
  | .declInit x e _ _ body =>
    if x.type.isMem then
      let t ← exprConstraints e.val
      setVar x.data t
    body.toList.foldlM (fun _ => stmtConstraints) ()
  | .assignVar (τ₁ := τ) lhs _ rhs _ =>
    if τ.isMem then
      let tx ← lvalueConstraints lhs
      let te ← exprConstraints rhs.val
      let _ ← addConstraint (.eq tx .mutable)
        (fun () => s!"{lhs} is {tx} but is being mutated")
      addConstraint (.eq tx te) (fun () => s!"{lhs} is {tx} but ")
    else return ()
  | .assign lhs _ _ _ =>
    let tx ← lvalueConstraints lhs
    addConstraint (.eq tx .mutable)
      (fun () => s!"{lhs} is {tx} but is being mutated")
  | .asnop _ _ lhs _ rhs =>
    let tl ← lvalueConstraints lhs
    let tr ← exprConstraints rhs.val
    -- todo check!
    addConstraint (.eq tl tr)
      (fun () => s!"{lhs} is {tl} but is being assigned to a value that is {tr}")
  | .expr _ => return () -- todo check
  | .ite _ _ tt ff =>
    let _ ← tt.toList.foldlM (fun _ => stmtConstraints) ()
    ff.toList.foldlM (fun _ => stmtConstraints) ()
  | .while _ _ _ body => -- check annos??
    body.toList.foldlM (fun _ => stmtConstraints) ()
  | .returnVoid _ => return ()
  | .returnTau _ _ => return ()
  | .assert _ _ => return () -- check?
  | .error _ _ => return ()
  | .anno _ => return () -- check?

def stmtsConstraints (stmts : Stmt.List Δ Γ ρ) : Purity Unit :=
  stmts.toList.foldlM (fun _ stmt =>
    stmtConstraints stmt
    |>.tryCatch (fun e =>
      let stmtStr := toString stmt |>.replace "\n" "\n  "
      throw s!"In statement:\n  {stmtStr}\n{e}\n{Error.hint}"
    )
  ) ()

partial def solveConstraints : Purity Bool := do
  let s ← get
  let constraints := s.constraints
  work constraints
where work (constraints : List Constraint) : Purity Bool := do
  match constraints with
  | .nil => return true
  | c :: cs =>
    if c.contradiction then return false
    match c with
    | .eq t₁ t₂ => work (cs.map (Constraint.rewrite t₁ t₂))
    | .max _ _ _ => work (cs ++ [c.reduceMax])

def gdeclCheckPurity
    (calls : Calls)
    (g : GDecl Δ₁ Δ₂)
    : Except Purity.Error Bool := do
  match (dependent := true) g with
  | .fdef f =>
    let state : Purity.State := {
      vars := Symbol.Map.empty
      fresh_ty_var := 0
      constraints := []
    }
    let must_be_pure := calls.getD f.name false
    let state ← (fun _ => do
      if must_be_pure then
        let (exn, state) := f.params.foldlM (fun _ x =>
          setVar (Typed.data x) .readonly
        ) () state
        let _ ← exn
        return state
      else return state) ()
    let (exn, state) := stmtsConstraints f.body state
    let _ ← exn.tryCatch (fun e =>
      throw s!"\nFunction '{f.name}' is expected to be pure but isn't.\n{e}"
    )
    let is_pure ← solveConstraints state |>.fst
    if must_be_pure && !is_pure then
      throw s!"\nFunction {f.name} is expected to be pure but isn't.\n{Error.hint}"
    return is_pure
  | .fdecl _ => return true
  | .sdef _ => return true

def gdeclsCheckPurity
    (calls : Calls)
    (l : GDecl.List Δ₁ Δ₂)
    : Except Purity.Error Bool := do
  match (dependent := true) l with
  | .nil => return true
  | .cons gs g =>
    let _ ← gdeclsCheckPurity calls gs
    gdeclCheckPurity
        calls g
  | .update gs => gdeclsCheckPurity calls gs

public def checkPurity (p : Prog) : Except Purity.Error Unit := do
  let _ ← gdeclsCheckPurity p.pureFunctions p.body
  return
