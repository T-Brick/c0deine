import C0deine.AuxDefs
import C0deine.Experimental.Prover.SyntaxTree.Pst

namespace C0deine.Pst.Dynamics

open Numbers Tst

/- TODO: should be abstracted for the various dynamics -/
inductive Exception
| memory
| arithmetic
| abort
| error (msg : String)
deriving Inhabited, Repr

inductive Address
| ref : Nat → Address
| null : Address
deriving Inhabited, Repr

def Address.toNat : Address → Nat
  | .ref n => n
  | .null  => 0

def Address.toInt32 : Address → _root_.Int32 := (·.toNat.toInt32)

-- should this take in a type/be enforced?
inductive Value
| num  : _root_.Int32 → Value
| char : Char → Value
| str  : String → Value
| «true» | «false»
| nothing
| addr : Address → Value
| struct : (Symbol → Value) → Value
| arr : List Value → Value
deriving Inhabited

inductive BinOp
| int (op : BinOp.Int)
| cmp (op : Comparator)

open Typ.Notation in
inductive TypeValue : Value → Typ → Type
| num     : TypeValue (.num  i) (int)
| char    : TypeValue (.char c) (char)
| string  : TypeValue (.str  s) (string)
| «true»  : TypeValue .true     (bool)
| «false» : TypeValue .false    (bool)
| ptr     : TypeValue (.addr a) (ty *) -- todo is this right?
| arr     : TypeValue (.addr a) (τ[])  --      should check heap?
-- todo finish

open Typ.Notation in
inductive Default : Typ → Value → Type
| int    : Default (int)        (.num 0)
| bool   : Default (bool)       (.false)
| char   : Default (char)       (.char (.ofNat 0))
| str    : Default (string)     (.addr .null)
| ptr    : Default (t *)        (.addr .null)
| struct : Default (struct t)   (.addr .null)     -- todo: is this right?
| arr    : Default (t[])        (.addr .null)


/- Continuation frames can result in a value or an address
    importantly, addresses are just the intermediate results, they aren't
    the same as addresses computed by `alloc`, etc.
-/
inductive Cont.Res | val | addr

/- merge Cont and ContFrame from the lecture notes bc of addressing modalities
-/
-- todo: should there be more type enforcement here?
-- variable (Δ : GCtx) (Γ : FCtx) in
open Typ.Notation in
inductive Cont : Cont.Res → Type
| nil : Cont .val                                          -- ·
| unop_int : UnOp.Int → Cont .val → Cont .val              -- op _
| unop_bool : UnOp.Bool → Cont .val → Cont .val
| binop_int₁                                               -- _ ⊕ e
  : BinOp.Int → Expr → Cont .val → Cont .val
| binop_eq₁
  : Comparator → Expr → Cont .val → Cont .val
| binop_rel_int₁
  : Comparator → Expr → Cont .val → Cont .val
| binop_rel_char₁
  : Comparator → Expr → Cont .val → Cont .val
| binop_int₂                                               -- c ⊕ _
  : Value → BinOp.Int → Cont .val → Cont .val
| binop_eq₂
  : Value → Comparator → Cont .val → Cont .val
| binop_rel_int₂
  : Value → Comparator → Cont .val → Cont .val
| binop_rel_char₂
  : Value → Comparator → Cont .val → Cont .val
| and                                                      -- _ && e
  : Expr → Cont .val → Cont .val
| or                                                       -- _ || e
  : Expr → Cont .val → Cont .val
| ternop                                                   -- _ ? e₁ : e₂
  : Expr → Expr → Cont .val → Cont .val
-- | app                                                      -- f(vs,_,es)
--   : (f : Symbol)
--   → (arity : Nat)
--   → (vs : List Value)
--   → (τs : Fin arity → Typ)
--   → (args : (i : Fin arity) → Expr Δ Γ (τs i))
--   → (next_arg : Nat)
--   → next_arg ≤ arity
--   → Cont .val
--   → Cont .val
| alloc_arr  : Typ → Cont .val → Cont .val                 -- alloc_array(τ,_)
| dot        : Symbol → Cont .addr → Cont .addr            -- &(_.f)
| deref      : Cont .val → Cont .addr                      -- *_
| index₁                                                   -- &(_[e])
  : Expr → Cont .addr → Cont .val
| index₂     : Address → Cont .addr → Cont .val            -- &(a[_])
| stmt       : Stmt → Cont .val → Cont .val                -- s
| seq_stmt   : List Stmt → Cont .val → Cont .val
| assn₁                                                    -- assn(_, e)
  : Expr → Cont .val → Cont .addr
| assn₂      : Address → Cont .val → Cont .val             -- assn(a, _)
| assn_var   : Symbol → Cont .val → Cont .val              -- assn(x, _)
| ite                                                      -- if(_, s₁, s₂)
  : List Stmt → List Stmt → Cont .val → Cont .val
| «while»                                                  -- while(_){...}
  : List Stmt → Cont .val → Cont .val
| «return»   : Cont .val                                   -- return _
| assert     : Cont .val → Cont .val                       -- assert(_)
| error      : Cont .val → Cont .val                       -- error(_)
| discard    : Cont .val → Cont .val                       -- discard

instance : Inhabited (Cont .val) := ⟨.nil⟩

-- def Cont.consStmtList (K : Cont .val) : List Stmt → Cont .val
--   | [] => K
--   | s :: stmts => .stmt s (consStmtList K stmts)

inductive DynResult : Type
| val      : Value → Cont r → DynResult
| eval     : Expr → Cont r → DynResult
| exec     : Stmt → Cont r → DynResult
| exec_seq : List Stmt → Cont r → DynResult
| exn      : Exception → DynResult
| nop      : Cont r → DynResult       -- maybe move into AST
| res      : _root_.Int32 → DynResult
deriving Inhabited


def Environment := Symbol → Option Value

namespace Environment

def empty : Environment := fun _ => .none
instance : Inhabited Environment := ⟨empty⟩
instance : EmptyCollection Environment := ⟨empty⟩


def update (η : Environment) (x : Symbol) (v : Value) : Environment :=
  Function.update η x v

def find! (η : Environment) (x : Symbol) : Value :=
  match η x with
  | .none   => panic! s!"var not found"
  | .some v => v

def ofLists (params : List (Typ.Typed Symbol))
            (vargs : List Value)
            : Environment :=
  List.zip params vargs
  |>.foldl (fun η (p, v) => η.update p.data v) Environment.empty

instance : EmptyCollection Environment := ⟨empty⟩

end Environment

structure StackFrame where
  Δ : GCtx
  Γ : FCtx
  environment : Environment
  continuation : Cont .val
deriving Inhabited


/- TODO: this implementation is based on the AST dynamics, which doesn't have
    convient access to type information like we do in the TST. We can leverage
    the type information to have a more "realworld" representation of the heap.
 -/
structure Heap where
  data : Nat → Option Value
  next : Nat
deriving Inhabited

namespace Heap

def empty : Heap := { data := fun _ => .none, next := 0 }
instance : Inhabited Heap := ⟨empty⟩
instance : EmptyCollection Heap := ⟨empty⟩

def update (H : Heap) (a : Nat) (v : Value) : Heap :=
  { data := Function.update H.data a v, next := H.next }

def find (H : Heap) : Address → Value ⊕ Exception
  | .null => .inr .memory
  | .ref a =>
    match H.data a with
    | .none => .inr .memory
    | .some v => .inl v

def add (H : Heap) (v : Value) : Address × Heap :=
  (.ref H.next, ⟨fun a => if a = H.next then v else H.data a, H.next + 1⟩)

end Heap

inductive Step.UnOp : UnOp → Value → Value → Prop
| int_neg : UnOp (.int .neg)  (.num c) (.num (-c))
| int_not : UnOp (.int .not)  (.num c) (.num (~~~c))
| neg_t   : UnOp (.bool .neg) (.true)  (.false)
| neg_f   : UnOp (.bool .neg) (.false) (.true)


def Step.ofNum : _root_.Int32 → Value ⊕ Exception := .inl ∘ .num

def Step.ofNum_exn : Option _root_.Int32 → Value ⊕ Exception
  | .none => .inr .arithmetic
  | .some i => .inl (.num i)

/- TODO: these are based on WASM's spec. Need to double check the edge cases
    potentially `INT_MIN % -1` would be incorrect here.
    (this TODO should probably be resolved in the Numbers library impl)
-/
inductive Step.BinOp.Int : Value → BinOp.Int → Value → Value ⊕ Exception → Prop
| add : BinOp.Int (.num c₁) (.plus)  (.num c₂) (ofNum     (c₁ + c₂))
| sub : BinOp.Int (.num c₁) (.minus) (.num c₂) (ofNum     (c₁ - c₂))
| mul : BinOp.Int (.num c₁) (.times) (.num c₂) (ofNum     (c₁ * c₂))
| div : BinOp.Int (.num c₁) (.div)   (.num c₂) (ofNum_exn (c₁ / c₂))
| mod : BinOp.Int (.num c₁) (.mod)   (.num c₂) (ofNum_exn (c₁ % c₂))
| and : BinOp.Int (.num c₁) (.and)   (.num c₂) (ofNum     (c₁ &&& c₂))
| xor : BinOp.Int (.num c₁) (.xor)   (.num c₂) (ofNum     (c₁ ^^^ c₂))
| or  : BinOp.Int (.num c₁) (.or)    (.num c₂) (ofNum     (c₁ ||| c₂))
| lsh : BinOp.Int (.num c₁) (.lsh)   (.num c₂) (ofNum     (c₁ <<< c₂))
| rsh : BinOp.Int (.num c₁) (.rsh)   (.num c₂) (ofNum     (c₁ >>> c₂))


def Step.ofBool : Bool → Value
  | true  => .true
  | false => .false

inductive Step.BinOp.Cmp : Value → Comparator → Value → Value → Prop
| lt  : BinOp.Cmp (.num c₁) (.less         ) (.num c₂) (ofBool (c₁ < c₂))
| gt  : BinOp.Cmp (.num c₁) (.greater      ) (.num c₂) (ofBool (c₁ > c₂))
| eq  : BinOp.Cmp (.num c₁) (.equal        ) (.num c₂) (ofBool (c₁ = c₂))
| ne  : BinOp.Cmp (.num c₁) (.not_equal    ) (.num c₂) (ofBool (c₁ ≠ c₂))
| le  : BinOp.Cmp (.num c₁) (.less_equal   ) (.num c₂) (ofBool (c₁ ≤ c₂))
| ge  : BinOp.Cmp (.num c₁) (.greater_equal) (.num c₂) (ofBool (c₁ ≥ c₂))


structure State where
  H : Heap
  S : List StackFrame
  η : Environment
  r : DynResult

local notation:50 H:51 " ; " S:51 " ; " η:51 " |= " r:51 => State.mk H S η r

-- open Typ.Notation in
-- inductive Step.App : State → State → Prop
-- | app_args
--   : {h : Γ.syms f = .some (.func stat)}
--   → {τs : Fin stat.type.arity → Typ}
--   → {eq : ∀ i, (stat.type.argTys i).equiv (τs i)}
--   → {args : (i : Fin stat.type.arity) → Expr Δ Γ (τs i)}
--   → (arg_length : stat.type.arity > 0)
--   → App (H; S; η |= .eval (.app f h τs eq args) K)
--         (H; S; η |=
--            .eval (args ⟨0, arg_length⟩)
--                  (.app f stat.type.arity .nil τs args 1 (by linarith) K)
--         )
-- | app_args_cont
--   : (n_lt : n < arity)
--   → App (H; S; η |= .val v (.app f arity vargs τs args n h K))
--         (H; S; η |=
--            .eval (args ⟨n, n_lt⟩)
--                  (.app f arity (vargs ++ [v]) τs args (n + 1) (by linarith) K)
--         )
-- | app_args_call
--   : {K : Cont .val}
--   → n = arity
--   → p.findFuncDef f = some fd
--   → App (H; S; η |= .val v (.app f arity vargs τs args n h K))
--         (H; (⟨Δ, Γ, η, K⟩::S); (Environment.ofLists fd.2.params vargs) |=
--            .exec_seq body .nil
--         )
-- | app_args_extern_nonvoid
--   : p.findExternDecl f = some fd
--   → (H' : Heap)
--   → fd.2.ret = some τ
--   → TypeValue res τ
--   → App (H ; S; η |= .val v (.app f arity vargs τs args n h K))
--         (H'; S; η |= .val res K)
-- | app_args_extern_void
--   : p.findExternDecl f = some fd
--   → (H' : Heap)
--   → fd.2.ret = none
--   → App (H ; S; η |= .val v (.app f arity vargs τs args n h K))
--         (H'; S; η |= .nop K)
-- | app_unit_extern_nonvoid
--   : {h : Γ.syms f = .some (.func status)}
--   → {τs : Fin status.type.arity → Typ}
--   → {eq : ∀ i, (status.type.argTys i).equiv (τs i)}
--   → {args : (i : Fin status.type.arity) → Expr Δ Γ (τs i)}
--   → p.findExternDecl f = some fd
--   → (H' : Heap)
--   → TypeValue res status.type.retTy
--   → App (H ; S; η |= .eval (.app f h τs eq args) K)
--         (H'; S; η |= .val res K)
-- | app_unit_extern_void
--   : {h : Γ.syms f = .some (.func status)}
--   → {τs : Fin status.type.arity → Typ}
--   → {eq : ∀ i, (status.type.argTys i).equiv (τs i)}
--   → {args : (i : Fin status.type.arity) → Expr Δ Γ (τs i)}
--   → status.type.arity = 0
--   → p.findExternDecl f = some fd
--   → (H' : Heap)
--   → fd.2.ret = none
--   → App (H ; S; η |= .eval (.app f h τs eq args) K)
--         (H'; S; η |= .nop K)
-- | app_unit_call
--   : {h : Γ.syms f = .some (.func status)}
--   → {τs : Fin status.type.arity → Typ}
--   → {eq : ∀ i, (status.type.argTys i).equiv (τs i)}
--   → {args : (i : Fin status.type.arity) → Expr Δ Γ (τs i)}
--   → status.type.arity = 0
--   → p.findFuncDef f = some fd
--   → App (H; S; η |= .eval (.app f h τs eq args) K)
--         (H; (⟨Δ, Γ, η, K⟩ :: S); {} |= .exec_seq (fd.2.body).toList .nil)


open Typ.Notation in
inductive Step.Expr : State → State → Prop
| num
  : Expr (H; S; η |= .eval (.num c) K)
         (H; S; η |= .val  (.num c) K)
| char
  : Expr (H; S; η |= .eval (.char c) K)
         (H; S; η |= .val  (.char c) K)
| str
  : Expr (H; S; η |= .eval (.str s) K)
         (H; S; η |= .val  (.str s) K)
| «true»
  : Expr (H; S; η |= .eval (.true) K)
         (H; S; η |= .val  (.true) K)
| «false»
  : Expr (H; S; η |= .eval (.false) K)
         (H; S; η |= .val  (.false) K)
| null
  : Expr (H; S; η |= .eval (.null)     K)
         (H; S; η |= .val  (.addr .null) K)
| unop_int
  : Expr (H; S; η |= .eval (.unop_int op e) K)
         (H; S; η |= .eval e.data (.unop_int op K))
| unop_bool
  : Expr (H; S; η |= .eval (.unop_bool op e) K)
         (H; S; η |= .eval e.data (.unop_bool op K))
| unop_int_res
  : Step.UnOp (.int op) c v
  → Expr (H; S; η |= .val c (.unop_int op K))
         (H; S; η |= .val v K)
| unop_bool_res
  : Step.UnOp (.bool op) c v
  → Expr (H; S; η |= .val c (.unop_bool op K))
         (H; S; η |= .val v K)
| binop_int₁
  : Expr (H; S; η |= .eval (.binop_int op ⟨(int), e₁⟩ ⟨(int), e₂⟩) K)
          (H; S; η |= .eval e₁ (.binop_int₁ op e₂ K))
| binop_int₂
  : Expr (H; S; η |= .val c₁ (.binop_int₁ op e₂ K))
          (H; S; η |= .eval e₂ (.binop_int₂ c₁ op K))
| binop_int
  : Step.BinOp.Int c₁ op c₂ (.inl v)
  → Expr (H; S; η |= .val c₂ (.binop_int₂ c₁ op K))
          (H; S; η |= .val v K)
| binop_int_exn
  : Step.BinOp.Int c₁ op c₂ (.inr exn)
  → Expr (H; S; η |= .val c₂ (.binop_int₂ c₁ op K))
          (H; S; η |= .exn exn)
| binop_eq₁
  : Expr (H; S; η |= .eval (.binop_eq op e₁ e₂) K)
          (H; S; η |= .eval e₁.data (.binop_eq₁ op e₂.data K))
| binop_eq₂
  : Expr (H; S; η |= .val c₁ (.binop_eq₁ op e₂ K))
          (H; S; η |= .eval e₂ (.binop_eq₂ c₁ op K))
| binop_eq
  : Step.BinOp.Cmp c₁ op c₂ v
  → Expr (H; S; η |= .val c₂ (.binop_eq₂ c₁ op K))
          (H; S; η |= .val v K)
| binop_rel_int₁
  : Expr (H; S; η |= .eval (.binop_rel_int op e₁ e₂) K)
          (H; S; η |= .eval e₁.data (.binop_rel_int₁ op e₂.data K))
| binop_rel_int₂
  : Expr (H; S; η |= .val c₁ (.binop_rel_int₁ op e₂ K))
          (H; S; η |= .eval e₂ (.binop_rel_int₂ c₁ op K))
| binop_rel_int
  : Step.BinOp.Cmp c₁ op c₂ v
  → Expr (H; S; η |= .val c₂ (.binop_rel_int₂ c₁ op K))
          (H; S; η |= .val v K)
| binop_rel_char₁
  : Expr (H; S; η |= .eval (.binop_rel_char op e₁ e₂) K)
          (H; S; η |= .eval e₁.data (.binop_rel_char₁ op e₂.data K))
| binop_rel_char₂
  : Expr (H; S; η |= .val c₁ (.binop_rel_char₁ op e₂ K))
          (H; S; η |= .eval e₂ (.binop_rel_char₂ c₁ op K))
| binop_rel_char
  : Step.BinOp.Cmp c₁ op c₂ v
  → Expr (H; S; η |= .val c₂ (.binop_rel_char₂ c₁ op K))
          (H; S; η |= .val v K)
| and₁
  : Expr (H; S; η |= .eval (.binop_bool .and e₁ e₂) K)
          (H; S; η |= .eval e₁.data (.and e₂.data K))
| and₂
  : Expr (H; S; η |= .val .true (.and e₂ K))
          (H; S; η |= .eval e₂ K)
| and_sc
  : Expr (H; S; η |= .val .false (.and e₂ K))
          (H; S; η |= .val .false K)
| or₁
  : Expr (H; S; η |= .eval (.binop_bool .or e₁ e₂) K)
          (H; S; η |= .eval e₁.data (.or e₂.data K))
| or₂
  : Expr (H; S; η |= .val .false (.or e₂ K))
          (H; S; η |= .eval e₂ K)
| or_sc
  : Expr (H; S; η |= .val .true (.or e₂ K))
          (H; S; η |= .val .true K)
| ternop
  : Expr (H; S; η |= .eval (.ternop cc tt ff) K)
         (H; S; η |= .eval cc.data (.ternop tt.data ff.data K))
| ternop_t
  : Expr (H; S; η |= .val .true (.ternop tt ff K))
         (H; S; η |= .eval tt K)
| ternop_f
  : Expr (H; S; η |= .val .false (.ternop tt ff K))
         (H; S; η |= .eval ff K)
-- | app : Step.App s₁ s₂ → Expr s₁ s₂
| alloc
  : Default τ v
  → H.add v = (a, H')
  → Expr (H ; S; η |= .eval (.alloc τ) K)
         (H'; S; η |= .val (.addr a) K)
| alloc_array
  : Expr (H; S; η |= .eval (.alloc_array τ e) K)
         (H; S; η |= .eval e.data (.alloc_arr τ K))
| alloc_array_lt_zero
  : n < 0
  → Expr (H; S; η |= .val (.num n) (.alloc_arr τ K))
         (H; S; η |= .exn .memory)
| alloc_array_val
  : n ≥ 0
  → Default τ v
  → H.add (.arr (List.ofFn (n := n.toInt.toNat) (fun _ => v))) = (a, H')
  → Expr (H ; S; η |= .val (.num n) (.alloc_arr τ K))
         (H'; S; η |= .val (.addr a) K)
| var
  : Expr (H; S; η |= .eval (.var x) K)
         (H; S; η |= .val (η.find! x) K)
| dot
  : Expr (H; S; η |= .eval (.dot e f) K)
         (H; S; η |= .eval e.data (.dot f K))
| dot_val
  : Expr (H; S; η |= .val (.struct fields) (.dot f K))
         (H; S; η |= .val (fields f) K)
| dot_null
  : Expr (H; S; η |= .val (.addr .null) (.dot f K))
         (H; S; η |= .exn .memory)
| deref₁
  : Expr (H; S; η |= .eval (.deref e) K)
         (H; S; η |= .eval e.data (.deref K))
| deref_val
  : H.find a = .inl v
  → Expr (H; S; η |= .val (.addr a) (.deref K))
         (H; S; η |= .val v K)
| deref_exn
  : H.find a = .inr exn
  → Expr (H; S; η |= .val (.addr a) (.deref K))
         (H; S; η |= .exn exn)
| index₁
  : Expr (H; S; η |= .eval (.index e₁ e₂) K)
         (H; S; η |= .eval e₁.data (.index₁ e₂.data K))
| index₂
  : Expr (H; S; η |= .val (.addr a) (.index₁ e₂ K))
         (H; S; η |= .eval e₂ (.index₂ a K))
| index_val
  : H.find a = .inl (.arr arr)
  → (bound_l : 0 ≤ i)
  → (bound_u : i.toInt.toNat < arr.length)
  → Expr (H; S; η |= .val (.num i) (.index₂ a K))
         (H; S; η |= .val (arr.get ⟨i.toInt.toNat, bound_u⟩) K)
| index_lt_zero
  : H.find a = .inl (.arr arr)
  → i < 0
  → Expr (H; S; η |= .val (.num i) (.index₂ a K))
         (H; S; η |= .exn .memory)
| index_gt_length
  : H.find a = .inl (.arr arr)
  → i.toInt.toNat ≥ arr.length
  → Expr (H; S; η |= .val (.num i) (.index₂ a K))
         (H; S; η |= .exn .memory)
| index_null
  : H.find a = .inr exn
  → Expr (H; S; η |= .val i (.index₂ a K))
         (H; S; η |= .exn exn)
/- Result/Length not implemented here since we don't not execute that code
    in our current model. -/


inductive Step.Stmt : State → State → Prop
| decl
  : Stmt (H; S; η |= .exec (.decl ⟨τ, x⟩ body) K)
         (H; S; (η.update x .nothing) |= .exec_seq body K)
| decl_assn
  : Stmt (H; S; η |= .exec (.decl_init ⟨τ, x⟩ e body) K)
         (H; S; (η.update x .nothing) |=
            .eval e.data (.assn_var x (.seq_stmt body K))
         )
| assn_var_eq₁
  : Stmt (H; S; η |= .exec (.assign_var ⟨_, .var x⟩ e) K)
         (H; S; η |= .eval e.data (.assn_var x K))
| assn_var_eq₂
  : Stmt (H; S; η |= .val v (.assn_var x K))
         (H; S; (η.update x v) |= .nop K)
| assn_addr_eq₁
  : Stmt (H; S; η |= .exec (.assign lv e) K)
         (H; S; (η.update x v) |= .eval lv.data.toExpr (.assn₁ e.data K))
| assn_addr_eq₂
  : Stmt (H; S; η |= .val (.addr a) (.assn₁ e K))
         (H; S; η |= .eval e (.assn₂ a K))
| assn_addr_eq_val
  : Stmt (H; S; η |= .val v (.assn₂ (.ref a) K))
         ((H.update a v); S; η |= .nop K)
| assn_addr_null
  : Stmt (H; S; η |= .val v (.assn₂ .null K))
         (H; S; η |= .exn .memory)
| assn_var_op
  : Stmt (H; S; η |= .exec (.asnop ⟨_, .var x⟩ op e) K)
         (H; S; η |= .eval (.var x) (.binop_int₁ op e.data
                                        (.assn_var x K)))
| assn_addr_op_val
  : H.find a = .inl (.num da)
  → Stmt (H; S; η |= .val (.num c) (.assn₂ a K))
         (H; S; η |= .eval (.binop_int op ⟨_, .num da⟩ ⟨_, .num c⟩) K)
| assn_addr_op_exn
  : H.find a = .inr exn
  → Stmt (H; S; η |= .val (.num c) (.assn₂ a K))
         (H; S; η |= .exn exn)
| exp₁
  : Stmt (H; S; η |= .exec (.expr e) K)
         (H; S; η |= .eval e.data (.discard K))
| exp₂
  : Stmt (H; S; η |= .val v (.discard K))
         (H; S; η |= .nop K)
| ite
  : Stmt (H; S; η |= .exec (.ite e tt ff) K)
         (H; S; η |= .eval e.data (.ite tt ff K))
| ite_t
  : Stmt (H; S; η |= .val .true (.ite tt ff K))
         (H; S; η |= .exec_seq tt K)
| ite_f
  : Stmt (H; S; η |= .val .false (.ite tt ff K))
         (H; S; η |= .exec_seq ff K)
| while
  : Stmt (H; S; η |= .exec (.while e annos body) K)
         (H; S; η |=
          .exec (.ite e (body ++ (.while e annos body) :: .nil) .nil) K
         )
| return_val₁
  : Stmt (H; S; η |= .exec (.return_tau e) K)
         (H; S; η |= .eval e.data .return)
| return_main
  : Stmt (H; .nil; η |= .val (.num c) .return)
         (H; .nil; η |= .res c)
| return_val₂
  : Stmt (H; (frame :: S); η |= .val v .return)
         (H; S; frame.environment |= .val v frame.continuation)
| return_none
  : Stmt (H; (frame :: S); η |= .exec (.return_void) K)
         (H; S; frame.environment |= .nop frame.continuation)
| assert
  : Stmt (H; S; η |= .exec (.assert e) K)
         (H; S; η |= .eval e.data (.assert K))
| assert_t
  : Stmt (H; S; η |= .val .true (.assert K))
         (H; S; η |= .nop K)
| assert_f
  : Stmt (H; S; η |= .val .false (.assert K))
         (H; S; η |= .exn .abort)
| error₁
  : Stmt (H; S; η |= .exec (.error e) K)
         (H; S; η |= .eval e.data (.error K))
| error₂
  : Stmt (H; S; η |= .val (.str s) (.error K))
         (H; S; η |= .exn (.error s))
/- We skip over annotations because they are not executed.

    TODO: this might need to be changed in order to reason about code, since
      technically an annotation should add a new goal into the Lean state.
      Likewise, this change also needs to apply to the `while` step which also
      ignores annotations.
 -/
| anno
  : Stmt (H; S; η |= .exec (.anno a) K)
         (H; S; η |= .nop K)


inductive Step.ExecSeq : State → State → Prop
| nil
  : ExecSeq (H; S; η |= .exec_seq [] K)
            (H; S; η |= .nop K)
| cons
  : ExecSeq (H; S; η |= .exec_seq (s :: ss) K)
            (H; S; η |= .exec s (.seq_stmt ss K))

inductive Step.Nop : State → State → Prop
| seq_stmt
  : Nop (H; S; η |= .nop (.seq_stmt ss K))
        (H; S; η |= .exec_seq ss K)

/- TODO: should also track IO interactions à la Mario's C0 impl and CompCert -/
open Typ.Notation in
inductive Step : State → State → Prop
| expr : Step.Expr s₁ s₂ → Step s₁ s₂
| stmt : Step.Stmt s₁ s₂ → Step s₁ s₂
| exec_seq : Step.ExecSeq s₁ s₂ → Step s₁ s₂
| nop : Step.Nop s₁ s₂ → Step s₁ s₂
| ret : Step (H; S; η |= .val (.num n) .return) (H; S; η |= .res n)

def StepsN : Nat → State → State → Prop
  | 0   => fun s₁ s₂ => s₁ = s₂
  | 1   => Step
  | n+1 => fun s₁ s₃ => ∃ s₂, StepsN n s₁ s₂ ∧ Step s₂ s₃

def Steps : State → State → Prop := (∃ n, StepsN n · ·)
