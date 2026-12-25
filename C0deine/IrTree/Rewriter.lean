import C0deine.IrTree.IrTree
import C0deine.Type.Typ

namespace C0deine.IrTree

open Typ

class ExprRewriter (α : Type) where
  rewriteExpr : (Expr → Expr) → α → α
  rewriteExprM : [Monad m] → (Expr → m Expr) → α → m α
  rewriteExpr? : (Expr → Option Expr) → α → α :=
    fun f => rewriteExpr (fun e => (f e).getD e)
  rewriteExprM? : [Monad m] → (Expr → m (Option Expr)) → α → m α :=
    fun f => rewriteExprM (fun e => do return (← f e).getD e)

instance {α : Type} [ExprRewriter α] : ExprRewriter (Option α) where
  rewriteExpr := fun f => Option.map (ExprRewriter.rewriteExpr f)
  rewriteExprM := fun f => Option.mapM (ExprRewriter.rewriteExprM f)

instance {α : Type} [ExprRewriter α] : ExprRewriter (List α) where
  rewriteExpr := fun f => List.map (ExprRewriter.rewriteExpr f)
  rewriteExprM := fun f => List.mapM (ExprRewriter.rewriteExprM f)

class StmtRewriter (α : Type) where
  rewriteStmt : (Stmt → Option Stmt) → α → α
  rewriteStmtM : [Monad m] → (Stmt → m (Option Stmt)) → α → m α

instance {α : Type} [StmtRewriter α] : StmtRewriter (Option α) where
  rewriteStmt := fun f => Option.map (StmtRewriter.rewriteStmt f)
  rewriteStmtM := fun f => Option.mapM (StmtRewriter.rewriteStmtM f)

instance {α : Type} [StmtRewriter α] : StmtRewriter (List α) where
  rewriteStmt := fun f => List.map (StmtRewriter.rewriteStmt f)
  rewriteStmtM := fun f => List.mapM (StmtRewriter.rewriteStmtM f)

def Expr.rewrite (f : Expr → Expr) (e : Expr) : Expr :=
  match e with
  | .byte _ => f e
  | .const _ => f e
  | .temp _ => f e
  | .memory _ => f e
  | .binop op l r =>
    let l := ⟨l.type, rewrite f l.data⟩
    let r := ⟨r.type, rewrite f r.data⟩
    f (.binop op l r)
  | .and l r =>
    let l := ⟨l.type, rewrite f l.data⟩
    let r := ⟨r.type, rewrite f r.data⟩
    f (.and l r)
  | .or l r =>
    let l := ⟨l.type, rewrite f l.data⟩
    let r := ⟨r.type, rewrite f r.data⟩
    f (.or l r)

def Expr.rewriteM [Monad m] (f : Expr → m Expr) (e : Expr) : m Expr := do
  match e with
  | .byte _ => f e
  | .const _ => f e
  | .temp _ => f e
  | .memory _ => f e
  | .binop op l r =>
    let l := ⟨l.type, ← rewriteM f l.data⟩
    let r := ⟨r.type, ← rewriteM f r.data⟩
    f (.binop op l r)
  | .and l r =>
    let l := ⟨l.type, ← rewriteM f l.data⟩
    let r := ⟨r.type, ← rewriteM f r.data⟩
    f (.and l r)
  | .or l r =>
    let l := ⟨l.type, ← rewriteM f l.data⟩
    let r := ⟨r.type, ← rewriteM f r.data⟩
    f (.or l r)

instance : ExprRewriter Expr where
  rewriteExpr := Expr.rewrite
  rewriteExprM := Expr.rewriteM
instance : ExprRewriter (Typed Expr) where
  rewriteExpr := fun f te => ⟨te.type, Expr.rewrite f te.data⟩
  rewriteExprM := fun f te => do return ⟨te.type, ← Expr.rewriteM f te.data⟩

def Address.rewriteExpr (f : Expr → Expr) (addr : Address) : Address :=
  { base := ExprRewriter.rewriteExpr f addr.base
  , offset := addr.offset
  , index := ExprRewriter.rewriteExpr f addr.index
  , scale := addr.scale
  }

def Address.rewriteExprM [Monad m]
    (f : Expr → m Expr) (addr : Address) : m Address := do
  return {
    base := ← ExprRewriter.rewriteExprM f addr.base,
    offset := addr.offset,
    index := ← ExprRewriter.rewriteExprM f addr.index,
    scale := addr.scale
  }
instance : ExprRewriter Address where
  rewriteExpr := Address.rewriteExpr
  rewriteExprM := Address.rewriteExprM

def Check.rewriteExpr (f : Expr → Expr) (c : Check) : Check :=
  match c with
  | .null e => .null (ExprRewriter.rewriteExpr f e)
  | .shift e => .shift (ExprRewriter.rewriteExpr f e)
  | .bounds src index =>
      .bounds (ExprRewriter.rewriteExpr f src) (ExprRewriter.rewriteExpr f index)
  | .mod l r => .mod (ExprRewriter.rewriteExpr f l) (ExprRewriter.rewriteExpr f r)

def Check.rewriteExprM [Monad m]
    (f : Expr → m Expr) (c : Check) : m Check := do
  match c with
  | .null e => return .null (← ExprRewriter.rewriteExprM f e)
  | .shift e => return .shift (← ExprRewriter.rewriteExprM f e)
  | .bounds s i =>
    return .bounds (← ExprRewriter.rewriteExprM f s) (← ExprRewriter.rewriteExprM f i)
  | .mod l r =>
    return .mod (← ExprRewriter.rewriteExprM f l) (← ExprRewriter.rewriteExprM f r)
instance : ExprRewriter Check where
  rewriteExpr := Check.rewriteExpr
  rewriteExprM := Check.rewriteExprM

def Stmt.rewriteExpr (f : Expr → Expr) (s : Stmt) : Stmt :=
  match s with
  | .move dest e => .move dest (ExprRewriter.rewriteExpr f e)
  | .effect dest op l r =>
    .effect dest op (ExprRewriter.rewriteExpr f l) (ExprRewriter.rewriteExpr f r)
  | .call dest name args =>
    .call dest name (ExprRewriter.rewriteExpr f args)
  | .alloc dest size => .alloc dest (ExprRewriter.rewriteExpr f size)
  | .load dest addr => .load dest (ExprRewriter.rewriteExpr f addr)
  | .store addr src =>
    .store (ExprRewriter.rewriteExpr f addr) (ExprRewriter.rewriteExpr f src)
  | .copy dest src len =>
    .copy (ExprRewriter.rewriteExpr f dest) (ExprRewriter.rewriteExpr f src) len
  | .check c => .check (ExprRewriter.rewriteExpr f c)
  | .phi dest args => .phi dest args

def Stmt.rewriteExprM [Monad m] (f : Expr → m Expr) (s : Stmt) : m Stmt :=
  match s with
  | .move dest e => return .move dest (← ExprRewriter.rewriteExprM f e)
  | .effect dest op l r =>
    return .effect dest op (← ExprRewriter.rewriteExprM f l) (← ExprRewriter.rewriteExprM f r)
  | .call dest name args =>
    return .call dest name (← ExprRewriter.rewriteExprM f args)
  | .alloc dest size => return .alloc dest (← ExprRewriter.rewriteExprM f size)
  | .load dest addr => return .load dest (← ExprRewriter.rewriteExprM f addr)
  | .store addr src =>
    return .store (← ExprRewriter.rewriteExprM f addr) (← ExprRewriter.rewriteExprM f src)
  | .copy dest src len =>
    return .copy (← ExprRewriter.rewriteExprM f dest) (← ExprRewriter.rewriteExprM f src) len
  | .check c => return .check (← ExprRewriter.rewriteExprM f c)
  | .phi dest args => return .phi dest args

instance : ExprRewriter Stmt where
  rewriteExpr := Stmt.rewriteExpr
  rewriteExprM := Stmt.rewriteExprM

def BlockExit.rewriteExpr (f : Expr → Expr) (exit : BlockExit) : BlockExit :=
  match exit with
  | .jump lbl => .jump lbl
  | .cjump t hotpath tt ff => .cjump t hotpath tt ff
  | .return e? => .return (ExprRewriter.rewriteExpr f e?)
  | .error e => .error (ExprRewriter.rewriteExpr f e)

def BlockExit.rewriteExprM [Monad m]
    (f : Expr → m Expr) (exit : BlockExit) : m BlockExit := do
  match exit with
  | .jump lbl => return .jump lbl
  | .cjump t hotpath tt ff => return .cjump t hotpath tt ff
  | .return e? => return .return (← ExprRewriter.rewriteExprM f e?)
  | .error e => return .error (← ExprRewriter.rewriteExprM f e)

instance : ExprRewriter BlockExit where
  rewriteExpr := BlockExit.rewriteExpr
  rewriteExprM := BlockExit.rewriteExprM

@[instance_reducible]
def Block.rewriteExpr (f : Expr → Expr) (b : Block) : Block :=
  { b with body := ExprRewriter.rewriteExpr f b.body,
           exit := ExprRewriter.rewriteExpr f b.exit }

def Block.rewriteExprM [Monad m]
    (f : Expr → m Expr) (b : Block) : m Block := do
  return { b with
    body := ← ExprRewriter.rewriteExprM f b.body,
    exit := ← ExprRewriter.rewriteExprM f b.exit
  }

@[instance_reducible]
def Block.rewriteStmt (f : Stmt → Option Stmt) (b : Block) : Block :=
  { b with body := b.body.filterMap f }

def Block.rewriteStmtM [Monad m]
    (f : Stmt → m (Option Stmt)) (b : Block) : m Block := do
  return { b with body := ← b.body.filterMapM f }

instance : ExprRewriter Block where
  rewriteExpr := Block.rewriteExpr
  rewriteExprM := Block.rewriteExprM

instance : StmtRewriter Block where
  rewriteStmt := Block.rewriteStmt
  rewriteStmtM := Block.rewriteStmtM

def Func.rewriteExpr (f : Expr → Expr) (func : Func) : Func :=
  { func with blocks := func.blocks.map (fun _ => ExprRewriter.rewriteExpr f) }

def Func.rewriteExprM [Monad m]
    (f : Expr → m Expr) (func : Func) : m Func := do
  let blocks ← func.blocks.toList.mapM (fun (l, b) => do
    return (l, ← ExprRewriter.rewriteExprM f b)
  )
  return { func with blocks := Std.HashMap.ofList blocks }

def Func.rewriteStmt (f : Stmt → Option Stmt) (func : Func) : Func :=
  { func with blocks := func.blocks.map (fun _ => StmtRewriter.rewriteStmt f) }

def Func.rewriteStmtM [Monad m]
    (f : Stmt → m (Option Stmt)) (func : Func) : m Func := do
  let blocks ← func.blocks.toList.mapM (fun (l, b) => do
    return (l, ← StmtRewriter.rewriteStmtM f b)
  )
  return { func with blocks := Std.HashMap.ofList blocks }

def Func.rewriteStmtAt
    (f : Stmt → Option Stmt) (func : Func) (l : Label) : Func :=
  match func.blocks.get? l with
  | .none => func
  | .some b => { func with
      blocks := func.blocks.insert l (StmtRewriter.rewriteStmt f b)
    }

def Func.rewriteStmtAtM [Monad m]
    (f : Stmt → m (Option Stmt)) (func : Func) (l : Label) : m Func := do
  match func.blocks.get? l with
  | .none => return func
  | .some b => return { func with
      blocks := func.blocks.insert l (← StmtRewriter.rewriteStmtM f b)
    }

instance : ExprRewriter Func where
  rewriteExpr := Func.rewriteExpr
  rewriteExprM := Func.rewriteExprM

instance : StmtRewriter Func where
  rewriteStmt := Func.rewriteStmt
  rewriteStmtM := Func.rewriteStmtM

def Prog.rewriteExpr (f : Expr → Expr) (p : Prog) : Prog :=
  { p with funcs := ExprRewriter.rewriteExpr f p.funcs }

def Prog.rewriteExprM [Monad m]
    (f : Expr → m Expr) (p : Prog) : m Prog := do
  return { p with funcs := ← ExprRewriter.rewriteExprM f p.funcs }

def Prog.rewriteStmt (f : Stmt → Option Stmt) (p : Prog) : Prog :=
  { p with funcs := StmtRewriter.rewriteStmt f p.funcs }

def Prog.rewriteStmtM[Monad m]
    (f : Stmt → m (Option Stmt)) (p : Prog) : m Prog := do
  return { p with funcs := ← StmtRewriter.rewriteStmtM f p.funcs }

instance : ExprRewriter Prog where
  rewriteExpr := Prog.rewriteExpr
  rewriteExprM := Prog.rewriteExprM

instance : StmtRewriter Prog where
  rewriteStmt := Prog.rewriteStmt
  rewriteStmtM := Prog.rewriteStmtM
