/- C0deine - Type.Checker.Anno
   Typechecking annotations
   - Thea Brick
 -/
module
public import C0deine.Type.Checker.Expr

namespace C0deine.Typechecker.Synth.Anno

public structure Result
    (Δ : Tst.GCtx) (Γ : Tst.FCtx)
    (P : Tst.Anno Δ Γ → Bool)
    (initialisedSet : Tst.Initialised.Acc)
where
  anno : {a : Tst.Anno Δ Γ // P a}
  init : Tst.Initialised.Anno anno.val initialisedSet

public structure Result.List
    (Δ : Tst.GCtx) (Γ : Tst.FCtx)
    (P : Tst.Anno Δ Γ → Bool)
    (initialisedSet : Tst.Initialised.Acc)
where
  ctx   : FuncCtx
  annos : _root_.List {a : Tst.Anno Δ Γ // P a}
  init  : Tst.Initialised.Anno.List (annos.map (·.val)) initialisedSet

public def func
    (ctx : FuncCtx)
    (as : List Ast.Anno)
    : Except Error (Result.List Δ Γ Tst.Anno.function initialisedSet) := do
  match as with
  | []                  => return ⟨ctx, [], .nil⟩
  | .requires e :: rest =>
    let anno_ctx := {ctx with calls := Symbol.Map.empty}
    let res ← Synth.Expr.smallNonvoid <|
      Synth.Expr.expr anno_ctx Tst.Expr.noResult Error.noResult e
    if tyeq : res.type = Typ.bool then
      let calls' := ctx.calls.merge (res.calls.map (fun _ _ => true))
      let ⟨ctx', rest', rest'_init⟩ ←
        func {ctx with calls := calls'} (initialisedSet := initialisedSet) rest
      let e' := ⟨res.texpr, res.valid⟩
      let anno' := ⟨.requires tyeq e', by simp⟩
      have anno'_init := .requires (by simp; exact res.init)
      return ⟨ctx', anno' :: rest', .cons anno'_init rest'_init⟩
    else
      throw <| Error.expr e <|
        s!"Requires must have type {Typ.bool} not type '{res.type}'"

  | .ensures  e :: rest =>
    let anno_ctx := {ctx with calls := Symbol.Map.empty}
    let res ← Synth.Expr.smallNonvoid <|
      Synth.Expr.expr anno_ctx (fun _ => true) (fun _ np => by simp at np) e
    if tyeq : res.type = Typ.bool then
      let calls' := ctx.calls.merge (res.calls.map (fun _ _ => true))
      let ⟨ctx', rest', rest'_init⟩ ← func {ctx with calls := calls'} rest
      let anno' := ⟨.ensures tyeq res.texpr, by simp⟩
      have anno'_init := .ensures res.init
      return ⟨ctx', anno' :: rest', .cons anno'_init rest'_init⟩
    else
      throw <| Error.expr e <|
        s!"Ensures must have type {Typ.bool} not type '{res.type}'"

  | .loopInvar _ :: _ =>
    throw <| Error.msg "Loop invariants can only precede loop bodies"
  | .assert _ :: _ =>
    throw <| Error.msg "Assert cannot annotate functions"

public def loop
    (ctx : FuncCtx)
    (as : List Ast.Anno)
    : Except Error (Result.List Δ Γ Tst.Anno.loop initialisedSet) := do
  match as with
  | []            => return ⟨ctx, [], .nil⟩
  | .requires _   :: _    => throw <| Error.msg "Requires can only annotate functions"
  | .ensures  _   :: _    => throw <| Error.msg "Ensures can only annotate functions"
  | .loopInvar e :: rest =>
    let anno_ctx := {ctx with calls := Symbol.Map.empty}
    let res ← Synth.Expr.smallNonvoid <|
      Synth.Expr.expr anno_ctx Tst.Expr.noResult Error.noResult e
    if tyeq : res.type = Typ.bool then
      let calls' := ctx.calls.merge (res.calls.map (fun _ _ => true))
      let ⟨ctx', rest', rest'_init⟩ ← loop {ctx with calls := calls'} rest
      let e' := ⟨res.texpr, res.valid⟩
      let anno' := ⟨.loopInvar tyeq e', by simp⟩
      have anno'_init := .loopInvar (by simp; exact res.init)
      return ⟨ctx', anno' :: rest', .cons anno'_init rest'_init⟩
    else
      throw <| Error.expr e <|
        s!"Loop invariants must have type {Typ.bool} not type '{res.type}'"

  | .assert _ :: _       => throw <| Error.msg "Assert cannot annotate loops"

public def free
    (ctx : FuncCtx)
    (a : Ast.Anno)
    : Except Error (FuncCtx × Result Δ Γ Tst.Anno.free initialisedSet) := do
  match a with
  | .requires _   => throw <| Error.msg "Requires can only annotate functions"
  | .ensures  _   => throw <| Error.msg "Ensures can only annotate functions"
  | .loopInvar _ =>
    throw <| Error.msg "Loop invariants can only precede loop bodies"
  | .assert e =>
    let anno_ctx := {ctx with calls := Symbol.Map.empty}
    let res ← Synth.Expr.smallNonvoid <|
      Synth.Expr.expr anno_ctx Tst.Expr.noResult Error.noResult e
    if tyeq : res.type = Typ.bool then
      let calls' := ctx.calls.merge (res.calls.map (fun _ _ => true))
      let ctx' := {ctx with calls := calls'}
      let anno' := ⟨.assert tyeq ⟨res.texpr, res.valid⟩, by simp⟩
      have anno'_init := .assert res.init
      return ⟨ctx', anno', anno'_init⟩
    else
      throw <| Error.expr e <|
        s!"Assert must have type {Typ.bool} not type '{res.type}'"

end Synth.Anno
