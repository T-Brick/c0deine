# Proofs about C0 Code

[Pauline](https://github.com/T-Brick/pauline) provided a nice proof-of-concept
for reasoning about programs in other languages within Lean. The goal is to
scale up these efforts so that proofs can be written about C0. There are various
challenges to this, chief among them being: C0 is an imperative language as
opposed to the strictly functional nature of SML.

An experimental implementation can currently be found
[here](C0deine/Experimental/Prover/Interface.lean).

## Interface

Currently there are many gaps in what can be (reasonably) proven. Despite this,
some simple C0 code can still be proven. Here is an example of how one might
do that:

```lean
def prog₁ := "
int main() {
  int x;
  int y = 5;
  int z = 10;
  x = 100 + y * z;
  //@assert x == 150;
  return x;
}"

c0_theorem test : prove "main" in prog₁ := by
  c0_exec_stmt
  c0_eval_expr
  c0_exec_stmt
  c0_eval_expr
  c0_exec_stmt
  c0_eval_expr
  c0_exec_stmt
  c0_assert h
  case assert => c0_eval_expr
  c0_exec_stmt
  c0_eval_expr
  c0_exec_stmt
  -- All goals are cleared : )
```

Again, this is experimental and will change (having to exec/eval each
expression and statement is annoying) but hopefully this gives a rough idea of
how it could be used.

## Architecture

The current compiler pipeline is as follows:

```
    Source Code
--> Abstract Syntax Tree
--> Typed Syntax Tree
    - Purity Check
--> IR Tree
    - SSA transformation
    - Scalar Optimizations
    - ...
--> Web Assembly
```

In the Typed Syntax Tree (TST) -- after purity checking -- we know that the
code is well-typed/valid and it is fairly close to the original source code.
So naturally, this is where we'd like to write proofs about our code. In
attempting this, we encounter a few issues. Transforming our code from source
to a TST (plus purity checks) is not feasible to use reduction so we're forced
to actually run the various passes in the Lean runtime. Yet, to write proofs
with our TST we must lift back into `Lean.Expr`'s (and then delab from there to
syntax). This might be possible but there are issues with reconstructing
context information.

To get around this, a "Proof Syntax Tree" is introduced that restructures (or
drops) the offending parts of the TST but is otherwise a (fairly obvious)
one-to-one mapping. This yields the following compiler pipeline:

```
    Source code (as a `String` in Lean code)
--> Abstract Syntax Tree (in runtime)
--> Typed Syntax Tree (in runtime)
    - Purity Check
--> Proof Syntax Tree (in runtime)
--> Proof Syntax Tree (as a Lean.Expr)
```

## What is to Be Done?™

A (non-exhaustive) list of things that are needed for this to be promoted
from experimental (i.e. it is somewhat usable).

### Dynamic Semantics
- [ ] Re-add function application stepping to PST
- [ ] Add purity mode to expr
- [ ] Require proof of using the correct binop step

### Theorems, Lemmas, and Assumptions
- [ ] Canonical Forms Lemmas
- [ ] Purity
	- [ ] Functions in annotations terminate and are pure
		- `∀ H, S, η, k.(∃ v.(H; S; η ⊨ᵖ f(args) ▷ k ==>* H; S; η ⊨ᵖ v ◁ k))`
	- [ ] Weakening: `⊨ᵖ → ⊨`
- [ ] General theorems for reasoning about variables (is this needed?)
  - e.g. `η ⊨ x == v ==>* η ⊨ true` → `η(x) = v`

### Interface
- [ ] Split the `c0_theorem` and `prove x in y` syntax
- [ ] Add the function arguments to the theorem
- [ ] Add function requires to theorem
- [ ] Add function ensures to theorem

### Tactics
- [ ] Handle exceptions
- [ ] Handle all special stepping
	- [ ] rest of binops
	- [ ] unops
	- [ ] alloc
	- [ ] alloc_array
	- [ ] indexing
	- [ ] deref
	- [ ] assn_addr
- [ ] Handle while loops
	- [ ] Loop Invariant initially holds
	- [ ] Loop Invariant preserved
	- [ ] Termination (?)
- [ ] Handle if-else statements
- [ ] Unified c0_eval + c0_exec tactic
- [ ] Should `c0_eval_expr` stop at statement boundaries? probably? is that feasible to define
- [ ] Should `c0_assert h` be like `have` (`c0_assert h := proof of h`)?
- [ ] Annotations should be pure stepping
- [ ] bug: `c0_eval_expr` + `c0_exec_expr` should stop when clearing goal

### Notation
- [ ] Finish Value
	- [ ] addresses
	- [ ] structs
	- [ ] arrays
- [ ] Finish continuations
- [x] Environment
- [ ] Heap
- [ ] StackFrame
- [ ] Add purity
- [ ] People's protracted war on the pretty printer (make things look better)

## Future Work

Once this project is complete and assuming it works well enough there are
serval avenues that could be explored:
- Developing something similar to the Natural Numbers Game but for C0
- Adding and supporting language extensions (e.g. C1, new contracts, etc.)
- Explore requiring/having proofs of termination (rather than just assuming it)
- Verifying correctness of more complex C0 programs
