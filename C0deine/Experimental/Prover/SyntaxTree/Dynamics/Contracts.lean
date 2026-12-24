/- C0deine - Prover.SyntaxTree.Dynamics.Contracts
    Proofs for reasoning about contracts. Intended to model the behavior of
    some of the utility tactics.
 -/
import C0deine.Experimental.Prover.SyntaxTree.Dynamics.Step
import C0deine.Experimental.Prover.SyntaxTree.Dynamics.Transitivity

namespace C0deine.Pst.Dynamics

local notation:50 H:51 " ; " S:51 " ; " η:51 " |= " r:51 => State.mk H S η r
local notation:50 s₀:49 " ==> " s₁:49 => Step s₀ s₁
local notation:50 s₀:49 " ==>* " s₁:49 => Steps s₀ s₁

theorem assert_annotation {k : Cont .val}
    : (assert : ∀ k' : Cont .val,
        H; S; η |= .eval e k' ==>* H; S; η |= .val .true k')
    → H; S; η |= .nop k ==>* H'; S'; η' |= r
    → H; S; η |= .exec (.anno (.assert ⟨τ, e⟩)) k ==>* H'; S'; η' |= r
    := by
  intro assert body
  calc
           H; S; η |= .exec (.anno (.assert ⟨τ, e⟩)) k
    _ ==>  H; S; η |= .eval e (.assert k)
        := by apply Step.stmt (by constructor)
    _ ==>* H; S; η |= .val .true (.assert k)
        := by apply assert _
    _ ==>  H; S; η |= .nop k
        := by apply Step.stmt (by constructor)
    _ ==>* H'; S'; η' |= r
        := body
