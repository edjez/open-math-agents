import Erdos64SmallEnumeration

/-! Independent kernel checks for subtrees of a longest-path refutation. -/

namespace Erdos64SmallEnumeration.ProgramCuts

open SimpleGraph

variable {n : ℕ} {α : Type}

structure Config (n : ℕ) (α : Type) where
  pruner : ProgramPruner n
  read : α → Option (ℕ × ℕ × α)
  endpoint : EndpointOracle n
  empty : α → Bool

/-- A seed mask cannot occur in a graph with the required endpoint degrees
and none of the three forbidden cycles. -/
def Block (n seed : ℕ) : Prop :=
  ∀ (Q : SimpleGraph (Fin n)) [DecidableRel Q.Adj],
    (List.finRange n).IsChain (graph n seed).Adj →
    SymmetricMask n seed →
    graph n seed ≤ Q →
    (∀ u, HasEndpoint Q u → target u ≤ Q.degree u) → HasForbidden Q

/-- Certified cut masks consume no tokens. Their proofs can be checked in
separate declarations, outside the reduction of the surrounding stream. -/
def replay (config : Config n α) (cut : ℕ → Bool) :
    ℕ → ℕ → ProgramTrace α → Option (ProgramTrace α)
  | 0, mask, trace => if cut mask then some trace else none
  | fuel + 1, mask, trace =>
    if cut mask then some trace else
      runCertifiedProgramStep n config.pruner config.read config.endpoint
        (replay config cut fuel) mask trace

theorem replay_sound (config : Config n α) (cut : ℕ → Bool)
    (cutSound : ∀ mask, cut mask = true → Block n mask)
    (fuel : ℕ) {seed : ℕ} {trace rest : ProgramTrace α}
    (yes : replay config cut fuel seed trace = some rest) : Block n seed := by
  intro Q _ base sym sub degrees
  induction fuel generalizing seed trace rest with
  | zero =>
    cases h : cut seed with
    | false => simp [replay, h] at yes
    | true => exact cutSound seed h Q base sym sub degrees
  | succ fuel ih =>
    cases h : cut seed with
    | true => exact cutSound seed h Q base sym sub degrees
    | false =>
      simp only [replay, h, Bool.false_eq_true, if_false] at yes
      exact runCertifiedProgramStep_sound config.pruner config.read config.endpoint _ yes
        Q base sym sub degrees (fun checked b s g => ih checked b s g)

def checkMasked (config : Config n α) (fuel seed : ℕ) (cut : ℕ → Bool)
    (trace : ProgramTrace α) : Bool :=
  match replay config cut fuel seed trace with
  | some ⟨nodes, []⟩ => config.empty nodes
  | _ => false

theorem checkedBlock (config : Config n α) (fuel seed : ℕ) (cut : ℕ → Bool)
    (trace : ProgramTrace α) (cuts : ∀ mask, cut mask = true → Block n mask)
    (yes : checkMasked config fuel seed cut trace = true) : Block n seed := by
  unfold checkMasked at yes
  split at yes
  next eq => exact replay_sound config cut cuts fuel eq
  next => cases yes

theorem checkedLeaf (config : Config n α) (fuel seed : ℕ) (trace : ProgramTrace α)
    (yes : checkMasked config fuel seed (fun _ => false) trace = true) : Block n seed :=
  checkedBlock config fuel seed (fun _ => false) trace (fun _ h => by cases h) yes

theorem checkedBlock_of_list (config : Config n α) (fuel seed : ℕ) (cuts : List ℕ)
    (trace : ProgramTrace α) (blocks : ∀ mask ∈ cuts, Block n mask)
    (yes : checkMasked config fuel seed cuts.contains trace = true) : Block n seed :=
  checkedBlock config fuel seed cuts.contains trace
    (fun mask h => blocks mask (by simpa using h)) yes

theorem finiteClaim_of_blocks (cap : ℕ)
    (base : ∀ n, (List.finRange n).IsChain (graph n (initialMask n)).Adj)
    (blocks : ∀ n, 0 < n → n ≤ cap → Block n (initialMask n)) : FiniteClaim cap := by
  intro n pos bound Q _ chain degrees
  exact blocks n pos bound Q (base n) (initialMask_symmetric n)
    (initialMask_le chain) degrees

end Erdos64SmallEnumeration.ProgramCuts
