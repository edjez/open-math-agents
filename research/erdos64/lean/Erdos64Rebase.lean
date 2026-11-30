import Erdos64ProgramCuts

/-! Transport a checked longest-path refutation across a relabeling of its seed graph. -/

namespace Erdos64SmallEnumeration.ProgramCuts

open SimpleGraph

/-- A Hamiltonian path remains Hamiltonian under a graph isomorphism. -/
theorem endpoint_of_iso {n : ℕ} {A Q : SimpleGraph (Fin n)} (e : A ≃g Q)
    {v : Fin n} (h : HasEndpoint A v) : HasEndpoint Q (e v) := by
  obtain ⟨tail, distinct, len, chain⟩ := h
  refine ⟨tail.map e, distinct.map e.injective, by simpa using len, ?_⟩
  exact (List.isChain_cons_map e).2 (chain.imp (fun _ _ edge => e.map_rel_iff.mpr edge))

/-- All ambient completions of the new mask pull back to completions of the old mask.
Only preservation of the distinguished endpoint's degree target is required. -/
theorem rebase_of_target {n prior current : ℕ} (p : Fin n ≃ Fin n)
    (targets : ∀ v, target v ≤ target (p v))
    (edges : ∀ a b, (graph n prior).Adj a b → (graph n current).Adj (p a) (p b))
    (base : (List.finRange n).IsChain (graph n prior).Adj) (sym : SymmetricMask n prior)
    (checked : Block n prior) : Block n current := by
  classical
  intro Q _ _ _ sub degrees
  let e := SimpleGraph.Iso.comap p Q
  have contained : graph n prior ≤ Q.comap p := fun {a b} h => sub (edges a b h)
  have lower (v : Fin n) (h : HasEndpoint (Q.comap p) v) :
      target v ≤ (Q.comap p).degree v := by
    have d := (targets v).trans (degrees (p v) (endpoint_of_iso e h))
    exact d.trans_eq (e.degree_eq v)
  have bad := checked (Q.comap p) base sym contained lower
  have copy : Q.comap p ⊑ Q := e.toEmbedding.isContained
  rcases bad with h | h | h
  · exact Or.inl (h.trans copy)
  · exact Or.inr (Or.inl (h.trans copy))
  · exact Or.inr (Or.inr (h.trans copy))

/-- A permutation fixing vertex zero preserves the degree target at every label. -/
theorem rebase {n prior current : ℕ} [NeZero n] (p : Fin n ≃ Fin n) (fixes : p 0 = 0)
    (edges : ∀ a b, (graph n prior).Adj a b → (graph n current).Adj (p a) (p b))
    (base : (List.finRange n).IsChain (graph n prior).Adj) (sym : SymmetricMask n prior)
    (checked : Block n prior) : Block n current := by
  apply rebase_of_target p _ edges base sym checked
  intro v
  by_cases h : v = 0
  · simp [h, fixes]
  · have src : v.val ≠ 0 := fun h0 => h (Fin.ext h0)
    have dst : (p v).val ≠ 0 := by
      intro h0
      have eq : p v = 0 := Fin.ext h0
      exact h (p.injective (eq.trans fixes.symm))
    simp [target, src, dst]

end Erdos64SmallEnumeration.ProgramCuts
