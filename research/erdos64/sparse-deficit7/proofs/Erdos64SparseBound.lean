import Erdos64SparseCertificate

/-! The order-nine certificate gives the deficit-six bound in every larger order. -/

namespace Erdos64Sparse
open Finset SimpleGraph
open scoped Classical

def Low {V : Type} (G : SimpleGraph V) : Prop :=
  ∀ (W : Type) [Fintype W] (K : SimpleGraph W) [DecidableRel K.Adj], K ⊑ G → K.minDegree ≤ 2

private theorem checked_level (n : ℕ) (pos : 1 ≤ n) (small : n ≤ 8) :
    checkLevel n (Certificate.levels n) (Certificate.levels (n+1)) = true := by
  interval_cases n
  · exact Certificate.checked1
  · exact Certificate.checked2
  · exact Certificate.checked3
  · exact Certificate.checked4
  · exact Certificate.checked5
  · exact Certificate.checked6
  · exact Certificate.checked7
  · exact Certificate.checked8

/-- A checked transition system with no possible pattern at its final order. -/
structure GrowthCertificate (deficit stop : ℕ) where
  levels : ℕ → List Pattern
  first : ∃ p ∈ levels 1, p.edges = []
  next : ∀ n, 0 < n → n < stop → checkLevelAt deficit n (levels n) (levels (n+1)) = true
  empty : levels stop = []

def deficitFive : GrowthCertificate 5 9 where
  levels := Certificate.levels
  first := ⟨Certificate.level1[0],List.Mem.head _,rfl⟩
  next n pos small := checked_level n pos (by omega)
  empty := rfl

private theorem peel {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (n : ℕ) (card : Fintype.card V = n+1) (low : Low G) (safe : ¬Ring G) :
    ∃ v : V, let S : Set V := {v}ᶜ
      let R := G.induce S
      G.degree v ≤ 2 ∧ Fintype.card S = n ∧ R.edgeFinset.card + G.degree v = G.edgeFinset.card ∧
      Low R ∧ ¬Ring R := by
  classical
  let : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨v,hv⟩ := G.exists_minimal_degree_vertex
  let S : Set V := {v}ᶜ
  let R := G.induce S
  have emb : R ⊑ G := ⟨(SimpleGraph.Embedding.induce S).toCopy⟩
  refine ⟨v,hv.ge.trans (low V G IsContained.rfl),?_,?_,(fun W _ K _ h => low W K (h.trans emb)),?_⟩
  · rw [Fintype.card_of_finset' (p := S) (univ.erase v) (by simp [S]),
      card_erase_of_mem (mem_univ v), card_univ, card]
    omega
  · rw [G.card_edgeFinset_induce_compl_singleton, G.card_edgeFinset_deleteIncidenceSet]
    exact Nat.sub_add_cancel (G.degree_le_card_edgeFinset v)
  · rintro (c | c)
    · exact safe (Or.inl (c.trans emb))
    · exact safe (Or.inr (c.trans emb))

private theorem classified_dense {deficit stop : ℕ} (cert : GrowthCertificate deficit stop) :
    ∀ n, 0 < n → n ≤ stop →
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    Fintype.card V = n → Low G → ¬Ring G → 2*n ≤ G.edgeFinset.card + deficit →
    Classified G n G.edgeFinset.card (cert.levels n) := by
  intro n
  induction n with
  | zero => omega
  | succ n ih =>
    intro _ small V fin G dec card low safe dense
    classical
    by_cases first : n = 0
    · subst n
      obtain ⟨p,first,zero⟩ := cert.first
      have e := G.card_edgeFinset_le_card_choose_two
      rw [card] at e
      have value : Nat.choose (0+1) 2 = 0 := by decide
      obtain ⟨v⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card V by omega)
      refine ⟨p, first, by simp only [zero,List.length_nil]; omega, fun _ => v,?_,?_⟩
      · intro i hi j hj _; omega
      · simp [zero]
    · obtain ⟨v, hd, num, total, low', safe'⟩ := peel G n card low safe
      let S : Set V := {v}ᶜ
      let R := G.induce S
      have small' : 2*n ≤ R.edgeFinset.card + deficit := by
        change R.edgeFinset.card + G.degree v = G.edgeFinset.card at total
        omega
      obtain ⟨p, mem, sz, f, valid⟩ :=
        ih (by omega) (by omega) S R num low' safe' small'
      obtain ⟨row,selected,rowSize,g,hg⟩ := restore_vertex G v n num hd p.edges valid
      have sum : p.edges.length + row.length = G.edgeFinset.card := by
        rw [sz,rowSize]
        exact total
      obtain ring | classified := level_sound (cert.next n (by omega) (by omega)) mem row selected
        (by omega) hg
      · exact (safe ring).elim
      · exact sum ▸ classified

/-- Extend a checked deficit obstruction to every larger order by deleting a low-degree vertex. -/
theorem edge_bound_of_certificate {deficit stop : ℕ} (cert : GrowthCertificate deficit stop) (positive : 0 < stop) :
    ∀ (n : ℕ) (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    Fintype.card V = n → stop ≤ n →
    (∀ (W : Type) [Fintype W] (K : SimpleGraph W) [DecidableRel K.Adj], K ⊑ G → K.minDegree ≤ 2) →
    ¬cycleGraph 4 ⊑ G → ¬cycleGraph 8 ⊑ G → G.edgeFinset.card + (deficit+1) ≤ 2*n := by
  intro n
  induction n with
  | zero => intros; omega
  | succ n ih =>
    intro V fin G dec card large low no4 no8
    have safe : ¬ Ring G := fun h => h.elim no4 no8
    by_cases base : n+1 = stop
    · by_contra! tooMany
      obtain ⟨p, mem, _⟩ := classified_dense cert (n+1) (by omega) (by omega) V G card low safe (by omega)
      rw [base, cert.empty] at mem
      exact List.not_mem_nil mem
    · obtain ⟨v, hd, num, total, low', safe'⟩ := peel G n card low safe
      let S : Set V := {v}ᶜ
      let R := G.induce S
      have bound := ih S R num (by omega) low' (fun c => safe' (Or.inl c)) (fun c => safe' (Or.inr c))
      change R.edgeFinset.card + G.degree v = G.edgeFinset.card at total
      omega

/-- Every C4/C8-free two-degenerate graph on at least nine vertices has at most 2n−6 edges. -/
theorem edge_bound_of_low_degree :
    ∀ (n : ℕ) (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    Fintype.card V = n → 9 ≤ n →
    (∀ (W : Type) [Fintype W] (K : SimpleGraph W) [DecidableRel K.Adj], K ⊑ G → K.minDegree ≤ 2) →
    ¬cycleGraph 4 ⊑ G → ¬cycleGraph 8 ⊑ G → G.edgeFinset.card ≤ 2*n-6 := by
  intro n V fin G dec card large low no4 no8
  have h := edge_bound_of_certificate deficitFive (by decide) n V G card large low no4 no8
  omega

end Erdos64Sparse
