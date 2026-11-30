import Erdos64HighTriples
import Erdos64TriplePacking

/-! A disjoint path packing gives an augmented projection directly from the
high vertices, the two-high suppliers, and the singly attached cubic vertices. -/
namespace Erdos64HighTriples
open SimpleGraph Finset
open scoped Classical
universe u

private def combine {A B V : Type u} (f : A ↪ V) (g : B ↪ V) (apart : ∀ a b, f a ≠ g b) : A ⊕ B ↪ V :=
  ⟨Sum.elim f g, by
    rintro (a|b) (c|d) h
    · exact congrArg Sum.inl (f.injective h)
    · exact (apart a d h).elim
    · exact (apart c b h.symm).elim
    · exact congrArg Sum.inr (g.injective h)⟩

/-- H is the set of high vertices, E the original two-high suppliers, and X
is the set of cubic vertices attached to exactly one high vertex. F records
their low-low edges and C the vertices with both such neighbors still in F. -/
theorem packed_projection {V H E X : Type u} [Fintype V] [Fintype H] [Fintype E] [Fintype X]
    (G : SimpleGraph V) (high : H ↪ V) (mid : E ↪ V) (low : X ↪ V)
    (hm : ∀ h e, high h ≠ mid e) (hl : ∀ h x, high h ≠ low x) (ml : ∀ e x, mid e ≠ low x)
    (smallerHigh : Fintype.card H < Fintype.card V)
    (old : E → Finset H) (two : ∀ e, (old e).card = 2)
    (oldAdj : ∀ e h, h ∈ old e → G.Adj (high h) (mid e))
    (label : X → H) (attached : ∀ x, G.Adj (high (label x)) (low x))
    (F : SimpleGraph X) [DecidableRel F.Adj] (lowAdj : ∀ a b, F.Adj a b → G.Adj (low a) (low b))
    (upper : ∀ x, F.degree x ≤ 2) (C : Finset X) (full : ∀ x ∈ C, F.degree x = 2)
    (absent : ∀ k : ℕ, 2 ≤ k → ¬cycleGraph (2^k) ⊑ G)
    (smaller : ∀ (W : Type u) [Fintype W] (K : SimpleGraph W) [DecidableRel K.Adj],
      Fintype.card W < Fintype.card V → 3 ≤ K.minDegree →
      ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ K) :
    ∃ (p : ℕ) (W : Type u) (_ : Fintype W) (Q : SimpleGraph W) (_ : DecidableRel Q.Adj),
      C.card ≤ 5*p ∧ Fintype.card W = Fintype.card H + p ∧
      Q.edgeFinset.card = Fintype.card E + 2*p ∧
      (∀ k : ℕ, 2 ≤ k → ¬cycleGraph (2^k) ⊑ Q) ∧
      ∀ (Z : Type u) [Fintype Z] (K : SimpleGraph Z) [DecidableRel K.Adj], K ⊑ Q → K.minDegree ≤ 2 := by
  classical
  obtain ⟨P,inside,disjoint,cover⟩ := pack_windows F upper C
  have degree (p : P) : Fintype.card ↥(F.neighborFinset p.val) = Fintype.card Bool := by
    rw [Fintype.card_coe,card_neighborFinset_eq_degree,full _ (inside p.prop),Fintype.card_bool]
  let idx (p : P) := (Fintype.equivOfCardEq (degree p)).symm
  let endpt (p : P) (b : Bool) : X := (idx p b).val
  have near (p : P) (b : Bool) := (idx p b).prop
  have member (p : P) (b : Bool) : endpt p b ∈ insert p.val (F.neighborFinset p.val) :=
    mem_insert_of_mem (near p b)
  have separate (p q : P) (b : Bool) : p.val ≠ endpt q b := by
    intro e
    by_cases eq : p=q
    · subst q
      exact ((F.mem_neighborFinset ..).mp (near p b)).ne e
    · exact Finset.disjoint_left.mp (disjoint _ p.prop _ q.prop (fun h => eq (Subtype.ext h)))
        (mem_insert_self ..) (e ▸ member q b)
  let chosen : P ↪ V := (Function.Embedding.subtype _).trans low
  let ends : P × Bool ↪ V := ⟨fun t => low (endpt t.1 t.2), by
    rintro ⟨p,b⟩ ⟨q,c⟩ e
    have same := low.injective e
    by_cases eq : p=q
    · subst q; exact Prod.ext rfl ((idx p).injective (Subtype.ext same))
    · exact (Finset.disjoint_left.mp (disjoint _ p.prop _ q.prop (fun h => eq (Subtype.ext h)))
        (member p b) (same ▸ member q c)).elim⟩
  let front := combine high chosen (fun h p => hl h p.val)
  let back := combine mid ends (fun e t => ml e (endpt t.1 t.2))
  have apart (l : H ⊕ P) (r : E ⊕ (P × Bool)) : front l ≠ back r := by
    rcases l with h | p <;> rcases r with e | ⟨q,b⟩
    · exact hm h e
    · exact hl h (endpt q b)
    · exact (ml e p.val).symm
    · exact fun eq => separate p q b (low.injective eq)
  have less : Fintype.card H + Fintype.card P < Fintype.card V := by
    by_cases has : Nonempty P
    · obtain ⟨p⟩ := has
      let all := combine front back apart
      have cap := Fintype.card_le_of_injective _ all.injective
      have pos := Fintype.card_pos_iff.mpr (show Nonempty (E ⊕ (P × Bool)) from ⟨Sum.inr (p,false)⟩)
      rw [Fintype.card_sum,Fintype.card_sum] at cap
      omega
    · rw [Fintype.card_eq_zero_iff.mpr (not_nonempty_iff.mp has),Nat.add_zero]
      exact smallerHigh
  obtain ⟨W,fw,Q,dq,verts,edges,_,absence,degenerate⟩ := augment G front back apart old two
    (fun e h hh => oldAdj e h hh) (fun p b => label (endpt p b))
    (fun p b => ⟨lowAdj _ _ ((F.mem_neighborFinset ..).mp (near p b)), attached _⟩) less absent smaller
  exact ⟨Fintype.card P,W,fw,Q,dq,by simpa only [Fintype.card_coe] using cover,verts,edges,absence,degenerate⟩

end Erdos64HighTriples
