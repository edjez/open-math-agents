import Erdos64MarkedEndpoints
import Erdos64SmallFiniteCertificate

/-! Concrete order-21 consequences of the kernel-checked one-defect certificate. -/
namespace Erdos64MarkedEndpoints21
open SimpleGraph Erdos64TerminalSpectrum Erdos64MarkedEndpoints
universe u
variable {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

theorem one_defect_21 : OneDefect.{u} 21 := by
  intro W _ J _ z size low usual
  rcases Erdos64SmallFiniteCertificate.markedDegree J z size low usual with c|c|c
  · exact ⟨4,by decide,.inl rfl,c⟩
  · exact ⟨8,by decide,.inr (.inl rfl),c⟩
  · exact ⟨16,by decide,.inr (.inr rfl),c⟩

omit [Fintype V] [DecidableRel G.Adj] in
private theorem no_short (absent : ¬(cycleGraph 4 ⊑ G ∨ cycleGraph 8 ⊑ G ∨ cycleGraph 16 ⊑ G)) :
    ∀ m, Short m → ¬cycleGraph m ⊑ G := by
  rintro m (rfl|rfl|rfl) h
  · exact absent (.inl h)
  · exact absent (.inr (.inl h))
  · exact absent (.inr (.inr h))

/-- The even path alone already follows through order 22 when there is no
common neighbor. The target x is allowed to be adjacent to s. -/
theorem even_endpoint_through_22 (s r x : V) (rs : r ≠ s) (xs : x ≠ s)
    (ds : G.degree s = 2) (dr : 2 ≤ G.degree r)
    (regular : ∀ y, y ≠ s → y ≠ r → 3 ≤ G.degree y)
    (absent : ¬(cycleGraph 4 ⊑ G ∨ cycleGraph 8 ⊑ G ∨ cycleGraph 16 ⊑ G))
    (size : Fintype.card V ≤ 22) (separate : ∀ z, G.Adj s z → ¬G.Adj x z) :
    ∃ p : G.Walk s x, p.IsPath ∧ p.length ∈ ([4,8,16] : List ℕ) := by
  obtain ⟨m,good,p,hp,lp⟩ := short_path_of_no_common G s r x rs xs ds dr regular
    (no_short G absent) one_defect_21 size separate
  exact ⟨p,hp,by simpa [Short,lp] using good⟩

/-- Every other vertex has both a short even path and a short odd path from s. -/
theorem every_endpoint (s r : V) (rs : r ≠ s) (ds : G.degree s = 2) (dr : 2 ≤ G.degree r)
    (regular : ∀ y, y ≠ s → y ≠ r → 3 ≤ G.degree y)
    (absent : ¬(cycleGraph 4 ⊑ G ∨ cycleGraph 8 ⊑ G ∨ cycleGraph 16 ⊑ G))
    (size : Fintype.card V ≤ 21) (x : V) (xs : x ≠ s) :
    (∃ p : G.Walk s x, p.IsPath ∧ p.length ∈ ([2,4,8,16] : List ℕ)) ∧
    ∃ q : G.Walk s x, q.IsPath ∧ q.length ∈ ([1,3,7,15] : List ℕ) := by
  obtain ⟨⟨m,em,p,hp,lp⟩,⟨n,on,q,hq,lq⟩⟩ :=
    all_endpoints G s r rs ds dr regular (no_short G absent) one_defect_21 size x xs
  refine ⟨⟨p,hp,?_⟩,⟨q,hq,?_⟩⟩
  · simpa [Short,lp] using em
  · simp only [Short] at on
    simp only [List.mem_cons,List.not_mem_nil,or_false,lq]
    omega

/-- Outside the closed distance-two neighborhood the even path has length
at least four and the odd path at least three. At most seven vertices are
excluded when the two neighbors of s are cubic. -/
theorem long_endpoints (s r : V) (rs : r ≠ s) (ds : G.degree s = 2) (dr : 2 ≤ G.degree r)
    (regular : ∀ y, y ≠ s → y ≠ r → 3 ≤ G.degree y)
    (cubic : ∀ y, G.Adj s y → G.degree y ≤ 3)
    (absent : ¬(cycleGraph 4 ⊑ G ∨ cycleGraph 8 ⊑ G ∨ cycleGraph 16 ⊑ G))
    (size : Fintype.card V ≤ 21) :
    ∃ F : Finset V, Fintype.card V - 7 ≤ F.card ∧ ∀ x ∈ F, x ≠ s ∧
      (∃ p : G.Walk s x, p.IsPath ∧ p.length ∈ ([4,8,16] : List ℕ)) ∧
      ∃ q : G.Walk s x, q.IsPath ∧ q.length ∈ ([3,7,15] : List ℕ) := by
  obtain ⟨F,card,good⟩ := many_long_endpoints G s r rs ds dr regular cubic (no_short G absent)
    one_defect_21 size
  refine ⟨F,card,?_⟩
  intro x hx
  obtain ⟨xs,⟨m,em,p,hp,lp⟩,⟨n,on,q,hq,lq⟩⟩ := good x hx
  refine ⟨xs,⟨p,hp,?_⟩,⟨q,hq,?_⟩⟩
  · simpa [Short,lp] using em
  · simp only [Short] at on
    simp only [List.mem_cons,List.not_mem_nil,or_false,lq]
    omega

end Erdos64MarkedEndpoints21
