import Erdos64TerminalIdentification
import Erdos64MarkedSaturation
import Erdos64SmallFiniteCertificate

/-! Specializations of both one-copy terminal tests to the checked order-21 one-defect theorem. -/
namespace Erdos64FiniteTerminalPaths

open SimpleGraph Erdos64TerminalSpectrum
universe u
variable {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Through order 22, identifying the marks gives an even simple path between them. -/
theorem even_terminal_path (r s : V) (different : r ≠ s) (apart : ¬G.Adj r s)
    (dr : 2 ≤ G.degree r) (ds : G.degree s = 2)
    (ordinary : ∀ x, x ≠ r → x ≠ s → 3 ≤ G.degree x)
    (absent : ¬(cycleGraph 4 ⊑ G ∨ cycleGraph 8 ⊑ G ∨ cycleGraph 16 ⊑ G))
    (size : Fintype.card V ≤ 22) :
    PathLength G r s 4 ∨ PathLength G r s 8 ∨ PathLength G r s 16 := by
  apply Erdos64TerminalIdentification.short_terminal_path G r s different apart dr ds ordinary absent 21 size
  intro W _ J _ w bound low reg
  exact Erdos64SmallFiniteCertificate.markedDegree J w bound low reg

/-- Through order 21, a nonneighbor of a mark is precisely a vertex joined
to that mark by a path of length 3, 7 or 15. -/
theorem nonedges_at_mark (r s : V) (dr : 2 ≤ G.degree r) (ds : 2 ≤ G.degree s)
    (ordinary : ∀ x, x ≠ r → x ≠ s → 3 ≤ G.degree x)
    (absent : ¬(cycleGraph 4 ⊑ G ∨ cycleGraph 8 ⊑ G ∨ cycleGraph 16 ⊑ G))
    (size : Fintype.card V ≤ 21) (x : V) (different : r ≠ x) :
    ¬G.Adj r x ↔ PathLength G r x 3 ∨ PathLength G r x 7 ∨ PathLength G r x 15 := by
  let P (m : ℕ) := m = 4 ∨ m = 8 ∨ m = 16
  have h := Erdos64MarkedSaturation.marked_neighborhood G P (by
    intro J _ w low reg
    rcases Erdos64SmallFiniteCertificate.markedDegree J w size low reg with c|c|c
    · exact ⟨4,by decide,Or.inl rfl,c⟩
    · exact ⟨8,by decide,Or.inr (Or.inl rfl),c⟩
    · exact ⟨16,by decide,Or.inr (Or.inr rfl),c⟩) (by
    intro m allowed c
    rcases allowed with rfl|rfl|rfl
    · exact absent (Or.inl c)
    · exact absent (Or.inr (Or.inl c))
    · exact absent (Or.inr (Or.inr c))) r s dr ds ordinary x different
  constructor
  · intro missing
    obtain ⟨p,hp,_,len⟩ := h.mp missing
    rcases len with four|eight|sixteen
    · exact Or.inl ⟨p,hp,by omega⟩
    · exact Or.inr (Or.inl ⟨p,hp,by omega⟩)
    · exact Or.inr (Or.inr ⟨p,hp,by omega⟩)
  · intro path
    apply h.mpr
    rcases path with ⟨p,hp,len⟩|⟨p,hp,len⟩|⟨p,hp,len⟩
    · exact ⟨p,hp,by omega,Or.inl (by omega)⟩
    · exact ⟨p,hp,by omega,Or.inr (Or.inl (by omega))⟩
    · exact ⟨p,hp,by omega,Or.inr (Or.inr (by omega))⟩

end Erdos64FiniteTerminalPaths
