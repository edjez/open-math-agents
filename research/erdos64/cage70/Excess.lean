import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
import Mathlib.LinearAlgebra.Matrix.Charpoly.FiniteField
import Mathlib.Tactic

/-!
For the point graph of a cubic incidence geometry of girth at least ten,
two distinct points have at most one common neighbor. Its excess graph
joins distinct points that have no common neighbor. The identities below
apply to any six-regular graph with this common-neighbor restriction.
-/
namespace Cage70
open Finset SimpleGraph Matrix
variable {V : Type*} [Fintype V] [DecidableEq V]

def excess (G : SimpleGraph V) : SimpleGraph V where
  Adj x y := x ≠ y ∧ ¬ ∃ a, G.Adj x a ∧ G.Adj y a
  symm := ⟨fun _ _ h => ⟨h.1.symm, fun ⟨a,ha,hb⟩ => h.2 ⟨a,hb,ha⟩⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def UniqueCommon (G : SimpleGraph V) :=
  ∀ ⦃x y a b⦄, x ≠ y → G.Adj x a → G.Adj y a → G.Adj x b → G.Adj y b → a = b

theorem degree_excess (G : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableRel (excess G).Adj] (deg : ∀ x, G.degree x = 6)
    (uniq : UniqueCommon G) (x : V) :
    (excess G).degree x + 31 = Fintype.card V := by
  classical
  let U := (G.neighborFinset x).biUnion (fun a => (G.neighborFinset a).erase x)
  have memU (y : V) : y ∈ U ↔ y ≠ x ∧ ∃ a, G.Adj x a ∧ G.Adj y a := by
    simp only [U, mem_biUnion, mem_erase, mem_neighborFinset]
    constructor
    · rintro ⟨a, hx, hy, ha⟩
      exact ⟨hy, a, hx, ha.symm⟩
    · rintro ⟨hy, a, hx, ha⟩
      exact ⟨a, hx, hy, ha.symm⟩
  have disj : (↑(G.neighborFinset x) : Set V).PairwiseDisjoint
      (fun a => (G.neighborFinset a).erase x) := by
    intro a ha b hb ne
    apply Finset.disjoint_left.mpr
    intro y hy hz
    simp only [mem_erase, mem_neighborFinset] at hy hz
    exact ne (uniq hy.1.symm ((G.mem_neighborFinset _ _).mp ha) hy.2.symm
      ((G.mem_neighborFinset _ _).mp hb) hz.2.symm)
  have size : U.card = 30 := by
    dsimp [U]
    rw [card_biUnion disj]
    calc
      _ = ∑ _a ∈ G.neighborFinset x, 5 := by
        apply sum_congr rfl
        intro a ha
        rw [card_erase_of_mem ((G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp ha).symm),
          card_neighborFinset_eq_degree, deg]
      _ = _ := by simp [deg]
  have apart : Disjoint U ((excess G).neighborFinset x) := by
    apply Finset.disjoint_left.mpr
    intro y hy h
    exact (((excess G).mem_neighborFinset _ _).mp h).2 ((memU y).mp hy).2
  have cover : U ∪ (excess G).neighborFinset x = univ.erase x := by
    ext y
    rw [mem_union, memU, (excess G).mem_neighborFinset]
    change (_ ∧ _) ∨ (x ≠ y ∧ _) ↔ _
    simp only [mem_erase, mem_univ, and_true, ne_comm (a := x)]
    by_cases h : ∃ a, G.Adj x a ∧ G.Adj y a <;> simp [h]
  have cnt := congrArg Finset.card cover
  rw [card_union_of_disjoint apart, size, card_neighborFinset_eq_degree] at cnt
  have : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨x⟩
  simp at cnt
  omega

theorem square_excess (G : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableRel (excess G).Adj] (deg : ∀ x, G.degree x = 6) (uniq : UniqueCommon G) :
    (G.adjMatrix ℤ)^2 + (excess G).adjMatrix ℤ =
      5 • (1 : Matrix V V ℤ) + Matrix.of (fun _ _ => 1) := by
  ext x y
  by_cases eq : x = y
  · subst y
    simp only [Matrix.add_apply, pow_two, G.adjMatrix_mul_self_apply_self, deg, adjMatrix_apply,
      SimpleGraph.irrefl, if_false, Matrix.smul_apply, Matrix.one_apply_eq, Matrix.of_apply]
    decide
  · have c : ((G.neighborFinset x).filter (fun a => G.Adj a y)).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro a ha b hb
      simp only [mem_filter, mem_neighborFinset] at ha hb
      exact uniq eq ha.1 ha.2.symm hb.1 hb.2.symm
    have emp : (G.neighborFinset x).filter (fun a => G.Adj a y) = ∅ ↔ (excess G).Adj x y := by
      simp only [Finset.filter_eq_empty_iff, mem_neighborFinset, excess]
      constructor
      · intro h
        exact ⟨eq, fun ⟨a,ha,hb⟩ => h ha hb.symm⟩
      · intro h a ha hb
        exact h.2 ⟨a, ha, hb.symm⟩
    simp only [pow_two, Matrix.add_apply, adjMatrix_mul_apply, adjMatrix_apply,
      Matrix.smul_apply, Matrix.one_apply_ne eq, smul_zero, Matrix.of_apply, zero_add]
    rw [← Finset.sum_filter]
    by_cases h : (excess G).Adj x y
    · simp [(emp.mpr h), h]
    · have pos := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr (fun z => h (emp.mp z)))
      have one : ((G.neighborFinset x).filter (fun a => G.Adj a y)).card = 1 := by omega
      simp [h, one]

theorem commute_excess (G : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableRel (excess G).Adj] (deg : ∀ x, G.degree x = 6) (uniq : UniqueCommon G) :
    Commute (G.adjMatrix ℤ) ((excess G).adjMatrix ℤ) := by
  let A := G.adjMatrix ℤ
  let J : Matrix V V ℤ := Matrix.of (fun _ _ => 1)
  have commJ : Commute A J := by
    ext x y
    simp [A,J,adjMatrix_mul_apply,mul_adjMatrix_apply,deg]
  have e : (excess G).adjMatrix ℤ = (5 : ℕ) • 1 + J - A^2 := by
    have sq := square_excess G deg uniq
    change A^2 + _ = _ + J at sq
    rw [← sq]
    abel
  rw [e]
  exact (((Commute.one_right A).smul_right (5 : ℕ)).add_right commJ).sub_right (Commute.self_pow A 2)

/-- At 32 points the excess graph determines a fixed-point-free involutory
automorphism. Its partner is exactly the unique point without a common neighbor. -/
theorem antipode (G : SimpleGraph V) [DecidableRel G.Adj]
    (deg : ∀ x, G.degree x = 6) (uniq : UniqueCommon G) (size : Fintype.card V = 32) :
    ∃ p : G ≃g G, (∀ x, p (p x) = x) ∧ (∀ x, p x ≠ x) ∧
      ∀ x y, (excess G).Adj x y ↔ y = p x := by
  classical
  let D := excess G
  have single (x : V) : ∃ y, D.neighborFinset x = {y} := by
    apply Finset.card_eq_one.mp
    have h := degree_excess G deg uniq x
    change D.degree x + 31 = _ at h
    rw [card_neighborFinset_eq_degree]
    omega
  choose p hp using single
  have iffP (x y : V) : D.Adj x y ↔ y = p x := by
    rw [← D.mem_neighborFinset, hp, mem_singleton]
  have inv (x : V) : p (p x) = x := ((iffP _ _).mp ((iffP _ _).mpr rfl).symm).symm
  have fixed (x : V) : p x ≠ x := by
    intro eq
    exact D.irrefl ((iffP x x).2 eq.symm)
  have same (x y : V) : G.Adj (p x) (p y) ↔ G.Adj x y := by
    have comm := congrArg (fun M : Matrix V V ℤ => M x (p y)) (commute_excess G deg uniq).eq
    change ((G.adjMatrix ℤ) * D.adjMatrix ℤ) x (p y) =
      (D.adjMatrix ℤ * G.adjMatrix ℤ) x (p y) at comm
    rw [mul_adjMatrix_apply, adjMatrix_mul_apply, hp, hp, inv] at comm
    simp only [sum_singleton, adjMatrix_apply] at comm
    by_cases h : G.Adj x y <;> by_cases k : G.Adj (p x) (p y) <;> simp_all
  exact ⟨{ toEquiv := ⟨p, p, inv, inv⟩, map_rel_iff' := same _ _ }, inv, fixed, iffP⟩

omit [DecidableEq V] in
/-- Number the pairs of a fixed-point-free involution. -/
theorem number_pairs (p : V → V) (inv : ∀ x, p (p x) = x) (fixed : ∀ x, p x ≠ x)
    (size : Fintype.card V = 32) :
    ∃ e : Fin 16 × Bool ≃ V, ∀ i b, p (e (i,b)) = e (i,!b) := by
  classical
  let := LinearOrder.lift' (Fintype.equivFin V) (Fintype.equivFin V).injective
  let R := {x : V // x < p x}
  let : Fintype R := Fintype.ofFinite R
  let e : R × Bool ≃ V :=
    { toFun := fun (i,b) => if b then p i else i
      invFun := fun x => if h : x < p x then (⟨x,h⟩,false) else
        (⟨p x, by rw [inv]; exact lt_of_le_of_ne (le_of_not_gt h) (fixed x)⟩,true)
      left_inv := by
        rintro ⟨⟨i,hi⟩,b⟩
        cases b <;> simp [hi,inv,not_lt_of_gt hi]
      right_inv := by
        intro x
        by_cases h : x < p x <;> simp [h,inv] }
  have card := Fintype.card_congr e
  rw [Fintype.card_prod, Fintype.card_bool, size] at card
  let f := Fintype.equivFinOfCardEq (show Fintype.card R = 16 by omega)
  refine ⟨(f.symm.prodCongr (Equiv.refl Bool)).trans e, ?_⟩
  intro i b
  cases b <;> simp [e,inv]

/-- A 32-point configuration descends to a signed graph on 16 points.
The unsigned and signed adjacency matrices obey different quadratic identities. -/
theorem signed_quotient (G : SimpleGraph V) [DecidableRel G.Adj]
    (deg : ∀ x, G.degree x = 6) (uniq : UniqueCommon G) (size : Fintype.card V = 32)
    (tri : ∀ ⦃x y⦄, G.Adj x y → ∃ a, G.Adj x a ∧ G.Adj y a) :
    ∃ Q S : Matrix (Fin 16) (Fin 16) ℤ,
      Q.IsSymm ∧ S.IsSymm ∧ (∀ i, Q i i = 0) ∧
      (∀ i j, (Q i j = 0 ∧ S i j = 0) ∨ (Q i j = 1 ∧ (S i j = 1 ∨ S i j = -1))) ∧
      Q^2 = 4 • (1 : Matrix (Fin 16) (Fin 16) ℤ) + 2 • Matrix.of (fun _ _ => 1) ∧
      S^2 = 6 • (1 : Matrix (Fin 16) (Fin 16) ℤ) := by
  classical
  obtain ⟨p,inv,fixed,hp⟩ := antipode G deg uniq size
  obtain ⟨e,he⟩ := number_pairs p inv fixed size
  let u (i : Fin 16) := e (i,false)
  let v (i : Fin 16) := e (i,true)
  have pu (i : Fin 16) : p (u i) = v i := he i false
  have pv (i : Fin 16) : p (v i) = u i := he i true
  have flip (i j : Fin 16) : G.Adj (v i) (v j) ↔ G.Adj (u i) (u j) := by
    rw [← pu, ← pu, p.map_adj_iff]
  have cross (i j : Fin 16) : G.Adj (v i) (u j) ↔ G.Adj (u i) (v j) := by
    rw [← pu, ← pv j, p.map_adj_iff]
  have apart (i j : Fin 16) : u i ≠ v j := fun h => by
    have eq := congrArg Prod.snd (e.injective h)
    contradiction
  have exc (i : Fin 16) : (excess G).Adj (u i) (v i) := (hp _ _).2 (pu i).symm
  have noCross (i j : Fin 16) : G.Adj (u i) (u j) → ¬ G.Adj (u i) (v j) :=
    fun a b => (exc j).2 ⟨u i,a.symm,b.symm⟩
  have noDiag (i : Fin 16) : ¬ G.Adj (u i) (v i) := fun h => (exc i).2 (tri h)
  let A := G.adjMatrix ℤ
  let P : Matrix (Fin 16) (Fin 16) ℤ := Matrix.of fun i j => A (u i) (u j)
  let N : Matrix (Fin 16) (Fin 16) ℤ := Matrix.of fun i j => A (u i) (v j)
  have ps : P.IsSymm := by
    ext i j
    exact (G.isSymm_adjMatrix (α := ℤ)).apply _ _
  have ns : N.IsSymm := by
    ext i j
    change (if G.Adj (u j) (v i) then (1 : ℤ) else 0) = _
    change _ = (if G.Adj (u i) (v j) then (1 : ℤ) else 0)
    simp only [(G.adj_comm (u j) (v i)).trans (cross i j)]
  have normRows (x y : V) :
      (A^2) x y = ∑ j, (A x (u j) * A (u j) y + A x (v j) * A (v j) y) := by
    rw [sq,Matrix.mul_apply,← Equiv.sum_comp e,Fintype.sum_prod_type]
    simp [u,v,add_comm]
  have same (i j : Fin 16) : A (v i) (v j) = P i j := by simp [A,P,adjMatrix_apply,flip]
  have other (i j : Fin 16) : A (v i) (u j) = N i j := by simp [A,N,adjMatrix_apply,cross]
  have aa (i j : Fin 16) : (P^2 + N^2) i j = (A^2) (u i) (u j) := by
    rw [normRows, Matrix.add_apply, sq, sq, Matrix.mul_apply, Matrix.mul_apply, ← sum_add_distrib]
    simp only [P,N,Matrix.of_apply,other]
  have ab (i j : Fin 16) : (P*N + N*P) i j = (A^2) (u i) (v j) := by
    rw [normRows, Matrix.add_apply, Matrix.mul_apply, Matrix.mul_apply, ← sum_add_distrib]
    simp only [P,N,Matrix.of_apply,same]
  let J : Matrix (Fin 16) (Fin 16) ℤ := Matrix.of fun _ _ => 1
  have q0 : P^2 + N^2 = (5 : ℕ) • 1 + J := by
    ext i j
    have h := congrArg (fun M : Matrix V V ℤ => M (u i) (u j)) (square_excess G deg uniq)
    have nd : ¬ (excess G).Adj (u i) (u j) := by rw [hp,pu]; exact apart j i
    have eq : u i = u j ↔ i = j := by simp [u]
    simpa only [aa,Matrix.add_apply, adjMatrix_apply, if_neg nd, add_zero, Matrix.smul_apply,
      Matrix.one_apply, eq, J,Matrix.of_apply] using h
  have q1 : P*N + N*P = J - 1 := by
    ext i j
    have h := congrArg (fun M : Matrix V V ℤ => M (u i) (v j)) (square_excess G deg uniq)
    have ed : (excess G).Adj (u i) (v j) ↔ i = j := by rw [hp,pu]; simp [v,eq_comm]
    rw [ab]
    simp only [Matrix.add_apply, adjMatrix_apply, ed, Matrix.smul_apply, Matrix.one_apply_ne (apart i j),
      smul_zero, zero_add, Matrix.of_apply] at h
    simp only [Matrix.sub_apply, J, Matrix.of_apply,Matrix.one_apply]
    exact eq_sub_of_add_eq h
  refine ⟨P + N, P - N, ps.add ns, ps.sub ns, ?_, ?_, ?_, ?_⟩
  · intro i
    simp [P,N,A,adjMatrix_apply,noDiag]
  · intro i j
    by_cases h : G.Adj (u i) (u j) <;> by_cases k : G.Adj (u i) (v j) <;>
      simp_all [P,N,A,adjMatrix_apply]
  · change _ = _ + _ • J
    calc
      _ = (P^2 + N^2) + (P*N + N*P) := by noncomm_ring
      _ = _ := by rw [q0,q1]; abel
  · calc
      _ = (P^2 + N^2) - (P*N + N*P) := by noncomm_ring
      _ = _ := by rw [q0,q1]; abel

abbrev I := Fin 16

/-- The two standard labelled (16,6,2,2) graphs. -/
def rook (i j : I) : Bool :=
  decide (i ≠ j ∧ (i.val / 4 = j.val / 4 ∨ i.val % 4 = j.val % 4))

def shrikhande (i j : I) : Bool :=
  let a := (i.val / 4 + 4 - j.val / 4) % 4
  let b := (i.val % 4 + 4 - j.val % 4) % 4
  decide ((a,b) ∈ ([(0,1),(0,3),(1,0),(3,0),(1,1),(3,3)] : List (ℕ × ℕ)))

def Supports (B : I → I → Bool) (S : Matrix I I ℤ) : Prop :=
  ∀ i j, if B i j then S i j = 1 ∨ S i j = -1 else S i j = 0

def edgeSign (S : Matrix I I ℤ) (i j : I) : ZMod 2 :=
  if S (min i j) (max i j) = -1 then 1 else 0

theorem negative_square (B : I → I → Bool) (S : Matrix I I ℤ)
    (sym : S.IsSymm) (hs : Supports B S) (orth : S^2 = 6 • (1 : Matrix I I ℤ))
    (i j a b : I) (ij : i ≠ j) (ab : a ≠ b)
    (common : univ.filter (fun k => B i k && B j k) = {a,b}) :
    edgeSign S i a + edgeSign S j a + edgeSign S i b + edgeSign S j b = 1 := by
  classical
  have members (k : I) : (B i k = true ∧ B j k = true) ↔ k = a ∨ k = b := by
    have h := Finset.ext_iff.mp common k
    simpa using h
  have az := (members a).2 (Or.inl rfl)
  have bz := (members b).2 (Or.inr rfl)
  have form (x y : I) : edgeSign S x y = if S x y = -1 then 1 else 0 := by
    by_cases le : x ≤ y
    · simp [edgeSign,min_eq_left le,max_eq_right le]
    · have ge := le_of_not_ge le
      simp only [edgeSign, min_eq_right ge,max_eq_left ge,sym.apply y x]
  have row := congrArg (fun M : Matrix I I ℤ => M i j) orth
  simp only [sq,Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply_ne ij,smul_zero] at row
  have cut : ∑ k ∈ ({a,b} : Finset I), S i k * S k j = ∑ k, S i k * S k j := by
    apply Finset.sum_subset (subset_univ _)
    intro k _ hk
    have non : ¬ (B i k = true ∧ B j k = true) := by simpa [members] using hk
    by_cases h : B i k
    · have h' : B j k = false := by cases h' : B j k <;> simp_all
      have z : S j k = 0 := by simpa [Supports,h'] using hs j k
      rw [sym.apply j k, z, mul_zero]
    · have z : S i k = 0 := by simpa [Supports,h] using hs i k
      rw [z,zero_mul]
  rw [← cut] at row
  simp only [Finset.sum_insert (Finset.notMem_singleton.mpr ab),sum_singleton,
    sym.apply j a,sym.apply j b] at row
  have ia := hs i a
  have ja := hs j a
  have ib := hs i b
  have jb := hs j b
  simp only [az.1, az.2, bz.1, bz.2, if_true] at ia ja ib jb
  simp only [form]
  rcases ia with h|h <;> rcases ja with k|k <;> rcases ib with l|l <;> rcases jb with m|m <;>
    simp_all <;> decide

theorem no_signed_rook (S : Matrix I I ℤ) (sym : S.IsSymm)
    (hs : Supports rook S) (orth : S^2 = 6 • (1 : Matrix I I ℤ)) : False := by
  have h0 := negative_square rook S sym hs orth 0 3 1 2 (by decide) (by decide) (by decide +kernel)
  have h1 := negative_square rook S sym hs orth 0 2 1 3 (by decide) (by decide) (by decide +kernel)
  have h2 := negative_square rook S sym hs orth 0 1 2 3 (by decide) (by decide) (by decide +kernel)
  have flip (i j : I) : edgeSign S i j = edgeSign S j i := by simp [edgeSign, min_comm, max_comm]
  simp only [flip 2 1, flip 3 1, flip 3 2] at h0 h1 h2
  have bad : (0 : ZMod 2) = 1 := by
    linear_combination (norm := (ring_nf; simp [show (2 : ZMod 2) = 0 by decide])) h0 + h1 + h2
  exact (by decide : (0 : ZMod 2) ≠ 1) bad

theorem no_signed_shrikhande (S : Matrix I I ℤ) (sym : S.IsSymm)
    (hs : Supports shrikhande S) (orth : S^2 = 6 • (1 : Matrix I I ℤ)) : False := by
  have h0 := negative_square shrikhande S sym hs orth 0 2 1 3 (by decide) (by decide) (by decide +kernel)
  have h1 := negative_square shrikhande S sym hs orth 0 5 1 4 (by decide) (by decide) (by decide +kernel)
  have h2 := negative_square shrikhande S sym hs orth 0 4 3 5 (by decide) (by decide) (by decide +kernel)
  have h3 := negative_square shrikhande S sym hs orth 0 9 4 5 (by decide) (by decide) (by decide +kernel)
  have h4 := negative_square shrikhande S sym hs orth 1 14 2 13 (by decide) (by decide) (by decide +kernel)
  have h5 := negative_square shrikhande S sym hs orth 1 9 5 13 (by decide) (by decide) (by decide +kernel)
  have h6 := negative_square shrikhande S sym hs orth 2 14 3 13 (by decide) (by decide) (by decide +kernel)
  have h7 := negative_square shrikhande S sym hs orth 2 9 13 14 (by decide) (by decide) (by decide +kernel)
  have h8 := negative_square shrikhande S sym hs orth 3 9 4 14 (by decide) (by decide) (by decide +kernel)
  have flip (i j : I) : edgeSign S i j = edgeSign S j i := by simp [edgeSign, min_comm, max_comm]
  simp only [flip 2 1, flip 4 3, flip 5 1, flip 5 4, flip 9 4, flip 9 5, flip 14 2, flip 14 3, flip 14 13] at h0 h1 h2 h3 h4 h5 h6 h7 h8
  have bad : (0 : ZMod 2) = 1 := by
    linear_combination (norm := (ring_nf; simp [show (2 : ZMod 2) = 0 by decide, show (8 : ZMod 2) = 0 by decide])) h0 + h1 + h2 + h3 + h4 + h5 + h6 + h7 + h8
  exact (by decide : (0 : ZMod 2) ≠ 1) bad

end Cage70
