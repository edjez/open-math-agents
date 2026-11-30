import Mathlib

/-! Counting components of the induced cubic graph reduces to a finite incidence
matrix. Every proper nonempty choice of retained components leaves some high
vertex with exactly one or two retained neighbors. -/
namespace Erdos64CubicComponents
open Finset
open scoped Classical

/-- A high vertex that witnesses the deletion of two distinct blocks has
degree four and splits its four incidences equally between the two. -/
private theorem split_row {I : Type*} [DecidableEq I] (C : Finset I) (f : I → ℕ)
    {x y : I} (hx : x ∈ C) (hy : y ∈ C) (ne : x ≠ y)
    (high : 4 ≤ ∑ i ∈ C, f i) (smallX : ∑ i ∈ C.erase x, f i ≤ 2)
    (smallY : ∑ i ∈ C.erase y, f i ≤ 2) :
    (∑ i ∈ C, f i) = 4 ∧ f x=2 ∧ f y=2 ∧ (∑ i ∈ (C.erase y).erase x, f i)=0 := by
  have sx := sum_erase_add (s := C) f hx
  have sy := sum_erase_add (s := C) f hy
  have rest := sum_erase_add (s := C.erase y) f (mem_erase.mpr ⟨ne,hx⟩)
  omega

/-- If a nonempty proper set of columns always leaves a row sum of one or two,
there are at most one more columns than rows. Any row of sum at least five
removes the possible extra column. -/
theorem count {I J : Type*} [DecidableEq I] [DecidableEq J]
    (C : Finset I) (H : Finset J) (A : J → I → ℕ)
    (high : ∀ a ∈ H, 4 ≤ ∑ i ∈ C, A a i)
    (obstruction : ∀ S ⊆ C, S.Nonempty → S ≠ C →
      ∃ a ∈ H, 0 < ∑ i ∈ S, A a i ∧ ∑ i ∈ S, A a i ≤ 2) :
    C.card ≤ H.card+1 ∧ ((∃ a ∈ H, 5 ≤ ∑ i ∈ C, A a i) → C.card ≤ H.card) := by
  classical
  generalize eqn : C.card = n
  induction n using Nat.strong_induction_on generalizing C H A with
  | h n ih =>
    by_cases tiny : n ≤ 1
    · refine ⟨by omega,?_⟩
      rintro ⟨a,ha,_⟩
      have pos := card_pos.mpr (show H.Nonempty from ⟨a,ha⟩)
      omega
    have witness (x : C) : ∃ a ∈ H, 0 < ∑ i ∈ C.erase x.val, A a i ∧
        ∑ i ∈ C.erase x.val, A a i ≤ 2 := by
      apply obstruction (C.erase x.val) (erase_subset ..)
      · apply card_pos.mp
        rw [card_erase_of_mem x.prop]
        omega
      · exact (erase_ssubset x.prop).ne
    choose w mem small using witness
    by_cases injective : Function.Injective w
    · have bound : C.card ≤ H.card := by
        rw [← Fintype.card_coe,← Fintype.card_coe]
        apply Fintype.card_le_of_injective (fun x : C => (⟨w x,mem x⟩ : H))
        intro x y eq
        exact injective (congrArg Subtype.val eq)
      exact ⟨by omega,fun _ => by omega⟩
    obtain ⟨x,y,same,ne⟩ : ∃ x y : C, w x = w y ∧ x ≠ y := by simpa [Function.Injective] using injective
    have xy : x.val ≠ y.val := fun h => ne (Subtype.ext h)
    let a := w x
    let C' := C.erase y.val
    let H' := H.erase a
    let A' (j : J) (i : I) := A j i + if i=x.val then A j y.val else 0
    let lift (S : Finset I) := if x.val ∈ S then insert y.val S else S
    have xmem : x.val ∈ C' := mem_erase.mpr ⟨xy,x.prop⟩
    have exclude {S : Finset I} (sub : S ⊆ C') : y.val ∉ S := fun hy => notMem_erase _ _ (sub hy)
    have sums (j : J) (S : Finset I) (sub : S ⊆ C') :
        ∑ i ∈ S, A' j i = ∑ i ∈ lift S, A j i := by
      by_cases hx : x.val ∈ S
      · simp [A',lift,hx,exclude sub,sum_add_distrib,Nat.add_comm]
      · simp [A',lift,hx,sum_add_distrib]
    have liftall : lift C' = C := by simp [lift,xmem,C',y.prop]
    have allsum (j : J) : ∑ i ∈ C', A' j i = ∑ i ∈ C, A j i := (sums j C' Subset.rfl).trans (by rw [liftall])
    obtain ⟨degree,twoX,twoY,zero⟩ := split_row C (A a) x.prop y.prop xy (high a (mem x))
      (small x).2 (by simpa only [a,same] using (small y).2)
    have lifted (S : Finset I) (sub : S ⊆ C') : lift S ⊆ C := by
      have orig := sub.trans (erase_subset y.val C)
      by_cases hx : x.val ∈ S
      · simpa only [lift,if_pos hx] using (insert_subset y.prop orig)
      · simpa only [lift,if_neg hx] using orig
    have unhelpful (S : Finset I) (sub : S ⊆ C') :
        ¬(0 < ∑ i ∈ lift S, A a i ∧ ∑ i ∈ lift S, A a i ≤ 2) := by
      by_cases hx : x.val ∈ S
      · have pair : {x.val,y.val} ⊆ lift S := by
          rw [show lift S=insert y.val S by simp [lift,hx]]
          exact insert_subset (mem_insert_of_mem hx) (singleton_subset_iff.mpr (mem_insert_self ..))
        have big := Finset.sum_le_sum_of_subset (f := A a) pair
        simp [xy,twoX,twoY] at big
        omega
      · have smaller : lift S ⊆ (C.erase y.val).erase x.val := by
          rw [show lift S=S by simp [lift,hx]]
          exact fun i hi => mem_erase.mpr ⟨fun eq => hx (eq ▸ hi),sub hi⟩
        have bound := Finset.sum_le_sum_of_subset (f := A a) smaller
        omega
    have obs (S : Finset I) (sub : S ⊆ C') (nonempty : S.Nonempty) (proper : S ≠ C') :
        ∃ j ∈ H', 0 < ∑ i ∈ S, A' j i ∧ ∑ i ∈ S, A' j i ≤ 2 := by
      have incl : S ⊆ lift S := by by_cases hx : x.val ∈ S <;> simp [lift,hx]
      have strict : lift S ≠ C := by
        intro eq
        apply proper
        apply Subset.antisymm sub
        intro i hi
        have old := mem_erase.mp hi
        have hil : i ∈ lift S := eq.symm ▸ old.2
        by_cases hx : x.val ∈ S <;> simpa [lift,hx,old.1] using hil
      obtain ⟨j,hj,lower,upper⟩ := obstruction (lift S) (lifted S sub) (nonempty.mono incl) strict
      have other : j ≠ a := fun eq => unhelpful S sub (eq ▸ And.intro lower upper)
      exact ⟨j,mem_erase.mpr ⟨other,hj⟩,by rwa [sums j S sub],by rwa [sums j S sub]⟩
    have hc : C'.card+1=C.card := card_erase_add_one y.prop
    have hh : H'.card+1=H.card := card_erase_add_one (mem x)
    have bounds := ih C'.card (by omega) C' H' A'
      (fun j hj => by rw [allsum]; exact high j (mem_of_mem_erase hj)) obs rfl
    refine ⟨by omega,?_⟩
    rintro ⟨j,hj,big⟩
    have diff : j ≠ a := by rintro rfl; omega
    have improved := bounds.2 ⟨j,mem_erase.mpr ⟨diff,hj⟩,by rwa [allsum]⟩
    omega


open SimpleGraph
universe u

/-- Map the cubic vertices onto any set of blocks, keeping adjacent cubic
vertices together. Vertex minimality supplies the obstruction for the matrix. -/
theorem block_count {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {I : Type*} [Fintype I] [DecidableEq I] (block : V → I)
    (onto : ∀ i, ∃ x, G.degree x=3 ∧ block x=i)
    (closed : ∀ x y, G.degree x=3 → G.degree y=3 → G.Adj x y → block x=block y)
    (minimum : ∀ x, 3 ≤ G.degree x)
    (edge : ∀ ⦃x y⦄, G.Adj x y → G.degree x=3 ∨ G.degree y=3)
    (absent : ∀ k : ℕ, 2 ≤ k → ¬cycleGraph (2^k) ⊑ G)
    (smaller : ∀ (W : Type u) [Fintype W] (K : SimpleGraph W) [DecidableRel K.Adj],
      Fintype.card W < Fintype.card V → 3 ≤ K.minDegree → ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ K) :
    let H := univ.filter (fun x => 3 < G.degree x)
    Fintype.card I ≤ H.card+1 ∧ ((∃ a, 5 ≤ G.degree a) → Fintype.card I ≤ H.card) := by
  classical
  intro H
  let A (a : V) (i : I) := ((G.neighborFinset a).filter (fun x => block x=i)).card
  let T (a : V) (S : Finset I) := (G.neighborFinset a).filter (fun x => block x ∈ S)
  have fiber (a : V) (S : Finset I) : ∑ i ∈ S, A a i = (T a S).card :=
    sum_card_fiberwise_eq_card_filter _ _ _
  have row (a : V) : ∑ i : I, A a i = G.degree a := by rw [fiber]; simp [T]
  have high (a : V) (ha : a ∈ H) : 4 ≤ ∑ i : I, A a i := by
    rw [row]
    exact (mem_filter.mp ha).2
  have obstruction (S : Finset I) (_ : S ⊆ univ) (some : S.Nonempty) (proper : S ≠ univ) :
      ∃ a ∈ H, 0 < ∑ i ∈ S, A a i ∧ ∑ i ∈ S, A a i ≤ 2 := by
    by_contra! none
    let U : Set V := {v | (G.degree v=3 ∧ block v ∈ S) ∨ (3 < G.degree v ∧ (T v S).Nonempty)}
    obtain ⟨i,hi⟩ := some
    obtain ⟨v,hv,ev⟩ := onto i
    have : Nonempty U := ⟨⟨v,Or.inl ⟨hv,ev.symm ▸ hi⟩⟩⟩
    obtain ⟨j,hj⟩ : ∃ j : I, j ∉ S := by
      by_contra! all
      exact proper (eq_univ_of_forall all)
    obtain ⟨y,hy,ey⟩ := onto j
    have out : y ∉ U := by
      rintro (⟨_,inside⟩|⟨big,_⟩)
      · exact hj (ey ▸ inside)
      · omega
    have deg (w : U) : 3 ≤ (G.induce U).degree w := by
      rcases w.prop with ⟨cubic,inside⟩ | ⟨big,near⟩
      · have keep : G.neighborSet w.val ⊆ U := by
          intro z adj
          by_cases cz : G.degree z=3
          · exact Or.inl ⟨cz,(closed w.val z cubic cz adj) ▸ inside⟩
          · exact Or.inr ⟨by have := minimum z; omega,
              ⟨w.val,mem_filter.mpr ⟨(G.mem_neighborFinset ..).mpr adj.symm,inside⟩⟩⟩
        rw [degree_induce_of_neighborSet_subset keep]
        exact minimum w.val
      · have ha : w.val ∈ H := mem_filter.mpr ⟨mem_univ _,big⟩
        have many := none w.val ha ((fiber w.val S).ge.trans_lt' (card_pos.mpr near))
        have contained : T w.val S ⊆ G.neighborFinset w.val ∩ U.toFinset := by
          intro z hz
          obtain ⟨neighbor,inside⟩ := mem_filter.mp hz
          have cz := (edge ((G.mem_neighborFinset ..).mp neighbor)).resolve_left (by omega : G.degree w.val ≠ 3)
          exact mem_inter.mpr ⟨neighbor,Set.mem_toFinset.mpr (Or.inl ⟨cz,inside⟩)⟩
        have cap := card_le_card contained
        have eq := congrArg Finset.card (G.map_neighborFinset_induce (s := U) w)
        rw [card_map,card_neighborFinset_eq_degree] at eq
        rw [fiber] at many
        exact (show 3 ≤ (T w.val S).card from many).trans (cap.trans eq.ge)
    obtain ⟨k,hk,hc⟩ := smaller U (G.induce U) (Fintype.card_subtype_lt out)
      ((G.induce U).le_minDegree_of_forall_le_degree 3 deg)
    exact absent k hk (hc.trans (SimpleGraph.Embedding.induce U).isContained)
  obtain ⟨bnd,sharp⟩ := count (univ : Finset I) H A high obstruction
  rw [card_univ] at bnd sharp
  refine ⟨bnd,?_⟩
  rintro ⟨a,ha⟩
  exact sharp ⟨a,mem_filter.mpr ⟨mem_univ _,by omega⟩,by rwa [row]⟩

/-- The cubic-induced graph has at most h+1 connected components, or h if a
vertex has degree at least five. -/
theorem component_count {V : Type u} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (minimum : ∀ x, 3 ≤ G.degree x)
    (edge : ∀ ⦃x y⦄, G.Adj x y → G.degree x=3 ∨ G.degree y=3)
    (absent : ∀ k : ℕ, 2 ≤ k → ¬cycleGraph (2^k) ⊑ G)
    (smaller : ∀ (W : Type u) [Fintype W] (K : SimpleGraph W) [DecidableRel K.Adj],
      Fintype.card W < Fintype.card V → 3 ≤ K.minDegree → ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2^k) ⊑ K) :
    let H := univ.filter (fun x => 3 < G.degree x)
    let c := Nat.card (G.induce {x | G.degree x=3}).ConnectedComponent
    c ≤ H.card+1 ∧ ((∃ a, 5 ≤ G.degree a) → c ≤ H.card) := by
  classical
  intro H c
  let F := G.induce {x | G.degree x=3}
  by_cases emp : IsEmpty F.ConnectedComponent
  · have : c=0 := by exact Nat.card_of_isEmpty
    simp [this]
  have inhabited := not_isEmpty_iff.mp emp
  let top := Classical.choice inhabited
  let block (v : V) := if h : G.degree v=3 then F.connectedComponentMk ⟨v,h⟩ else top
  have onto (i : F.ConnectedComponent) : ∃ v, G.degree v=3 ∧ block v=i := by
    obtain ⟨x,hx⟩ : ∃ x, F.connectedComponentMk x=i := Quot.exists_rep i
    have lo : G.degree x.val=3 := x.prop
    exact ⟨x.val,lo,by simpa only [block,dif_pos lo] using hx⟩
  have closed (v w : V) (cv : G.degree v=3) (cw : G.degree w=3) (adj : G.Adj v w) : block v=block w := by
    simpa only [block,dif_pos cv,dif_pos cw] using
      SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj (show F.Adj ⟨v,cv⟩ ⟨w,cw⟩ from adj)
  let _ := Fintype.ofFinite F.ConnectedComponent
  simpa only [c,H,Nat.card_eq_fintype_card] using block_count G block onto closed minimum edge absent smaller

end Erdos64CubicComponents
