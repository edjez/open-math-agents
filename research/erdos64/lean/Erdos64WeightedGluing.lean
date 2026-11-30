import Erdos64SmallCells
import Erdos64BridgelessWeights

/-! Combining cubic-base cycle weights with actual graph gluing. -/
namespace Erdos64WeightedGluing

open SimpleGraph Finset Erdos64GluingWindows Erdos64BridgelessWeights
open scoped Classical
noncomputable section

variable {I V : Type*} [Fintype I] [DecidableEq I]

/-- Disjoint, linked transit windows along one cyclic list of cells. -/
structure CycleWindows (G : SimpleGraph V) where
  windows : I → Window G
  cells : List I
  distinct : cells.Nodup
  nonempty : cells ≠ []
  disjoint : ∀ {i j}, i ≠ j → Disjoint (windows i).inside (windows j).inside
  next : cells.IsChain (fun i j => G.Adj (windows i).exit (windows j).entry)
  closing : G.Adj (windows (cells.getLast nonempty)).exit (windows (cells.head nonempty)).entry

def CycleWindows.lower {G : SimpleGraph V} (placement : CycleWindows (I := I) G) : ℕ :=
  ∑ i ∈ placement.cells.toFinset, (placement.windows i).lo

def CycleWindows.upper {G : SimpleGraph V} (placement : CycleWindows (I := I) G) : ℕ :=
  ∑ i ∈ placement.cells.toFinset, (placement.windows i).hi

/-- The total slack, adjusted for the empty even subgraph. -/
def Enough (B : SimpleGraph I) (s : ℤ) : Prop :=
  0 ≤ s ∨ -12 * ((evenCount B : ℤ)-1) < (evenCount B : ℤ)*s

/-- If cycle weights are twice the corresponding upper sums minus four times
the lower sums, a nonnegative total weight on the base forces a dyadic cycle
in the expanded graph. The weighing convention comes from assigning weight
`(sum of port-pair slacks) - 2*(slack of the omitted pair)` to each half-edge. -/
theorem exists_dyadic_of_weights_refined {B : SimpleGraph I} {G : SimpleGraph V} (w : Sym2 I → ℤ)
    (someEdge : (edges B).Nonempty) (subcubic : ∀ i, B.degree i ≤ 3)
    (noBridge : ∀ e, e ∈ edges B → ¬ B.IsBridge e)
    (density : Enough B (weight w B))
    (placed : ∀ H : SimpleGraph I, H ≤ B → ∀ (i : I) (p : H.Walk i i), p.IsCycle →
      ∃ placement : CycleWindows (I := I) G,
        3 ≤ placement.lower ∧
        weight w p.toSubgraph.spanningCoe = 2*((placement.upper : ℤ)-2*(placement.lower : ℤ))) :
    ∃ k ≥ 2, cycleGraph (2^k) ⊑ G := by
  have heavy : ∃ H : SimpleGraph I, H ≤ B ∧ ∃ (i : I) (p : H.Walk i i),
      p.IsCycle ∧ -6 < weight w p.toSubgraph.spanningCoe := by
    rcases density with h | h
    · obtain ⟨H,hH,i,p,hp,hw⟩ := exists_nonnegative_cycle w someEdge subcubic noBridge h
      exact ⟨H,hH,i,p,hp,by omega⟩
    · apply heavier_cycle_of_average w (-6) (by decide) subcubic noBridge
      rwa [show 2 * ((evenCount B : ℤ) - 1) * (-6) = -12 * ((evenCount B : ℤ)-1) by ring]
  obtain ⟨H,hH,i,p,hp,hw⟩ := heavy
  obtain ⟨placement,large,eq⟩ := placed H hH i p hp
  have dense : 2*placement.lower-2 ≤ placement.upper := by omega
  exact lift_dyadic placement.windows placement.cells placement.distinct placement.nonempty
    (fun h => placement.disjoint h) placement.next placement.closing large dense

theorem exists_dyadic_of_weights {B : SimpleGraph I} {G : SimpleGraph V} (w : Sym2 I → ℤ)
    (someEdge : (edges B).Nonempty) (subcubic : ∀ i, B.degree i ≤ 3)
    (noBridge : ∀ e, e ∈ edges B → ¬ B.IsBridge e)
    (nonnegative : 0 ≤ weight w B)
    (placed : ∀ H : SimpleGraph I, H ≤ B → ∀ (i : I) (p : H.Walk i i), p.IsCycle →
      ∃ placement : CycleWindows (I := I) G,
        3 ≤ placement.lower ∧
        weight w p.toSubgraph.spanningCoe = 2*((placement.upper : ℤ)-2*(placement.lower : ℤ))) :
    ∃ k ≥ 2, cycleGraph (2^k) ⊑ G :=
  exists_dyadic_of_weights_refined w someEdge subcubic noBridge (Or.inl nonnegative) placed

/-- The small-library density threshold, stated through its edge and
cycle balance identities. The local weights are independent of the
orientation of the ports. -/
theorem exists_dyadic_of_small_cells {B : SimpleGraph I} {G : SimpleGraph V}
    (kind : I → Fin 5) (w : Sym2 I → ℤ)
    (someEdge : (edges B).Nonempty) (subcubic : ∀ i, B.degree i ≤ 3)
    (noBridge : ∀ e, e ∈ edges B → ¬ B.IsBridge e)
    (balance : weight w B = ∑ i, Erdos64SmallCells.kindSlack (kind i))
    (density : 0 ≤ ∑ i, Erdos64SmallCells.kindSlack (kind i))
    (placed : ∀ H : SimpleGraph I, H ≤ B → ∀ (i : I) (p : H.Walk i i), p.IsCycle →
      ∃ placement : CycleWindows (I := I) G,
        3 ≤ placement.lower ∧
        weight w p.toSubgraph.spanningCoe = 2*((placement.upper : ℤ)-2*(placement.lower : ℤ))) :
    ∃ k ≥ 2, cycleGraph (2^k) ⊑ G :=
  exists_dyadic_of_weights w someEdge subcubic noBridge (balance ▸ density) placed

open Erdos64SmallCells

/-- An indexing of the three neighbors identifies a pair of used ports by
the unique index of the unused neighbor. -/
abbrev PortIndex (B : SimpleGraph I) := ∀ i, B.neighborSet i ≃ Fin 3

private def halfWeight {B : SimpleGraph I} (ports : PortIndex B)
    (kind : I → Fin 5) (special : I → Fin 3) (i j : I) : ℤ :=
  if h : B.Adj i j then
    kindSlack (kind i) - 2 * slack (kindProfiles (kind i) (special i) (ports i ⟨j,h⟩))
  else 0

omit [DecidableEq I] in
private theorem total_balance {B : SimpleGraph I} (ports : PortIndex B)
    (kind : I → Fin 5) (special : I → Fin 3) :
    weight (edgeWeight (halfWeight ports kind special)) B = ∑ i, kindSlack (kind i) := by
  rw [weight_eq_sum_neighbors]
  apply Finset.sum_congr rfl
  intro i _
  let f (j : Fin 3) := kindSlack (kind i) - 2 * slack (kindProfiles (kind i) (special i) j)
  have eq := Fintype.sum_equiv (ports i) (fun j => halfWeight ports kind special i j.val) f
    (fun j => by
      have hj : B.Adj i j.val := j.property
      simp [halfWeight,f,hj])
  rw [eq]
  simp only [f,Finset.sum_sub_distrib,← Finset.mul_sum,sum_slack]
  simp
  ring

private theorem omitted_card (a : Fin 3) : Fintype.card {i : Fin 3 // i ≠ a} = 2 := by
  rw [Fintype.card_subtype_compl (· = a)]
  simp

private theorem sum_off_three (f : Fin 3 → ℤ) (a : Fin 3) :
    (∑ j : {j : Fin 3 // j ≠ a}, f j.val) =
      (∑ j, f j) - f a := by
  have h := Finset.sum_subtype_eq_sum_filter (s := (Finset.univ : Finset (Fin 3))) f
    (p := (· ≠ a))
  rw [Finset.subtype_univ,Finset.filter_ne'] at h
  rw [h]
  have h' := Finset.sum_erase_add (Finset.univ : Finset (Fin 3)) f (Finset.mem_univ a)
  omega

omit [DecidableEq I] in
private theorem contribution_of_pair {B C : SimpleGraph I} (hCB : C ≤ B)
    (ports : PortIndex B) (kind : I → Fin 5) (special : I → Fin 3) (i : I) (a : Fin 3)
    (two : Fintype.card (C.neighborSet i) = 2)
    (omitted : ∀ j : C.neighborSet i, ports i ⟨j.val,hCB j.property⟩ ≠ a) :
    (∑ j : C.neighborSet i, halfWeight ports kind special i j.val) =
      2 * slack (kindProfiles (kind i) (special i) a) := by
  let funIndex (j : C.neighborSet i) : {q : Fin 3 // q ≠ a} :=
    ⟨ports i ⟨j.val,hCB j.property⟩,omitted j⟩
  have inj : Function.Injective funIndex := by
    intro u v eq
    exact Subtype.ext (congrArg (fun j : B.neighborSet i => j.val)
      ((ports i).injective (congrArg Subtype.val eq)))
  let label := Equiv.ofBijective funIndex
    ((Fintype.bijective_iff_injective_and_card _).2 ⟨inj,two.trans (omitted_card a).symm⟩)
  let f (q : Fin 3) := kindSlack (kind i) - 2 * slack (kindProfiles (kind i) (special i) q)
  have eq := Fintype.sum_equiv label (fun j => halfWeight ports kind special i j.val)
    (fun q => f q.val) (fun j => by simp [label,funIndex,f,halfWeight,hCB j.property])
  rw [eq,sum_off_three]
  simp only [f,Finset.sum_sub_distrib,← Finset.mul_sum,sum_slack]
  simp
  ring

/-- To use an actual base cycle, supply the list of visited cells with their
linked windows and indicate which port index it omits at each visited cell.
The global and cycle weight identities follow from these local conditions. -/
theorem exists_dyadic_of_port_windows_refined {B : SimpleGraph I} {G : SimpleGraph V}
    (ports : PortIndex B) (kind : I → Fin 5) (special : I → Fin 3)
    (someEdge : (edges B).Nonempty) (noBridge : ∀ e, e ∈ edges B → ¬ B.IsBridge e)
    (density : Enough B (∑ i, kindSlack (kind i)))
    (placed : ∀ H : SimpleGraph I, ∀ hH : H ≤ B,
      ∀ (i : I) (p : H.Walk i i), p.IsCycle →
      ∃ (place : CycleWindows (I := I) G) (unusedPort : I → Fin 3),
        3 ≤ place.lower ∧
        (∀ v, v ∈ place.cells ↔ (p.toSubgraph.spanningCoe.neighborSet v).Nonempty) ∧
        (∀ v ∈ place.cells, ∀ j : p.toSubgraph.spanningCoe.neighborSet v,
          ports v ⟨j.val,hH (p.toSubgraph.spanningCoe_le j.property)⟩ ≠ unusedPort v) ∧
        (∀ v ∈ place.cells, (place.windows v).lo = low (kindProfiles (kind v) (special v) (unusedPort v)) ∧
          (place.windows v).hi = high (kindProfiles (kind v) (special v) (unusedPort v)))) :
    ∃ k ≥ 2, cycleGraph (2^k) ⊑ G := by
  classical
  let w := edgeWeight (halfWeight ports kind special)
  have cubic (i : I) : B.degree i ≤ 3 := by
    rw [← card_neighborSet_eq_degree, Fintype.card_congr (ports i)]
    decide
  apply exists_dyadic_of_weights_refined w someEdge cubic noBridge
    ((total_balance ports kind special) ▸ density)
  intro H hH i p hp
  obtain ⟨place,unusedPort,large,visited,missing,profile⟩ := placed H hH i p hp
  let C := p.toSubgraph.spanningCoe
  have hCB : C ≤ B := p.toSubgraph.spanningCoe_le.trans hH
  let g (v : I) := 2 * ((place.windows v).hi - 2 * ((place.windows v).lo : ℤ))
  refine ⟨place,large,?_⟩
  change weight w C = _
  have byLocal : weight w C = ∑ v ∈ place.cells.toFinset, g v := by
    unfold w
    rw [weight_eq_sum_neighbors]
    have eq : place.cells.toFinset = univ.filter (· ∈ place.cells) := by ext v; simp
    rw [eq,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro v _
    by_cases he : v ∈ place.cells
    · rw [if_pos he]
      have degreeTwo := hp.isCycles_spanningCoe_toSubgraph ((visited v).mp he)
      have two : Fintype.card (C.neighborSet v) = 2 := by
        rw [Fintype.card_eq_nat_card, Nat.card_coe_set_eq]
        exact degreeTwo
      rw [contribution_of_pair hCB ports kind special v (unusedPort v) two (missing v he)]
      simp [g,slack,(profile v he).1,(profile v he).2]
    · rw [if_neg he]
      exact Fintype.sum_eq_zero _ fun j => (he ((visited v).mpr ⟨j.val,j.property⟩)).elim
  rw [byLocal]
  simp only [g,CycleWindows.lower,CycleWindows.upper,Nat.cast_sum,← Finset.mul_sum,Finset.sum_sub_distrib]


theorem exists_dyadic_of_port_windows {B : SimpleGraph I} {G : SimpleGraph V}
    (ports : PortIndex B) (kind : I → Fin 5) (special : I → Fin 3)
    (someEdge : (edges B).Nonempty) (noBridge : ∀ e, e ∈ edges B → ¬ B.IsBridge e)
    (density : 0 ≤ ∑ i, kindSlack (kind i))
    (placed : ∀ H : SimpleGraph I, ∀ hH : H ≤ B,
      ∀ (i : I) (p : H.Walk i i), p.IsCycle →
      ∃ (place : CycleWindows (I := I) G) (unusedPort : I → Fin 3),
        3 ≤ place.lower ∧
        (∀ v, v ∈ place.cells ↔ (p.toSubgraph.spanningCoe.neighborSet v).Nonempty) ∧
        (∀ v ∈ place.cells, ∀ j : p.toSubgraph.spanningCoe.neighborSet v,
          ports v ⟨j.val,hH (p.toSubgraph.spanningCoe_le j.property)⟩ ≠ unusedPort v) ∧
        (∀ v ∈ place.cells, (place.windows v).lo = low (kindProfiles (kind v) (special v) (unusedPort v)) ∧
          (place.windows v).hi = high (kindProfiles (kind v) (special v) (unusedPort v)))) :
    ∃ k ≥ 2, cycleGraph (2^k) ⊑ G :=
  exists_dyadic_of_port_windows_refined ports kind special someEdge noBridge (Or.inl density) placed


end
end Erdos64WeightedGluing
