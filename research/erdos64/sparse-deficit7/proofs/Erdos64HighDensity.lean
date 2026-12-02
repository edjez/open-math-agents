import Erdos64HighVertices

/-! Edge deficits in the high-vertex projection of a minimum Erdős–Gyárfás counterexample. -/
namespace Erdos64HighDensity
open SimpleGraph Finset Erdos64HighVertices
open scoped Classical

/-- Distinct projected neighbors require distinct cubic witnesses at a high vertex. -/
theorem projected_degree_le {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (htwo : ∀ u, G.degree u = 3 →
      ((G.neighborFinset u).filter (fun x => 3 < G.degree x)).card ≤ 2)
    (Q : SimpleGraph {v : V // 3 < G.degree v}) [DecidableRel Q.Adj]
    (hQ : ∀ x y, Q.Adj x y ↔ x ≠ y ∧ ∃ u : V, G.degree u = 3 ∧ G.Adj u x.val ∧ G.Adj u y.val)
    (x : {v : V // 3 < G.degree v}) : Q.degree x ≤ G.degree x.val := by
  classical
  let B := Q.neighborFinset x
  have pick (y : B) : ∃ u : V, G.degree u = 3 ∧ G.Adj u x.val ∧ G.Adj u y.val.val :=
    ((hQ x y.val).mp ((Q.mem_neighborFinset ..).mp y.prop)).2
  choose w hw using pick
  let witness (y : B) : ↥(G.neighborFinset x.val) :=
    ⟨w y, (G.mem_neighborFinset ..).mpr (hw y).2.1.symm⟩
  have inject : Function.Injective witness := by
    intro y z eq
    by_contra ne
    have same : w y = w z := congrArg Subtype.val eq
    have yz : y.val.val ≠ z.val.val := fun h => ne (Subtype.ext (Subtype.ext h))
    have xy : x.val ≠ y.val.val := fun h => ((Q.mem_neighborFinset ..).mp y.prop).ne (Subtype.ext h)
    have xz : x.val ≠ z.val.val := fun h => ((Q.mem_neighborFinset ..).mp z.prop).ne (Subtype.ext h)
    let T := (G.neighborFinset (w y)).filter (fun v => 3 < G.degree v)
    have hx : x.val ∈ T := mem_filter.mpr ⟨(G.mem_neighborFinset ..).mpr (hw y).2.1, x.prop⟩
    have hy : y.val.val ∈ T := mem_filter.mpr ⟨(G.mem_neighborFinset ..).mpr (hw y).2.2, y.val.prop⟩
    have hz : z.val.val ∈ T := mem_filter.mpr
      ⟨(G.mem_neighborFinset ..).mpr (same.symm ▸ (hw z).2.2), z.val.prop⟩
    have sub : ({x.val,y.val.val,z.val.val} : Finset V) ⊆ T :=
      Finset.insert_subset_iff.mpr ⟨hx, Finset.insert_subset_iff.mpr ⟨hy, Finset.singleton_subset_iff.mpr hz⟩⟩
    have lower := card_le_card sub
    have upper : T.card ≤ 2 := htwo _ (hw y).1
    simp [xy,xz,yz] at lower
    omega
  have h := Fintype.card_le_of_injective witness inject
  rw [Fintype.card_coe,Fintype.card_coe] at h
  simpa only [B, card_neighborFinset_eq_degree] using h

/-- A structural profile of the high-vertex graph Q. Its edge deficit plus
its excess degrees above four is at most the cubic surplus of the original graph. -/
theorem profile {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hmin : 3 ≤ G.minDegree) (cubic : ∃ u, G.degree u = 3)
    (edge : ∀ ⦃a b⦄, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3)
    (nbr : ∀ u, G.degree u = 3 → ∃ v, G.Adj u v ∧ G.degree v = 3)
    (noCycle : ∀ k : ℕ, 2 ≤ k → ¬ cycleGraph (2 ^ k) ⊑ G)
    (smaller : ∀ (W : Type) [Fintype W] (K : SimpleGraph W) [DecidableRel K.Adj],
      Fintype.card W < Fintype.card V → 3 ≤ K.minDegree →
      ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ K) :
    ∃ (Q : SimpleGraph {v : V // 3 < G.degree v}) (_ : DecidableRel Q.Adj),
      (∀ k : ℕ, 2 ≤ k → ¬ cycleGraph (2 ^ k) ⊑ Q) ∧
      (∀ (W : Type) [Fintype W] (K : SimpleGraph W) [DecidableRel K.Adj],
        K ⊑ Q → K.minDegree ≤ 2) ∧
      (∀ v, Q.degree v ≤ G.degree v.val) ∧
      5 * Fintype.card {v : V // 3 < G.degree v} +
        (∑ v : {x : V // 3 < G.degree x}, (G.degree v.val - 4)) ≤
        Fintype.card V + Q.edgeFinset.card := by
  classical
  let L := univ.filter fun x => G.degree x = 3
  let H := univ.filter fun x => 3 < G.degree x
  let L₂ := L.filter fun x => ((G.neighborFinset x).filter (fun x => 3 < G.degree x)).card = 2
  have notThree (x : V) : G.degree x ≠ 3 ↔ 3 < G.degree x := by
    have h := hmin.trans (G.minDegree_le_degree x)
    omega
  have split : L.card + H.card = Fintype.card V := by
    simpa only [L, H, notThree, card_univ] using
      (univ : Finset V).card_filter_add_card_filter_not (fun x => G.degree x = 3)
  have htwo := highNeighbors_le_two G nbr
  have no4 : ¬ cycleGraph 4 ⊑ G := noCycle 2 (by decide)
  have sums : (∑ x ∈ H, G.degree x) = ∑ y ∈ L, ((G.neighborFinset y).filter (fun x => 3 < G.degree x)).card := by
    calc
      _ = ∑ x ∈ H, ∑ y ∈ L, if G.Adj x y then 1 else 0 := by
        apply sum_congr rfl
        intro x hx
        have hx' : G.degree x ≠ 3 := (notThree x).mpr (mem_filter.mp hx).2
        have eqN : L.filter (G.Adj x) = G.neighborFinset x := by
          ext y
          simp only [L, mem_filter, mem_univ, true_and, G.mem_neighborFinset]
          exact ⟨And.right, fun h => ⟨(edge h).resolve_left hx', h⟩⟩
        rw [Finset.sum_boole, eqN, G.card_neighborFinset_eq_degree, Nat.cast_id]
      _ = _ := by
        rw [sum_comm]
        apply sum_congr rfl
        intro y _
        have eqN : H.filter (fun x => G.Adj x y) = ((G.neighborFinset y).filter (fun x => 3 < G.degree x)) := by
          ext x
          simp [H, G.adj_comm, and_comm]
        rw [Finset.sum_boole, eqN, Nat.cast_id]
  have upper : ∑ y ∈ L, ((G.neighborFinset y).filter (fun x => 3 < G.degree x)).card ≤ L.card + L₂.card := by
    calc
      _ ≤ ∑ y ∈ L, (1 + if ((G.neighborFinset y).filter (fun x => 3 < G.degree x)).card = 2 then 1 else 0) := by
        apply sum_le_sum
        intro y hy
        have h := htwo y (mem_filter.mp hy).2
        split <;> omega
      _ = _ := by rw [sum_add_distrib, Finset.sum_boole]; simp [L₂]
  obtain ⟨Q, hQ⟩ := exists_high_graph G
  have cardQ : Fintype.card {x : V // 3 < G.degree x} = H.card :=
    Fintype.card_ofFinset (p := {x | 3 < G.degree x}) H (by simp [H])
  have hL₂ : L₂.card ≤ Q.edgeFinset.card := two_high_count_le_edges G no4 Q hQ
  refine ⟨Q, inferInstance, ?_, fun W _ K _ sub =>
    high_subgraph_has_low_degree G cubic htwo noCycle smaller Q hQ K sub, projected_degree_le G htwo Q hQ, ?_⟩
  · intro k hk copy
    have len : 3 ≤ 2^k := (by decide : 3 ≤ 2^2).trans (Nat.pow_le_pow_right (by decide) hk)
    have lifted := lift_high_cycle G htwo Q hQ len copy
    exact noCycle (k+1) (by omega) (by rw [pow_succ,Nat.mul_comm]; exact lifted)
  · have sumHigh : (∑ x : {v : V // 3 < G.degree v}, G.degree x.val) = ∑ x ∈ H, G.degree x := by
      apply sum_bij (fun x _ => x.val)
      · exact fun x _ => mem_filter.mpr ⟨mem_univ _,x.prop⟩
      · exact fun _ _ _ _ h => Subtype.ext h
      · exact fun y hy => ⟨⟨y,(mem_filter.mp hy).2⟩, mem_univ _,rfl⟩
      · exact fun _ _ => rfl
    have lower : 4 * H.card + (∑ x : {v : V // 3 < G.degree v}, (G.degree x.val - 4)) ≤ ∑ x ∈ H, G.degree x := by
      rw [← sumHigh, ← cardQ]
      calc
        _ = ∑ x : {v : V // 3 < G.degree v}, (4 + (G.degree x.val - 4)) := by simp [sum_add_distrib, Nat.mul_comm]
        _ ≤ _ := sum_le_sum (fun x _ => by
          have high := x.prop
          omega)
    omega

/-- If all degrees are at least three, the number of cubic vertices and the
sum of the excesses of the high degrees above four have the same parity. -/
theorem parity {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (minimum : ∀ v, 3 ≤ G.degree v) :
    Even ((univ.filter (fun x => G.degree x = 3)).card +
      ∑ v : {x : V // 3 < G.degree x}, (G.degree v.val - 4)) := by
  classical
  let L := univ.filter (fun x => G.degree x = 3)
  let H := univ.filter (fun x => 3 < G.degree x)
  have notThree (x : V) : ¬ G.degree x = 3 ↔ 3 < G.degree x := by
    have := minimum x
    omega
  have split : (∑ x ∈ L, G.degree x) + ∑ x ∈ H, G.degree x = 2 * G.edgeFinset.card := by
    rw [← G.sum_degrees_eq_twice_card_edges]
    simpa only [L,H,notThree] using
      (sum_filter_add_sum_filter_not (univ : Finset V) (fun x => G.degree x = 3) (fun x => G.degree x))
  have low : (∑ x ∈ L, G.degree x) = 3 * L.card := by
    calc
      _ = ∑ _ ∈ L, 3 := sum_congr rfl (fun _ h => (mem_filter.mp h).2)
      _ = _ := by simp [mul_comm]
  have high : (∑ x ∈ H, G.degree x) = 4 * H.card + ∑ x ∈ H, (G.degree x - 4) := by
    calc
      _ = ∑ x ∈ H, (4 + (G.degree x - 4)) := sum_congr rfl (fun _ h => by
        have bound : 3 < G.degree _ := (mem_filter.mp h).2
        omega)
      _ = _ := by simp [sum_add_distrib,mul_comm]
  have coe : (∑ x : {v : V // 3 < G.degree v}, (G.degree x.val - 4)) =
      ∑ x ∈ H, (G.degree x - 4) := by
    apply sum_bij (fun x _ => x.val)
    · exact fun x _ => mem_filter.mpr ⟨mem_univ _, x.prop⟩
    · exact fun _ _ _ _ h => Subtype.ext h
    · exact fun y hy => ⟨⟨y,(mem_filter.mp hy).2⟩, mem_univ _,rfl⟩
    · exact fun _ _ => rfl
  change Even (L.card + _)
  rw [coe]
  rw [low, high] at split
  exact Nat.even_iff.mpr (by omega)

/-- A uniform odd lower bound on the edge deficit of large projected graphs
rounds up to an even lower bound for the cubic surplus. The size condition
handles the complementary small projections by counting high vertices. -/
theorem cubic_surplus_of_deficit {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hmin : 3 ≤ G.minDegree) (cubic : ∃ u, G.degree u = 3)
    (edge : ∀ ⦃a b⦄, G.Adj a b → G.degree a = 3 ∨ G.degree b = 3)
    (nbr : ∀ u, G.degree u = 3 → ∃ v, G.Adj u v ∧ G.degree v = 3)
    (bad : ∀ k : ℕ, 2 ≤ k → ¬ cycleGraph (2 ^ k) ⊑ G)
    (smaller : ∀ (W : Type) [Fintype W] (K : SimpleGraph W) [DecidableRel K.Adj],
      Fintype.card W < Fintype.card V → 3 ≤ K.minDegree →
      ∃ k : ℕ, 2 ≤ k ∧ cycleGraph (2 ^ k) ⊑ K)
    (threshold half : ℕ)
    (bound : ∀ (W : Type) [Fintype W] (Q : SimpleGraph W) [DecidableRel Q.Adj],
      threshold ≤ Fintype.card W →
      (∀ (X : Type) [Fintype X] (K : SimpleGraph X) [DecidableRel K.Adj],
        K ⊑ Q → K.minDegree ≤ 2) → (¬ cycleGraph 4 ⊑ Q) → (¬ cycleGraph 8 ⊑ Q) →
      Q.edgeFinset.card + (2*half+1) ≤ 2*Fintype.card W)
    (size : 3*(threshold-1)+(2*half+1) < Fintype.card V) :
    2*Fintype.card V + (2*half+2) ≤ 3*(univ.filter (fun x => G.degree x = 3)).card := by
  classical
  let L := univ.filter (fun x => G.degree x = 3)
  let H := {x : V // 3 < G.degree x}
  have notThree (x : V) : ¬ G.degree x = 3 ↔ 3 < G.degree x := by
    have lower := hmin.trans (G.minDegree_le_degree x)
    omega
  have parts : L.card + Fintype.card H = Fintype.card V := by
    have count : Fintype.card H = (univ.filter (fun x => 3 < G.degree x)).card :=
      Fintype.card_ofFinset (p := {x : V | 3 < G.degree x}) _ (fun _ => by simp)
    rw [count]
    simpa only [L, notThree, card_univ] using
      (univ : Finset V).card_filter_add_card_filter_not (fun x => G.degree x = 3)
  change 2*Fintype.card V + (2*half+2) ≤ 3*L.card
  by_cases large : threshold ≤ Fintype.card H
  · obtain ⟨Q,dec,absent,low,_,profileBound⟩ := profile G hmin cubic edge nbr bad smaller
    have sparse := bound H Q large low (absent 2 (by decide)) (absent 3 (by decide))
    let extra := ∑ v : H, (G.degree v.val - 4)
    change 5 * Fintype.card H + extra ≤ Fintype.card V + Q.edgeFinset.card at profileBound
    obtain ⟨w,hw⟩ := parity G (fun v => hmin.trans (G.minDegree_le_degree v))
    change L.card + extra = w+w at hw
    omega
  · omega

end Erdos64HighDensity
