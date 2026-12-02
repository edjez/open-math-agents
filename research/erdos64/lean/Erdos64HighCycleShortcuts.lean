import Erdos64HighVertices

/-! Local restrictions on the edges between suppliers of a five-cycle in the
high-vertex projection. -/
namespace Erdos64HighCycleShortcuts

open Finset SimpleGraph
open scoped Classical

/-- In a projected five-cycle, edges between the first two and the middle two
suppliers shorten the lifted ten-cycle to an eight-cycle. -/
theorem eight_of_two_shortcuts {V : Type*} (G : SimpleGraph V)
    (high supplier : Fin 5 ↪ V)
    (apart : ∀ i j, high i ≠ supplier j)
    (spokes : ∀ i, G.Adj (high i) (supplier i) ∧ G.Adj (supplier i) (high (i + 1)))
    (first : G.Adj (supplier 0) (supplier 1))
    (second : G.Adj (supplier 2) (supplier 3)) : cycleGraph 8 ⊑ G := by
  have high_ne (i j : Fin 5) (ne : i ≠ j) : high i ≠ high j := high.injective.ne ne
  have supplier_ne (i j : Fin 5) (ne : i ≠ j) : supplier i ≠ supplier j := supplier.injective.ne ne
  have rest₁ : G.Adj (supplier 1) (high 2) := (spokes 1).2
  have rest₂ : G.Adj (supplier 3) (high 4) := (spokes 3).2
  have close : G.Adj (supplier 4) (high 0) := (spokes 4).2
  apply Erdos64HighVertices.cycle_of_ring G
    [high 0, supplier 0, supplier 1, high 2, supplier 2, supplier 3, high 4, supplier 4]
  · change 3 ≤ 8
    decide
  · simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,not_or,not_false_eq_true,and_true,List.nodup_nil]
    repeat' first | constructor | exact apart _ _ | exact (apart _ _).symm |
      solve | apply high_ne; decide | apply supplier_ne; decide
  · simp [(spokes 0).1,first,rest₁,(spokes 2).1,second,rest₂,(spokes 4).1]
  · simpa using close

/-- In a dyadic-cycle-free host, there is at most one edge joining consecutive
suppliers on a high-vertex five-cycle, provided those suppliers are cubic. -/
theorem one_shortcut_of_no_eight {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (high supplier : Fin 5 ↪ V)
    (apart : ∀ i j, high i ≠ supplier j)
    (spokes : ∀ i, G.Adj (high i) (supplier i) ∧ G.Adj (supplier i) (high (i + 1)))
    (cubic : ∀ i, G.degree (supplier i) = 3)
    (noEight : ¬cycleGraph 8 ⊑ G)
    (i j : Fin 5)
    (hi : G.Adj (supplier i) (supplier (i + 1)))
    (hj : G.Adj (supplier j) (supplier (j + 1))) : i = j := by
  classical
  have adjacent (i : Fin 5) (ha : G.Adj (supplier i) (supplier (i + 1)))
      (hb : G.Adj (supplier (i + 1)) (supplier ((i + 1) + 1))) : False := by
    have neH : high (i + 1) ≠ high ((i + 1) + 1) := high.injective.ne (by
      have closed : ∀ i : Fin 5, i + 1 ≠ (i + 1) + 1 := by decide
      exact closed i)
    have neS : supplier i ≠ supplier ((i + 1) + 1) := supplier.injective.ne (by
      have closed : ∀ i : Fin 5, i ≠ (i + 1) + 1 := by decide
      exact closed i)
    let vertices : Finset V :=
      {high (i + 1), high ((i + 1) + 1), supplier i, supplier ((i + 1) + 1)}
    have contained : vertices ⊆ G.neighborFinset (supplier (i + 1)) := by
      intro v hv
      simp only [vertices,mem_insert,mem_singleton] at hv
      rw [G.mem_neighborFinset]
      rcases hv with rfl | rfl | rfl | rfl
      · exact (spokes (i + 1)).1.symm
      · exact (spokes (i + 1)).2
      · exact ha.symm
      · exact hb
    have four : vertices.card = 4 := by
      simp [vertices,neH,neS,apart]
    have upper := card_le_card contained
    rw [four,G.card_neighborFinset_eq_degree,cubic] at upper
    omega
  have distant (i : Fin 5) (ha : G.Adj (supplier i) (supplier (i + 1)))
      (hb : G.Adj (supplier (i + 2)) (supplier ((i + 2) + 1))) : False := by
    let rotation := (Equiv.addRight i).toEmbedding
    apply noEight (eight_of_two_shortcuts G (rotation.trans high) (rotation.trans supplier)
      (fun a b => apart (rotation a) (rotation b)) ?_ ?_ ?_)
    · intro t
      change G.Adj (high (t+i)) (supplier (t+i)) ∧ G.Adj (supplier (t+i)) (high (t+1+i))
      simpa only [add_assoc,add_left_comm,add_comm] using spokes (t+i)
    · change G.Adj (supplier (0+i)) (supplier (1+i))
      simpa only [zero_add,add_zero,add_comm] using ha
    · change G.Adj (supplier (2+i)) (supplier (3+i))
      have eq : (3 : Fin 5) = 2+1 := by decide
      simpa only [eq,add_assoc,add_left_comm,add_comm] using hb
  by_contra ne
  have configuration : ∀ i j : Fin 5, i ≠ j →
      j = i+1 ∨ i = j+1 ∨ j = i+2 ∨ i = j+2 := by decide
  rcases configuration i j ne with h | h | h | h
  · subst j
    exact adjacent i hi hj
  · subst i
    exact adjacent j hj hi
  · subst j
    exact distant i hi hj
  · subst i
    exact distant j hj hi

/-- The one-shortcut bound applies directly to consecutive edge suppliers of
the high-vertex projection. Distinctness of the suppliers follows from each
cubic vertex having a cubic neighbor. -/
theorem one_shortcut_in_high_projection {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (high : Fin 5 ↪ {v : V // 3 < G.degree v}) (supplier : Fin 5 → V)
    (spokes : ∀ i, G.Adj (high i).val (supplier i) ∧
      G.Adj (supplier i) (high (i + 1)).val)
    (cubic : ∀ i, G.degree (supplier i) = 3)
    (neighbor : ∀ u, G.degree u = 3 → ∃ v, G.Adj u v ∧ G.degree v = 3)
    (noEight : ¬cycleGraph 8 ⊑ G)
    (i j : Fin 5)
    (hi : G.Adj (supplier i) (supplier (i + 1)))
    (hj : G.Adj (supplier j) (supplier (j + 1))) : i = j := by
  classical
  let hub := high.trans (Function.Embedding.subtype fun v => 3 < G.degree v)
  let S (i : Fin 5) := (G.neighborFinset (supplier i)).filter (fun v => 3 < G.degree v)
  have apart (i j : Fin 5) : hub i ≠ supplier j := by
    intro same
    have h := (high i).prop
    change 3 < G.degree (hub i) at h
    rw [same, cubic] at h
    omega
  have pairs (i : Fin 5) : ({i,i+1} : Finset (Fin 5)).map hub = S i := by
    have near : hub i ∈ S i := mem_filter.mpr
      ⟨(G.mem_neighborFinset ..).mpr (spokes i).1.symm, (high i).prop⟩
    have far : hub (i+1) ∈ S i := mem_filter.mpr
      ⟨(G.mem_neighborFinset ..).mpr (spokes i).2, (high (i+1)).prop⟩
    apply eq_of_subset_of_card_le
    · simp [Finset.map_insert,Finset.insert_subset_iff,near,far]
    · rw [card_map,card_pair]
      · exact Erdos64HighVertices.highNeighbors_le_two G neighbor _ (cubic i)
      · have ne : ∀ i : Fin 5, i ≠ i+1 := by decide
        exact ne i
  have inj : Function.Injective supplier := by
    intro a b h
    have sameNeighbors : S a = S b := congrArg
      (fun x => (G.neighborFinset x).filter (fun v => 3 < G.degree v)) h
    have same := (pairs a).trans (sameNeighbors.trans (pairs b).symm)
    have distinct : ∀ a b : Fin 5, ({a,a+1} : Finset (Fin 5)) = {b,b+1} → a = b := by decide
    exact distinct a b (Finset.map_injective hub same)
  exact one_shortcut_of_no_eight G hub ⟨supplier,inj⟩ apart spokes cubic noEight i j hi hj

end Erdos64HighCycleShortcuts

#print axioms Erdos64HighCycleShortcuts.one_shortcut_in_high_projection
