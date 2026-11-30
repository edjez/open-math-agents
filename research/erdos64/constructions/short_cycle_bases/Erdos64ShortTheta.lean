import Erdos64ConcreteExpansion

/-!
Obstructions from short theta subgraphs in the Erdős–Gyárfás five-cell
construction. The transit intervals and projection are from García, §3,
https://arxiv.org/html/2609.04686v1#S3, and the project's five explicit cells.
-/
namespace Erdos64ShortTheta

open SimpleGraph Erdos64GluingWindows Erdos64SmallCells
open Erdos64CellTemplates Erdos64ConcreteExpansion
open scoped BigOperators

/-- The four forbidden lengths in the five-cell problem. -/
def HasForbidden {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ k : Fin 4, cycleGraph (2 ^ (k.val + 2)) ⊑ G

private abbrev maxLow : Kind → ℕ := ![1, 2, 3, 4, 6]

/-- A forbidden length falls in the window even at the largest permitted minima. -/
def Forced (ks : List Kind) : Prop :=
  ∃ k : Fin 4, (ks.map maxLow).sum ≤ 2 ^ (k.val + 2) ∧
    2 ^ (k.val + 2) ≤ (ks.map size).sum

instance (ks : List Kind) : Decidable (Forced ks) :=
  inferInstanceAs (Decidable (∃ _ : Fin 4, _ ∧ _))

private theorem profile_bounds :
    ∀ (k : Kind) (a b : Fin 3),
      low (profile k a b) ≤ maxLow k ∧ high (profile k a b) = size k := by
  decide +kernel

private def TrianglePattern (ks : List Kind) : Prop :=
  ks.count 0 = 3 ∨ (ks.count 0 = 1 ∧ (ks.count 1 = 2 ∨ ks.count 3 = 2))

/-- The two possible multisets of cell kinds for a square in an avoiding expansion. -/
def SquarePattern (ks : List Kind) : Prop :=
  (ks.count 0 = 3 ∧ ks.count 1 = 1) ∨
    (ks.count 0 = 1 ∧ ks.count 1 = 2 ∧ ks.count 3 = 1)

private instance (ks : List Kind) : Decidable (TrianglePattern ks) :=
  inferInstanceAs (Decidable (_ ∨ (_ ∧ (_ ∨ _))))

instance (ks : List Kind) : Decidable (SquarePattern ks) :=
  inferInstanceAs (Decidable ((_ ∧ _) ∨ (_ ∧ _)))

private theorem triangle_table :
    ∀ a b c : Kind, Forced [a,b,c] ∨ TrianglePattern [a,b,c] := by
  decide +kernel

private theorem square_table :
    ∀ a b c d : Kind, Forced [a,b,c,d] ∨ SquarePattern [a,b,c,d] := by
  decide +kernel

private theorem diamond_table :
    ∀ a b c d : Kind, TrianglePattern [a,c,b] → TrianglePattern [a,d,b] →
      SquarePattern [a,c,b,d] → False := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem theta133_table :
    ∀ a b c d f g : Kind, SquarePattern [a,c,d,b] → SquarePattern [a,f,g,b] →
      Forced [a,c,d,b,g,f] := by
  decide +kernel

set_option maxRecDepth 65536 in
set_option maxHeartbeats 0 in
private theorem k23_table :
    ∀ a b c d f : Kind,
      SquarePattern [a,c,b,d] → SquarePattern [a,c,b,f] → SquarePattern [a,d,b,f] →
      (((a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 1)) ∧ c = 0 ∧ d = 0 ∧ f = 0) ∨
      (((a = 3 ∧ b = 0) ∨ (a = 0 ∧ b = 3)) ∧ c = 1 ∧ d = 1 ∧ f = 1) := by
  decide +kernel

variable {I V : Type*} {B : SimpleGraph I} {G : SimpleGraph V}

private def entering (e : Expansion B G) {n : ℕ}
    (v : Fin n ↪ I) (edge : ∀ j, B.Adj (v j) (v (next j))) (j : Fin n) : Fin 3 :=
  e.ports (v j) ⟨v (prev j), by
    show B.Adj (v j) (v (prev j))
    simpa only [next_prev] using (edge (prev j)).symm⟩

private def exiting (e : Expansion B G) {n : ℕ}
    (v : Fin n ↪ I) (edge : ∀ j, B.Adj (v j) (v (next j))) (j : Fin n) : Fin 3 :=
  e.ports (v j) ⟨v (next j), edge j⟩

private def cycleProfile (e : Expansion B G) {n : ℕ}
    (v : Fin n ↪ I) (edge : ∀ j, B.Adj (v j) (v (next j))) (j : Fin n) : Profile :=
  profile (e.kind (v j)) (entering e v edge j) (exiting e v edge j)

private theorem entering_ne_exiting (e : Expansion B G) {n : ℕ} (large : 3 ≤ n)
    (v : Fin n ↪ I) (edge : ∀ j, B.Adj (v j) (v (next j))) (j : Fin n) :
    entering e v edge j ≠ exiting e v edge j := by
  intro he
  exact prev_ne_next large j (v.injective (congrArg Subtype.val ((e.ports _).injective he)))

/-- Lift an exact port window along an embedded base circuit. -/
private theorem lift_window (e : Expansion B G) {n : ℕ} (large : 3 ≤ n)
    (v : Fin n ↪ I) (edge : ∀ j, B.Adj (v j) (v (next j))) (k : Fin 4)
    (lo : (∑ j : Fin n, low (cycleProfile e v edge j)) ≤ 2 ^ (k.val + 2))
    (hi : 2 ^ (k.val + 2) ≤ (∑ j : Fin n, size (e.kind (v j)))) :
    HasForbidden G := by
  let a := entering e v edge
  let b := exiting e v edge
  have different := entering_ne_exiting e large v edge
  let w (j : Fin n) := e.window (v j) (a j) (b j) (different j)
  have link (j : Fin n) : G.Adj (w j).exit (w (next j)).entry := by
    simpa only [w, Expansion.window, a, b, entering, exiting, prev_next] using
      e.link (v j) (v (next j)) (edge j)
  let js := List.ofFn (fun j : Fin n => j)
  have distinct : js.Nodup := List.nodup_ofFn.mpr fun _ _ h => h
  have nonempty : js ≠ [] := by
    intro he
    have h := congrArg List.length he
    simp [js] at h
    omega
  have enum : js.toFinset = Finset.univ := by
    ext j
    simp [js, List.mem_ofFn]
  have chain : js.IsChain (fun i j => G.Adj (w i).exit (w j).entry) := by
    apply List.isChain_ofFn.mpr
    intro j hj
    simpa only [next, dif_pos hj] using link (⟨j, by omega⟩ : Fin n)
  have closing : G.Adj (w (js.getLast nonempty)).exit (w (js.head nonempty)).entry := by
    simp only [js, List.getLast_ofFn, List.head_ofFn]
    have last : next (⟨n - 1, by omega⟩ : Fin n) = ⟨0, by omega⟩ := by
      apply Fin.ext
      rw [next_val, if_neg (by simp; omega)]
    simpa only [last] using link (⟨n - 1, by omega⟩ : Fin n)
  have upper : ∑ j : Fin n, (w j).hi = ∑ j : Fin n, size (e.kind (v j)) :=
    Finset.sum_congr rfl fun j _ => (profile_bounds (e.kind (v j)) (a j) (b j)).2
  have powLower : 3 ≤ 2 ^ (k.val + 2) :=
    (by decide : 3 ≤ 2 ^ 2).trans (Nat.pow_le_pow_right (by decide) (by omega))
  refine ⟨k, lift w js distinct nonempty (fun h => e.disjoint (v.injective.ne h))
    chain closing powLower ?_ ?_⟩
  · rw [enum]
    exact lo
  · rw [enum, upper]
    exact hi

private theorem lift_forced (e : Expansion B G) {n : ℕ} (large : 3 ≤ n)
    (v : Fin n ↪ I) (edge : ∀ j, B.Adj (v j) (v (next j)))
    (forced : Forced (List.ofFn (fun j => e.kind (v j)))) : HasForbidden G := by
  obtain ⟨k, lo, hi⟩ := forced
  simp only [List.map_ofFn, List.sum_ofFn, Function.comp_apply] at lo hi
  have lower : ∑ j : Fin n, low (cycleProfile e v edge j) ≤ ∑ j : Fin n, maxLow (e.kind (v j)) :=
    Finset.sum_le_sum fun j _ =>
      (profile_bounds (e.kind (v j)) (entering e v edge j) (exiting e v edge j)).1
  exact lift_window e large v edge k (lower.trans lo) hi

abbrev Edges (n : ℕ) := List (Fin n × Fin n)

def EdgeIn {n : ℕ} (edges : Edges n) (i j : Fin n) : Prop :=
  (i,j) ∈ edges ∨ (j,i) ∈ edges

instance {n : ℕ} (edges : Edges n) (i j : Fin n) : Decidable (EdgeIn edges i j) :=
  inferInstanceAs (Decidable (_ ∨ _))

/-- The listed edges need only be present; extra base edges are permitted. -/
def Realizes {n : ℕ} (B : SimpleGraph I) (v : Fin n ↪ I) (edges : Edges n) : Prop :=
  ∀ ⦃i j⦄, EdgeIn edges i j → B.Adj (v i) (v j)

def diamond : Edges 4 := [(0,1),(0,2),(2,1),(0,3),(3,1)]
def theta133 : Edges 6 := [(0,1),(0,2),(2,3),(3,1),(0,4),(4,5),(5,1)]
def k23 : Edges 5 := [(0,2),(2,1),(0,3),(3,1),(0,4),(4,1)]

/-- The cell kinds on an embedded circuit of an avoiding expansion cannot force a length. -/
theorem no_forced_circuit (e : Expansion B G) (avoid : ¬ HasForbidden G)
    {n m : ℕ} {v : Fin n ↪ I} {fig : Edges n} (h : Realizes B v fig)
    (row : Fin m → Fin n) (inj : Function.Injective row) (large : 3 ≤ m)
    (arcs : ∀ j, EdgeIn fig (row j) (row (next j))) :
    ¬ Forced (List.ofFn (fun j => e.kind (v (row j)))) := by
  intro forced
  let circuit : Fin m ↪ I := (⟨row,inj⟩ : Fin m ↪ Fin n).trans v
  exact avoid (lift_forced e large circuit (fun j => h (arcs j)) forced)

/-- Any diamond in a five-cell base forces a cycle of length 4, 8, 16 or 32
in the expansion. -/
theorem diamond_forces (e : Expansion B G) (v : Fin 4 ↪ I)
    (h : Realizes B v diamond) : HasForbidden G := by
  by_contra avoid
  let k (i : Fin 4) := e.kind (v i)
  have h1 : ¬ Forced [k 0,k 2,k 1] := by
    simpa only [List.ofFn_succ, List.ofFn_zero, Matrix.cons_val_zero, Matrix.cons_val_succ] using
      no_forced_circuit e avoid h ![0,2,1] (by decide) (by decide) (by decide)
  have h2 : ¬ Forced [k 0,k 3,k 1] := by
    simpa only [List.ofFn_succ, List.ofFn_zero, Matrix.cons_val_zero, Matrix.cons_val_succ] using
      no_forced_circuit e avoid h ![0,3,1] (by decide) (by decide) (by decide)
  have h3 : ¬ Forced [k 0,k 2,k 1,k 3] := by
    simpa only [List.ofFn_succ, List.ofFn_zero, Matrix.cons_val_zero, Matrix.cons_val_succ] using
      no_forced_circuit e avoid h ![0,2,1,3] (by decide) (by decide) (by decide)
  exact diamond_table _ _ _ _ ((triangle_table _ _ _).resolve_left h1)
    ((triangle_table _ _ _).resolve_left h2) ((square_table _ _ _ _).resolve_left h3)

/-- The theta with path lengths 1, 3 and 3 forces a forbidden cycle.
Its two squares constrain the orders and force a dyadic length in the outer hexagon. -/
theorem theta133_forces (e : Expansion B G) (v : Fin 6 ↪ I)
    (h : Realizes B v theta133) : HasForbidden G := by
  by_contra avoid
  let k (i : Fin 6) := e.kind (v i)
  have h1 : ¬ Forced [k 0,k 2,k 3,k 1] := by
    simpa only [List.ofFn_succ, List.ofFn_zero, Matrix.cons_val_zero, Matrix.cons_val_succ] using
      no_forced_circuit e avoid h ![0,2,3,1] (by decide) (by decide) (by decide)
  have h2 : ¬ Forced [k 0,k 4,k 5,k 1] := by
    simpa only [List.ofFn_succ, List.ofFn_zero, Matrix.cons_val_zero, Matrix.cons_val_succ] using
      no_forced_circuit e avoid h ![0,4,5,1] (by decide) (by decide) (by decide)
  have h3 : ¬ Forced [k 0,k 2,k 3,k 1,k 5,k 4] := by
    simpa only [List.ofFn_succ, List.ofFn_zero, Matrix.cons_val_zero, Matrix.cons_val_succ] using
      no_forced_circuit e avoid h ![0,2,3,1,5,4] (by decide) (by decide) (by decide)
  exact h3 (theta133_table _ _ _ _ _ _ ((square_table _ _ _ _).resolve_left h1)
    ((square_table _ _ _ _).resolve_left h2))

private theorem three_indices (a b c : Fin 3) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    a = 1 ∨ b = 1 ∨ c = 1 := by
  revert a b c
  decide +kernel

private theorem square_special_off (e : Expansion B G) (avoid : ¬ HasForbidden G)
    (v : Fin 4 ↪ I) (edge : ∀ j, B.Adj (v j) (v (next j)))
    (k0 : e.kind (v 0) = 3) (k1 : e.kind (v 1) = 1)
    (k2 : e.kind (v 2) = 0) (k3 : e.kind (v 3) = 1) :
    ¬ (entering e v edge 0 = 1 ∨ exiting e v edge 0 = 1) := by
  intro hit
  have small7 : ∀ a b : Fin 3, (a = 1 ∨ b = 1) → low (profile 3 a b) = 3 := by
    decide +kernel
  have small3 : ∀ a b : Fin 3, low (profile 1 a b) = 2 := by decide +kernel
  have small1 : ∀ a b : Fin 3, low (profile 0 a b) = 1 := by decide +kernel
  apply avoid (lift_window e (by decide) v edge 1 ?_ ?_)
  · rw [Fin.sum_univ_four]
    simp only [cycleProfile, k0, k1, k2, k3, small7 _ _ hit, small3, small1]
    decide
  · rw [Fin.sum_univ_four, k0, k1, k2, k3]
    decide

private theorem k23_bad_first (e : Expansion B G) (avoid : ¬ HasForbidden G)
    (v : Fin 5 ↪ I) (h : Realizes B v k23)
    (k0 : e.kind (v 0) = 3) (k1 : e.kind (v 1) = 0)
    (k2 : e.kind (v 2) = 1) (k3 : e.kind (v 3) = 1) (k4 : e.kind (v 4) = 1) : False := by
  let a : Fin 4 ↪ I := (⟨![0,2,1,3], by decide⟩ : Fin 4 ↪ Fin 5).trans v
  let b : Fin 4 ↪ I := (⟨![0,2,1,4], by decide⟩ : Fin 4 ↪ Fin 5).trans v
  let arcA (j : Fin 4) : B.Adj (a j) (a (next j)) :=
    h ((show ∀ q : Fin 4, EdgeIn k23 (![0,2,1,3] q) (![0,2,1,3] (next q)) by decide) j)
  let arcB (j : Fin 4) : B.Adj (b j) (b (next j)) :=
    h ((show ∀ q : Fin 4, EdgeIn k23 (![0,2,1,4] q) (![0,2,1,4] (next q)) by decide) j)
  let idx (j : Fin 5) (hj : EdgeIn k23 0 j) := e.ports (v 0) ⟨v j, h hj⟩
  let p2 := idx 2 (by decide)
  let p3 := idx 3 (by decide)
  let p4 := idx 4 (by decide)
  have offA := square_special_off e avoid a arcA k0 k2 k1 k3
  have offB := square_special_off e avoid b arcB k0 k2 k1 k4
  change ¬ (p3 = 1 ∨ p2 = 1) at offA
  change ¬ (p4 = 1 ∨ p2 = 1) at offB
  have idx_ne {i j : Fin 5} {hi : EdgeIn k23 0 i} {hj : EdgeIn k23 0 j} (ne : i ≠ j) :
      idx i hi ≠ idx j hj := by
    intro eq
    exact ne (v.injective (congrArg Subtype.val ((e.ports _).injective eq)))
  have p23 : p2 ≠ p3 := idx_ne (hi := by decide) (hj := by decide) (by decide)
  have p24 : p2 ≠ p4 := idx_ne (hi := by decide) (hj := by decide) (by decide)
  have p34 : p3 ≠ p4 := idx_ne (hi := by decide) (hj := by decide) (by decide)
  rcases three_indices p2 p3 p4 p23 p24 p34 with hit | hit | hit
  · exact offA (Or.inr hit)
  · exact offA (Or.inl hit)
  · exact offB (Or.inl hit)

def branchSwap : Fin 5 ≃ Fin 5 := Equiv.swap 0 1

theorem swap_realizes {v : Fin 5 ↪ I} (h : Realizes B v k23) :
    Realizes B (branchSwap.toEmbedding.trans v) k23 := by
  intro i j hij
  have swap_edge : ∀ a b, EdgeIn k23 a b → EdgeIn k23 (branchSwap a) (branchSwap b) := by
    decide +kernel
  exact h (swap_edge i j hij)

/-- In a forbidden-cycle-free expansion of a base containing a K₂,₃, the
branches of degree three carry one triangle and one singleton, and the
other three vertices each carry a singleton. -/
theorem k23_unique_pattern (e : Expansion B G) (avoid : ¬ HasForbidden G)
    (v : Fin 5 ↪ I) (h : Realizes B v k23) :
    ((e.kind (v 0) = 1 ∧ e.kind (v 1) = 0) ∨
      (e.kind (v 0) = 0 ∧ e.kind (v 1) = 1)) ∧
      e.kind (v 2) = 0 ∧ e.kind (v 3) = 0 ∧ e.kind (v 4) = 0 := by
  let k (i : Fin 5) := e.kind (v i)
  have h1 : ¬ Forced [k 0,k 2,k 1,k 3] := by
    simpa only [List.ofFn_succ, List.ofFn_zero, Matrix.cons_val_zero, Matrix.cons_val_succ] using
      no_forced_circuit e avoid h ![0,2,1,3] (by decide) (by decide) (by decide)
  have h2 : ¬ Forced [k 0,k 2,k 1,k 4] := by
    simpa only [List.ofFn_succ, List.ofFn_zero, Matrix.cons_val_zero, Matrix.cons_val_succ] using
      no_forced_circuit e avoid h ![0,2,1,4] (by decide) (by decide) (by decide)
  have h3 : ¬ Forced [k 0,k 3,k 1,k 4] := by
    simpa only [List.ofFn_succ, List.ofFn_zero, Matrix.cons_val_zero, Matrix.cons_val_succ] using
      no_forced_circuit e avoid h ![0,3,1,4] (by decide) (by decide) (by decide)
  rcases k23_table _ _ _ _ _ ((square_table _ _ _ _).resolve_left h1)
      ((square_table _ _ _ _).resolve_left h2) ((square_table _ _ _ _).resolve_left h3) with
    good | ⟨bad, t2, t3, t4⟩
  · exact good
  exfalso
  rcases bad with ⟨first, second⟩ | ⟨first, second⟩
  · exact k23_bad_first e avoid v h first second t2 t3 t4
  · exact k23_bad_first e avoid _ (swap_realizes h) second first t2 t3 t4

/-- The four distinct cyclically joined vertices of an avoiding expansion obey the square pattern. -/
theorem square_pattern_of_edges (e : Expansion B G) (avoid : ¬ HasForbidden G)
    (a b c d : I) (distinct : [a,b,c,d].Nodup)
    (ab : B.Adj a b) (bc : B.Adj b c) (cd : B.Adj c d) (da : B.Adj d a) :
    SquarePattern [e.kind a,e.kind b,e.kind c,e.kind d] := by
  let row : Fin 4 → I := ![a,b,c,d]
  have inj : Function.Injective row := by
    apply List.nodup_ofFn.mp
    simpa only [row, List.ofFn_succ, List.ofFn_zero, Matrix.cons_val_zero, Matrix.cons_val_succ]
      using distinct
  let circuit : Fin 4 ↪ I := ⟨row, inj⟩
  have link (j : Fin 4) : B.Adj (circuit j) (circuit (next j)) := by
    fin_cases j
    · exact ab
    · exact bc
    · exact cd
    · exact da
  apply (square_table _ _ _ _).resolve_left
  intro forced
  apply avoid (lift_forced e (by decide) circuit link ?_)
  simpa only [circuit, row, Function.Embedding.coeFn_mk, List.ofFn_succ, List.ofFn_zero,
    Matrix.cons_val_zero, Matrix.cons_val_succ] using forced

private theorem tip_indices :
    ∀ i : Fin 5, EdgeIn k23 0 i →
      EdgeIn k23 1 i ∧ i ≠ 0 ∧ i ≠ 1 ∧ (i = 2 ∨ i = 3 ∨ i = 4) := by
  decide +kernel

/-- An exterior vertex cannot meet two tips of the (K_{2,3}) in an avoiding
expansion. The two new squares impose incompatible kinds at that vertex. -/
theorem k23_no_shared_exterior (e : Expansion B G) (avoid : ¬ HasForbidden G)
    (v : Fin 5 ↪ I) (h : Realizes B v k23) {i j : Fin 5} {z : I}
    (bi : EdgeIn k23 0 i) (bj : EdgeIn k23 0 j) (different : i ≠ j)
    (outside : ∀ k, z ≠ v k) (iz : B.Adj (v i) z) (jz : B.Adj (v j) z) : False := by
  obtain ⟨ways,t2,t3,t4⟩ := k23_unique_pattern e avoid v h
  obtain ⟨ci, izero, ione, icase⟩ := tip_indices i bi
  obtain ⟨cj, jzero, jone, jcase⟩ := tip_indices j bj
  have ki : e.kind (v i) = 0 := by
    rcases icase with rfl | rfl | rfl
    · exact t2
    · exact t3
    · exact t4
  have kj : e.kind (v j) = 0 := by
    rcases jcase with rfl | rfl | rfl
    · exact t2
    · exact t3
    · exact t4
  have distinct (b : Fin 5) (hbi : b ≠ i) (hbj : b ≠ j) : [v b,v i,z,v j].Nodup := by
    simp [List.nodup_cons, v.injective.ne hbi, v.injective.ne hbj,
      v.injective.ne different, outside, (outside b).symm, (outside i).symm]
  have p0 := square_pattern_of_edges e avoid (v 0) (v i) z (v j)
    (distinct 0 izero.symm jzero.symm) (h bi) iz jz.symm (h bj).symm
  have p1 := square_pattern_of_edges e avoid (v 1) (v i) z (v j)
    (distinct 1 ione.symm jone.symm) (h ci) iz jz.symm (h cj).symm
  rw [ki,kj] at p0 p1
  have impossible :
      ∀ a b c : Kind, ((a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 1)) →
        SquarePattern [a,0,c,0] → SquarePattern [b,0,c,0] → False := by
    decide +kernel
  exact impossible _ _ _ ways p0 p1

#print axioms diamond_forces
#print axioms theta133_forces
#print axioms k23_unique_pattern
#print axioms k23_no_shared_exterior

end Erdos64ShortTheta
