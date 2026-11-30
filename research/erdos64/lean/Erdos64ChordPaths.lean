import Erdos64SmallEnumeration
import Mathlib.Data.List.ChainOfFn

/-! Verification of simple paths described by intervals of an ordered path
and a list of directed chords between them. -/

namespace Erdos64SmallEnumeration.ChordPaths

open SimpleGraph

variable {n : ℕ}

def intervalSize (a b : Fin n) : ℕ :=
  max a.val b.val - min a.val b.val + 1

def intervalBits (a b : Fin n) : ℕ :=
  (2 ^ intervalSize a b - 1) <<< min a.val b.val

theorem intervalBits_testBit (a b x : Fin n) :
    (intervalBits a b).testBit x.val = true ↔
      min a.val b.val ≤ x.val ∧ x.val ≤ max a.val b.val := by
  simp only [intervalBits, intervalSize, Nat.testBit_shiftLeft, Nat.testBit_two_pow_sub_one,
    Bool.and_eq_true, decide_eq_true_eq]
  have h : min a.val b.val ≤ max a.val b.val :=
    (min_le_left _ _).trans (le_max_left _ _)
  omega

private def ascending (a b : Fin n) (h : a.val ≤ b.val) : List (Fin n) :=
  List.ofFn (fun i : Fin (b.val - a.val + 1) =>
    ⟨a.val + i.val, by have h' := b.isLt; have hi := i.isLt; omega⟩)

private theorem ascending_head (a b : Fin n) (h : a.val ≤ b.val) :
    (ascending a b h).head? = some a := by
  rw [List.head?_eq_getElem?]
  simp [ascending]

private theorem ascending_last (a b : Fin n) (h : a.val ≤ b.val) :
    (ascending a b h).getLast? = some b := by
  rw [List.getLast?_eq_getElem?]
  simp only [ascending, List.length_ofFn, Nat.add_sub_cancel, List.getElem?_ofFn]
  split
  · congr 1
    apply Fin.ext
    simp [Nat.add_sub_of_le h]
  · omega

private theorem ascending_nodup (a b : Fin n) (h : a.val ≤ b.val) :
    (ascending a b h).Nodup := by
  apply List.nodup_ofFn_ofInjective
  intro i j eq
  apply Fin.ext
  have same := congrArg Fin.val eq
  simp only at same
  omega

private theorem ascending_between {a b x : Fin n} {h : a.val ≤ b.val}
    (mem : x ∈ ascending a b h) : a.val ≤ x.val ∧ x.val ≤ b.val := by
  obtain ⟨i, hi⟩ := List.mem_ofFn.mp mem
  have bound := i.isLt
  rw [← hi]
  simp only
  omega

private theorem base_edge {Q : SimpleGraph (Fin n)}
    (base : (List.finRange n).IsChain Q.Adj) (a b : Fin n) (h : a.val + 1 = b.val) :
    Q.Adj a b := by
  have hb := b.isLt
  have edge := (List.isChain_iff_getElem.mp base) a.val (by simpa using (show a.val + 1 < n by omega))
  have first : (List.finRange n)[a.val]'(by simp) = a := by
    apply Fin.ext
    simp
  have second : (List.finRange n)[a.val + 1]'(by simp; omega) = b := by
    apply Fin.ext
    simpa using h
  rwa [first, second] at edge

private theorem ascending_chain {Q : SimpleGraph (Fin n)}
    (base : (List.finRange n).IsChain Q.Adj) (a b : Fin n) (h : a.val ≤ b.val) :
    (ascending a b h).IsChain Q.Adj := by
  unfold ascending
  apply List.isChain_ofFn.mpr
  intro i hi
  apply base_edge base
  simp only
  omega

private def straight (a b : Fin n) : List (Fin n) :=
  if h : a.val ≤ b.val then ascending a b h
  else (ascending b a (by omega)).reverse

private theorem straight_head (a b : Fin n) : (straight a b).head? = some a := by
  unfold straight
  split
  · exact ascending_head _ _ _
  · rw [List.head?_reverse, ascending_last]

private theorem straight_last (a b : Fin n) : (straight a b).getLast? = some b := by
  unfold straight
  split
  · exact ascending_last _ _ _
  · rw [List.getLast?_reverse, ascending_head]

private theorem straight_nodup (a b : Fin n) : (straight a b).Nodup := by
  unfold straight
  split
  · exact ascending_nodup _ _ _
  · exact List.nodup_reverse.mpr (ascending_nodup _ _ _)

private theorem straight_length (a b : Fin n) : (straight a b).length = intervalSize a b := by
  unfold straight intervalSize
  split
  · next h => simp [ascending, max_eq_right h, min_eq_left h]
  · next h =>
    have h' : b.val ≤ a.val := by omega
    simp [ascending, max_eq_left h', min_eq_right h']

private theorem straight_mem_bit {a b v : Fin n} (mem : v ∈ straight a b) :
    (intervalBits a b).testBit v.val = true := by
  apply (intervalBits_testBit _ _ _).mpr
  unfold straight at mem
  split at mem
  · next h => simpa [min_eq_left h, max_eq_right h] using ascending_between mem
  · next h =>
    have h' : b.val ≤ a.val := by omega
    simpa [min_eq_right h', max_eq_left h'] using ascending_between (List.mem_reverse.mp mem)

private theorem straight_chain {Q : SimpleGraph (Fin n)}
    (base : (List.finRange n).IsChain Q.Adj) (a b : Fin n) :
    (straight a b).IsChain Q.Adj := by
  unfold straight
  split
  · exact ascending_chain base _ _ _
  · exact List.isChain_reverse.mpr ((ascending_chain base _ _ _).imp (fun _ _ h => h.symm))

def validSize (l : ℕ) : Bool := l == 4 || l == 8 || l == 16

def checkFrom (mask : ℕ) (finish : Fin n) :
    Fin n → ℕ → ℕ → List (Fin n × Fin n) → Bool
  | start, used, accumulated, [] =>
    (used &&& intervalBits start finish) == 0 &&
      validSize (accumulated + intervalSize start finish)
  | start, used, accumulated, (a, b) :: tail =>
    let bits := intervalBits start a
    (used &&& bits) == 0 && edgeBit mask a b &&
      checkFrom mask finish b (used ||| bits) (accumulated + intervalSize start a) tail

/-- Check a simple path encoded by its directed chords. Walking within an
interval uses the edges of the ordered path. -/
def check (mask : ℕ) (start finish : Fin n) (chords : List (Fin n × Fin n)) : Bool :=
  (start != finish) && checkFrom mask finish start 0 0 chords

private structure Realized (Q : SimpleGraph (Fin n)) (start finish : Fin n)
    (used accumulated : ℕ) where
  path : List (Fin n)
  head : path.head? = some start
  last : path.getLast? = some finish
  nodup : path.Nodup
  chain : path.IsChain Q.Adj
  size : validSize (accumulated + path.length) = true
  fresh : ∀ v ∈ path, used.testBit v.val = false

private theorem clear_bit {used bits : ℕ} (none : (used &&& bits) = 0) {v : Fin n}
    (mem : bits.testBit v.val = true) : used.testBit v.val = false := by
  have h := congrArg (fun m : ℕ => m.testBit v.val) none
  simpa [mem] using h

private theorem checkFrom_sound (mask : ℕ) (finish : Fin n)
    (base : (List.finRange n).IsChain (graph n mask).Adj)
    (chords : List (Fin n × Fin n)) (start : Fin n) (used accumulated : ℕ)
    (yes : checkFrom mask finish start used accumulated chords = true) :
    Nonempty (Realized (graph n mask) start finish used accumulated) := by
  induction chords generalizing start used accumulated with
  | nil =>
    simp only [checkFrom, Bool.and_eq_true, beq_iff_eq] at yes
    refine ⟨⟨straight start finish, straight_head _ _, straight_last _ _, straight_nodup _ _,
      straight_chain base _ _, ?_, fun v hv => clear_bit yes.1 (straight_mem_bit hv)⟩⟩
    simpa only [straight_length] using yes.2
  | cons chord tail ih =>
    obtain ⟨a, b⟩ := chord
    simp only [checkFrom, Bool.and_eq_true, beq_iff_eq] at yes
    obtain ⟨⟨clear, edge⟩, yes⟩ := yes
    obtain ⟨rest⟩ := ih b _ _ yes
    have prior (v : Fin n) (mem : v ∈ rest.path) :
        used.testBit v.val = false ∧ (intervalBits start a).testBit v.val = false := by
      simpa only [Nat.testBit_or, Bool.or_eq_false_iff] using rest.fresh v mem
    refine ⟨⟨straight start a ++ rest.path, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    · simp [List.head?_append, straight_head]
    · simp [List.getLast?_append, rest.last]
    · refine List.nodup_append.mpr ⟨straight_nodup _ _, rest.nodup, ?_⟩
      intro v hleft w hright same
      subst w
      have h := straight_mem_bit hleft
      rw [(prior v hright).2] at h
      cases h
    · apply List.IsChain.append (straight_chain base _ _) rest.chain
      intro x hx y hy
      simp only [straight_last, rest.head, Option.mem_some_iff] at hx hy
      subst x
      subst y
      exact edge
    · simpa only [List.length_append, straight_length, Nat.add_assoc] using rest.size
    · intro v hmem
      rcases List.mem_append.mp hmem with h | h
      · exact clear_bit clear (straight_mem_bit h)
      · exact (prior v h).1

theorem graph_le_addEdge (mask : ℕ) (start finish : Fin n) :
    graph n mask ≤ graph n (addEdge mask start finish) := by
  intro u v h
  change edgeBit mask u v = true at h
  change edgeBit (addEdge mask start finish) u v = true
  simp only [edgeBit, addEdge, Nat.testBit_or, Bool.and_eq_true, Bool.or_eq_true] at h ⊢
  tauto

theorem addEdge_adj (mask : ℕ) {start finish : Fin n} (different : start ≠ finish) :
    (graph n (addEdge mask start finish)).Adj start finish := by
  change edgeBit (addEdge mask start finish) start finish = true
  simp [edgeBit, addEdge, different, Nat.testBit_shiftLeft]

theorem initialMask_base (n : ℕ) : (List.finRange n).IsChain (graph n (initialMask n)).Adj := by
  let push (mask : ℕ) (i : Fin n) : ℕ :=
    if h : i.val + 1 < n then addEdge mask i ⟨i.val + 1, h⟩ else mask
  have push_mono (mask : ℕ) (i : Fin n) : graph n mask ≤ graph n (push mask i) := by
    unfold push
    split
    · exact graph_le_addEdge _ _ _
    · exact le_rfl
  have fold_mono (labels : List (Fin n)) (mask : ℕ) :
      graph n mask ≤ graph n (labels.foldl push mask) := by
    induction labels generalizing mask with
    | nil => exact le_rfl
    | cons a tail ih => exact (push_mono mask a).trans (ih _)
  have edge_in_fold (labels : List (Fin n)) (mask : ℕ)
      (i : Fin n) (next : i.val + 1 < n) (mem : i ∈ labels) :
      (graph n (labels.foldl push mask)).Adj i ⟨i.val + 1, next⟩ := by
    induction labels generalizing mask with
    | nil => simp at mem
    | cons a tail ih =>
      rcases List.mem_cons.mp mem with rfl | hm
      · apply fold_mono tail (push mask i)
        have hne : i ≠ (⟨i.val + 1, next⟩ : Fin n) := by
          intro h
          have bad := congrArg Fin.val h
          simp only at bad
          omega
        simpa only [push, dif_pos next] using addEdge_adj mask hne
      · exact ih (push mask a) hm
  apply List.isChain_iff_getElem.mpr
  intro i next
  have hi : i + 1 < n := by simpa using next
  have forward := edge_in_fold (List.finRange n) 0 ⟨i, Nat.lt_of_succ_lt hi⟩ hi (by simp)
  have first : (List.finRange n)[i] = (⟨i, Nat.lt_of_succ_lt hi⟩ : Fin n) := by
    apply Fin.ext
    simp
  have second : (List.finRange n)[i+1] = (⟨i+1, hi⟩ : Fin n) := by
    apply Fin.ext
    simp
  simpa only [first, second, initialMask, push] using forward

theorem base_addEdge {mask : ℕ} {start finish : Fin n}
    (base : (List.finRange n).IsChain (graph n mask).Adj) :
    (List.finRange n).IsChain (graph n (addEdge mask start finish)).Adj :=
  base.imp (fun _ _ h => graph_le_addEdge mask start finish h)

private theorem closed_cycle_bits (mask : ℕ) {path : List (Fin n)} {start finish : Fin n}
    (head : path.head? = some start) (last : path.getLast? = some finish)
    (nodup : path.Nodup) (chain : path.IsChain (graph n mask).Adj)
    (len : validSize path.length = true) (closing : (graph n mask).Adj finish start) :
    cycleBits mask path = true := by
  simp only [validSize, Bool.or_eq_true, beq_iff_eq] at len
  have length : path.length = 4 ∨ path.length = 8 ∨ path.length = 16 := by
    tauto
  have pos : 0 < path.length := by rcases length with h | h | h <;> omega
  unfold cycleBits
  rw [dif_pos pos]
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_finRange,
    forall_true_left]
  refine ⟨⟨length, nodup⟩, fun i => ?_⟩
  change (graph n mask).Adj (path.get i)
    (path.get ⟨(i.val + 1) % path.length, Nat.mod_lt _ pos⟩)
  by_cases next : i.val + 1 < path.length
  · simpa only [List.get_eq_getElem, Nat.mod_eq_of_lt next] using
      (List.isChain_iff_getElem.mp chain i.val next)
  · have wrap : (i.val + 1) % path.length = 0 := by
      have h : i.val + 1 = path.length := by have hi := i.isLt; omega
      simp [h]
    have head' : path[0] = start := by
      rw [List.head?_eq_getElem?, List.getElem?_eq_getElem pos] at head
      exact Option.some.inj head
    have last' : path[i.val] = finish := by
      have h : i.val = path.length - 1 := by have hi := i.isLt; omega
      rw [List.getLast?_eq_getElem?, ← h, List.getElem?_eq_getElem i.isLt] at last
      exact Option.some.inj last
    simpa only [List.get_eq_getElem, wrap, head', last'] using closing

theorem check_sound (mask : ℕ) {start finish : Fin n} {chords : List (Fin n × Fin n)}
    (base : (List.finRange n).IsChain (graph n mask).Adj)
    (yes : check mask start finish chords = true) :
    HasForbidden (graph n (addEdge mask start finish)) := by
  simp only [check, Bool.and_eq_true, bne_iff_ne] at yes
  obtain ⟨path⟩ := checkFrom_sound mask finish base chords start 0 0 yes.2
  have chain := path.chain.imp (fun _ _ h => graph_le_addEdge mask start finish h)
  have len : validSize path.path.length = true := by simpa using path.size
  exact cycleBits_sound <| closed_cycle_bits (addEdge mask start finish)
    path.head path.last path.nodup chain len (addEdge_adj mask yes.1).symm

end Erdos64SmallEnumeration.ChordPaths
