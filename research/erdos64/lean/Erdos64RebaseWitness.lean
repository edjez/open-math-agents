import Erdos64Rebase
import Erdos64ChordPaths

/-! Hamiltonian relabeling witnesses for cached root masks. -/

namespace Erdos64SmallEnumeration.RebaseStream

open SimpleGraph

/-- The numbered path with its two final-vertex chords. -/
def seed (n i j : ℕ) : ℕ :=
  if h : 0 < n ∧ i < n ∧ j < n then
    let last : Fin n := ⟨n-1, by omega⟩
    addEdge (addEdge (initialMask n) last ⟨i,h.2.1⟩) last ⟨j,h.2.2⟩
  else initialMask n


private def decodeFrom {n : ℕ} (mask : ℕ) :
    ℕ → Fin n → ℕ → ℕ → Option (List (Fin n))
  | 0, v, _, _ => some [v]
  | fuel+1, v, used, code => do
    let row := rowMask mask v
    let available := (List.finRange n).filter fun w =>
      !(used.testBit w.val) && row.testBit w.val
    let w ← available[code % available.length]?
    let rest ← decodeFrom mask fuel w (used ||| 1 <<< w.val) (code / available.length)
    return v :: rest

private def checkPath (n mask i j : ℕ) (path : List (Fin n)) : Bool :=
  if h : 0 < n ∧ i < n ∧ j < n ∧ path.length = n then
    let label (k : Fin n) := path[k.val]'(h.2.2.2.symm ▸ k.isLt)
    let last : Fin n := ⟨n-1, by omega⟩
    decide path.Nodup && decide ((label ⟨0,h.1⟩).val = 0) &&
      decide (path.IsChain (graph n mask).Adj) &&
      edgeBit mask (label last) (label ⟨i,h.2.1⟩) &&
      edgeBit mask (label last) (label ⟨j,h.2.2.1⟩)
  else false

/-- The low two base-n digits select the cached root. The remaining code chooses successive
unvisited neighbors, ordered by vertex label, in the current graph. -/
def validCut (n mask payload : ℕ) (allowed : ℕ → ℕ → Bool) : Bool :=
  if h : 0 < n then
    let i := payload / n % n
    let j := payload % n
    allowed i j && match decodeFrom mask (n-1) ⟨0,h⟩ 1 (payload / n / n) with
    | none => false
    | some path => checkPath n mask i j path
  else false

private theorem checkPath_sound {n mask i j : ℕ} {path : List (Fin n)}
    (checked : ProgramCuts.Block n (seed n i j)) (ok : checkPath n mask i j path = true) :
    ProgramCuts.Block n mask := by
  unfold checkPath at ok
  split at ok
  next h =>
    let : NeZero n := ⟨by omega⟩
    let f (k : Fin n) := path[k.val]'(h.2.2.2.symm ▸ k.isLt)
    let last : Fin n := ⟨n-1, by omega⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨⟨⟨⟨unique, zero⟩, chain⟩, left⟩, right⟩ := ok
    have inj : Function.Injective f := by
      intro u v eq
      have e : (⟨u.val, h.2.2.2.symm ▸ u.isLt⟩ : Fin path.length) =
          ⟨v.val, h.2.2.2.symm ▸ v.isLt⟩ := List.nodup_iff_injective_get.mp unique eq
      exact Fin.ext (congrArg (fun k : Fin path.length => k.val) e)
    let p := Equiv.ofBijective f ⟨inj,Finite.surjective_of_injective inj⟩
    have fixed : p 0 = 0 := Fin.ext zero
    have mapped : (List.finRange n).map p = path := by
      apply List.ext_getElem
      · simp [h.2.2.2]
      · intro k hk hk'
        simp [p, f, Equiv.ofBijective]
    have initial : graph n (initialMask n) ≤ (graph n mask).comap p := by
      apply initialMask_le
      exact (List.isChain_map p).mp (mapped.symm ▸ chain)
    have src : 0 < n ∧ i < n ∧ j < n := ⟨h.1,h.2.1,h.2.2.1⟩
    have base := ChordPaths.initialMask_base n
    apply ProgramCuts.rebase p fixed _ _ _ checked
    · intro a b e
      rw [seed, dif_pos src] at e
      have li : ((graph n mask).comap p).Adj last ⟨i,h.2.1⟩ := left
      have lj : ((graph n mask).comap p).Adj last ⟨j,h.2.2.1⟩ := right
      exact addEdge_le (addEdge_le initial li) lj e
    · rw [seed, dif_pos src]
      exact base.imp fun _ _ e =>
        ChordPaths.graph_le_addEdge _ _ _ (ChordPaths.graph_le_addEdge _ _ _ e)
    · rw [seed, dif_pos src]
      exact addEdge_symmetric (addEdge_symmetric (initialMask_symmetric n) _ _) _ _
  next => cases ok

theorem validCut_sound {n mask payload : ℕ} {allowed : ℕ → ℕ → Bool}
    (previous : ∀ i j, allowed i j = true → ProgramCuts.Block n (seed n i j))
    (ok : validCut n mask payload allowed = true) : ProgramCuts.Block n mask := by
  unfold validCut at ok
  split at ok
  next h =>
    simp only [Bool.and_eq_true] at ok
    obtain ⟨allowed', result⟩ := ok
    split at result
    next => cases result
    next path _ => exact checkPath_sound (previous _ _ allowed') result
  next => cases ok

end Erdos64SmallEnumeration.RebaseStream
