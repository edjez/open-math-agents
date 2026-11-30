import Erdos64ChordPaths

/-! Recover the endpoints of all dyadic closures represented by short chord programs. -/
namespace Erdos64SmallEnumeration.ChordScorer

open SimpleGraph ChordPaths
variable {n : ℕ}

private def singleHit (root : Fin n) (used bits index : ℕ) : ℕ :=
  if index < n && root.val != index && (used &&& bits) == 0 then 1 <<< index else 0

private def atTarget (root last : Fin n) (used acc top : ℕ) : ℕ :=
  if top < acc then 0 else
    let d := top - acc
    let ones := (1 <<< (d+1)) - 1
    let high := singleHit root used (ones <<< last.val) (last.val+d)
    if last.val < d || d == 0 then high else
      let low := last.val - d
      high ||| singleHit root used (ones <<< low) low

private def scoreFrom (mask : ℕ) (root : Fin n) :
    Fin n → ℕ → ℕ → List (Fin n × Fin n) → ℕ
  | last, used, acc, [] =>
    atTarget root last used acc 3 ||| atTarget root last used acc 7 |||
      atTarget root last used acc 15
  | last, used, acc, (a,b) :: rest =>
    let bits := intervalBits last a
    if (used &&& bits) == 0 && edgeBit mask a b then
      scoreFrom mask root b (used ||| bits) (acc + intervalSize last a) rest else 0

private theorem single_sound {root w : Fin n} {used bits index : ℕ}
    (yes : (singleHit root used bits index).testBit w.val = true) :
    w.val = index ∧ root ≠ w ∧ (used &&& bits) == 0 := by
  unfold singleHit at yes
  split at yes
  next good =>
    simp only [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
      Nat.testBit_one_eq_true_iff_self_eq_zero] at yes
    have e : w.val = index := by omega
    simp only [Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, beq_iff_eq] at good ⊢
    exact ⟨e, fun h => good.1.2 ((congrArg Fin.val h).trans e), good.2⟩
  next => simp at yes

private theorem target_sound {root last w : Fin n} {used acc top : ℕ}
    (size : validSize (top+1) = true)
    (yes : (atTarget root last used acc top).testBit w.val = true) :
    root ≠ w ∧ (used &&& intervalBits last w) == 0 ∧ validSize (acc + intervalSize last w) := by
  unfold atTarget at yes
  split at yes
  next => simp at yes
  next enough =>
    dsimp only at yes
    have finish (h : w.val = last.val+(top-acc) ∨
          (top-acc ≤ last.val ∧ w.val = last.val-(top-acc)))
        (ne : root ≠ w)
        (bits : (used &&& (((1 <<< ((top-acc)+1))-1) <<< min last.val w.val)) == 0) :
        root ≠ w ∧ (used &&& intervalBits last w) == 0 ∧ validSize (acc + intervalSize last w) := by
      have len : intervalSize last w = (top-acc)+1 := by
        unfold intervalSize
        rcases h with hi | ⟨_,lo⟩ <;> omega
      refine ⟨ne, ?_, ?_⟩
      · simpa only [intervalBits,len,Nat.one_shiftLeft] using bits
      · rwa [len, show acc + (top - acc + 1) = top + 1 by omega]
    have high (h : (singleHit root used (((1 <<< (top-acc+1))-1) <<< last.val)
          (last.val+(top-acc))).testBit w.val = true) := by
      obtain ⟨eq,ne,bits⟩ := single_sound h
      exact finish (Or.inl eq) ne (by rwa [min_eq_left (by omega)])
    split at yes
    · exact high yes
    next both =>
      rw [Nat.testBit_or, Bool.or_eq_true] at yes
      rcases yes with hi | lo
      · exact high hi
      · obtain ⟨eq,ne,bits⟩ := single_sound lo
        simp only [Bool.or_eq_true,decide_eq_true_eq,beq_iff_eq,not_or] at both
        exact finish (Or.inr ⟨by omega,eq⟩) ne (by rwa [min_eq_right (by omega),eq])

private theorem score_sound (mask : ℕ) (root w : Fin n) (codes : List (Fin n × Fin n))
    (last : Fin n) (used acc : ℕ)
    (yes : (scoreFrom mask root last used acc codes).testBit w.val = true) :
    root ≠ w ∧ checkFrom mask w last used acc codes = true := by
  induction codes generalizing last used acc with
  | nil =>
    simp only [scoreFrom, Nat.testBit_or, Bool.or_eq_true] at yes
    obtain ⟨ne,h,sz⟩ := yes.elim
      (fun t => t.elim (fun h => target_sound (top := 3) (by decide) h)
        (fun h => target_sound (top := 7) (by decide) h))
      (fun h => target_sound (top := 15) (by decide) h)
    exact ⟨ne, by simp [checkFrom, h, sz]⟩
  | cons ab rest ih =>
    obtain ⟨a,b⟩ := ab
    simp only [scoreFrom] at yes
    split at yes
    next good =>
      obtain ⟨ne,h⟩ := ih _ _ _ yes
      simp only [Bool.and_eq_true] at good
      exact ⟨ne, by simp [checkFrom, good.1, good.2, h]⟩
    next => simp at yes

private def highestMatrixBit (bits : ℕ) : ℕ :=
  [256,128,64,32,16,8,4,2,1].foldl (fun offset step =>
    if bits >>> (offset+step) == 0 then offset else offset+step) 0

private def bitPairs (n : ℕ) : ℕ → ℕ → List (Fin n × Fin n)
  | 0, _ => []
  | fuel+1, bits =>
    if bits == 0 then [] else
      let i := highestMatrixBit bits
      let a := i / n
      let b := i % n
      let rest := bitPairs n fuel (bits ^^^ (1 <<< i))
      if ha : a < n then if hb : b < n then (⟨a,ha⟩, ⟨b,hb⟩) :: rest else rest else rest

private def unpack (dictionary : Array (Fin n × Fin n)) (radix : ℕ) :
    ℕ → ℕ → List (Fin n × Fin n) → List (List (Fin n × Fin n))
  | 0, _, reversed => [reversed.reverse]
  | fuel+1, value, reversed =>
    if value == 0 then [reversed.reverse] else
      let digit := value % radix
      let next := value / radix
      if digit == 0 then reversed.reverse :: unpack dictionary radix fuel next [] else
        match dictionary[digit-1]? with
        | some e => unpack dictionary radix fuel next (e :: reversed)
        | none => []

private def collectCodes (mask : ℕ) (root : Fin n) (hits : ℕ) (codes : List (List (Fin n × Fin n))) : ℕ :=
  codes.foldl (fun found code => found ||| scoreFrom mask root root 0 0 code) hits

private def Safe (mask : ℕ) (root : Fin n) (hits : ℕ) : Prop :=
  ∀ w : Fin n, hits.testBit w.val = true → HasForbidden (graph n (addEdge mask root w))

private theorem collectCodes_safe (mask : ℕ) (root : Fin n)
    (base : (List.finRange n).IsChain (graph n mask).Adj)
    (hits : ℕ) (safe : Safe mask root hits) (codes : List (List (Fin n × Fin n))) :
    Safe mask root (collectCodes mask root hits codes) := by
  induction codes generalizing hits with
  | nil => exact safe
  | cons c cs ih =>
    apply ih
    intro w h
    rw [Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with old | fresh
    · exact safe w old
    · obtain ⟨ne,yes⟩ := score_sound mask root w c root 0 0 fresh
      exact check_sound mask (chords := c) base (by simp [check,ne,yes])

private def explore (mask : ℕ) (root : Fin n) (dictionary : List (Fin n × Fin n)) :
    ℕ → Fin n → ℕ → ℕ → ℕ
  | 0, last, used, acc =>
    if acc > 15 || used.testBit last.val then 0 else scoreFrom mask root last used acc []
  | fuel+1, last, used, acc =>
    if acc > 15 || used.testBit last.val then 0 else
      dictionary.foldl (fun hits edge =>
        let bits := intervalBits last edge.1
        if (used &&& bits) != 0 || !edgeBit mask edge.1 edge.2 then hits else
          hits ||| explore mask root dictionary fuel edge.2 (used ||| bits)
            (acc + intervalSize last edge.1)) (scoreFrom mask root last used acc [])

private theorem fold_property {α : Type} {P : ℕ → Prop} (f : ℕ → α → ℕ) (xs : List α)
    (preserve : ∀ a x, P a → P (f a x)) (init : ℕ) (h : P init) : P (xs.foldl f init) := by
  induction xs generalizing init with
  | nil => exact h
  | cons x rest ih => exact ih _ (preserve _ x h)

private theorem explore_sound (mask : ℕ) (root : Fin n) (dictionary : List (Fin n × Fin n))
    (fuel : ℕ) (last : Fin n) (used acc : ℕ) :
    ∀ w : Fin n, (explore mask root dictionary fuel last used acc).testBit w.val = true →
      ∃ c, root ≠ w ∧ checkFrom mask w last used acc c = true := by
  induction fuel generalizing last used acc with
  | zero =>
    intro w yes
    simp only [explore] at yes
    split at yes
    · simp at yes
    · exact ⟨[], score_sound mask root w [] last used acc yes⟩
  | succ fuel ih =>
    simp only [explore]
    split
    · intro w; simp
    · refine fold_property (P := fun hits => ∀ w : Fin n, hits.testBit w.val = true →
          ∃ c, root ≠ w ∧ checkFrom mask w last used acc c = true) _ dictionary ?_ _ ?_
      · intro hits ab good w yes
        split at yes
        · exact good w yes
        next viable =>
          rw [Nat.testBit_or, Bool.or_eq_true] at yes
          rcases yes with old | new
          · exact good w old
          · obtain ⟨c,ne,valid⟩ := ih _ _ _ w new
            simp only [Bool.or_eq_true, bne_iff_ne, Bool.not_eq_true', not_or, not_not,
              Bool.not_eq_false] at viable
            exact ⟨ab::c, ne, by simp [checkFrom,viable.1,viable.2,valid]⟩
      · intro w yes
        exact ⟨[], score_sound mask root w [] last used acc yes⟩

private def cheapHits (n cheap mask : ℕ) (u : Fin n) (chords : List (Fin n × Fin n)) : ℕ :=
  explore mask u chords cheap u 0 0

private theorem cheapHits_safe {cheap mask : ℕ} {u : Fin n} (chords : List (Fin n × Fin n))
    (base : (List.finRange n).IsChain (graph n mask).Adj) :
    Safe mask u (cheapHits n cheap mask u chords) := by
  intro w hw
  obtain ⟨c,ne,checkOK⟩ := explore_sound mask u chords cheap u 0 0 w hw
  exact check_sound mask (chords := c) base (by simp [check,ne,checkOK])

def collect (n cheap mask : ℕ) (u : Fin n) (program : ℕ) : ℕ :=
  let chords := bitPairs n (n*n) (mask ^^^ initialMask n)
  let extra := unpack chords.toArray (max 2 (chords.length+1)) (n*n+1) program []
  collectCodes mask u (cheapHits n cheap mask u chords) extra

theorem collect_sound {cheap mask program : ℕ} {u v : Fin n}
    (base : (List.finRange n).IsChain (graph n mask).Adj)
    (h : (collect n cheap mask u program).testBit v.val = true) :
    HasForbidden (graph n (addEdge mask u v)) := by
  unfold collect at h
  exact collectCodes_safe mask u base _ (cheapHits_safe _ base) _ v h

def pruner (n cheap : ℕ) : ProgramPruner n where
  collect := collect n cheap
  sound := collect_sound
  pair := witnessPruner closingPath

def readNode : List ℕ → Option (ℕ × ℕ × List ℕ)
  | [] => none
  | token :: tail => some (token % 32, token / 32, tail)

private def smallerEndFirst (p : List (Fin n)) : List (Fin n) :=
  match p.head?, p.getLast? with
  | some a, some b => if a.val ≤ b.val then p else p.reverse
  | _, _ => p

private def rotate : ℕ → ℕ → List (Fin n) → List (Fin n)
  | 0, _, p => p
  | fuel+1, code, p =>
    if code == 0 then p else
      let radix := 2*n+1
      let instr := code % radix - 1
      let path := if instr < n then p else p.reverse
      let i := instr % n
      let rotated := smallerEndFirst ((path.take i).reverse ++ path.drop i)
      rotate fuel (code / radix) rotated

def endpointFromCode (n : ℕ) (_mask code : ℕ) : Option (List (Fin n)) :=
  let moves := code / 2
  let path := rotate (n*n+1) moves (List.finRange n)
  some (if code % 2 == 0 then path else path.reverse)

end Erdos64SmallEnumeration.ChordScorer
