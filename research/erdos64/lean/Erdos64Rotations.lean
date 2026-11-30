import Erdos64SmallEnumeration

/-! Certified Pósa endpoint programs with one pivot-edge test per rotation. -/

namespace Erdos64SmallEnumeration.Rotations

variable {n : ℕ}

/-- One bit per previously visited vertex. -/
def fresh (seen : ℕ) : List (Fin n) → Bool
  | [] => true
  | a :: tail => !seen.testBit a.val && fresh (seen ||| (1 <<< a.val)) tail

private theorem singleBit (i j : ℕ) : ((1 : ℕ) <<< i).testBit j = (i == j) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
    Nat.testBit_one_eq_true_iff_self_eq_zero, beq_iff_eq]
  omega

theorem fresh_iff (seen : ℕ) (p : List (Fin n)) :
    fresh seen p = true ↔ p.Nodup ∧ ∀ x ∈ p, seen.testBit x.val = false := by
  induction p generalizing seen with
  | nil => simp [fresh]
  | cons a tail ih =>
    simp only [fresh, Bool.and_eq_true, Bool.not_eq_true', ih, Nat.testBit_or,
      Bool.or_eq_false_iff, singleBit, beq_eq_false_iff_ne, List.nodup_cons,
      List.mem_cons, forall_eq_or_imp]
    constructor
    · rintro ⟨ha, ht, good⟩
      exact ⟨⟨fun mem => (good a mem).2 rfl, ht⟩, ha, fun x hx => (good x hx).1⟩
    · rintro ⟨⟨absent, ht⟩, ha, good⟩
      exact ⟨ha, ht, fun x hx => ⟨good x hx, fun h => absent ((Fin.ext h).symm ▸ hx)⟩⟩

def orient (p : List (Fin n)) : List (Fin n) :=
  match p.head?, p.getLast? with
  | some a, some b => if a.val ≤ b.val then p else p.reverse
  | _, _ => p

def turn (mask i : ℕ) (p : List (Fin n)) : Option (List (Fin n)) :=
  match p.take i, p.drop i with
  | a :: pre, b :: post =>
    if edgeBit mask a b then some (orient ((a :: pre).reverse ++ b :: post)) else none
  | _, _ => none

def run (mask : ℕ) : ℕ → ℕ → List (Fin n) → Option (List (Fin n))
  | 0, _, p => some p
  | fuel+1, code, p =>
    if code == 0 then some p else do
      let radix := 2*n + 1
      let digit := code % radix - 1
      let q ← turn mask (digit % n) (if digit < n then p else p.reverse)
      run mask fuel (code / radix) q

/-- Same base-(2n+1) instructions and final orientation bit as the producer. -/
def endpoint (n mask code : ℕ) : Option (Fin n) := do
  let p ← run mask (n*n+1) (code / 2) (List.finRange n)
  if code % 2 == 0 then p.head? else p.getLast?

private def Spanning (mask : ℕ) (p : List (Fin n)) :=
  p.Perm (List.finRange n) ∧ p.IsChain (graph n mask).Adj

private theorem reverse_chain {mask : ℕ} {p : List (Fin n)}
    (h : p.IsChain (graph n mask).Adj) : p.reverse.IsChain (graph n mask).Adj :=
  List.isChain_reverse.mpr (h.imp fun _ _ e => e.symm)

private theorem reverse_spanning {mask : ℕ} {p : List (Fin n)} (h : Spanning mask p) :
    Spanning mask p.reverse :=
  ⟨(List.reverse_perm _).trans h.1, reverse_chain h.2⟩

private theorem orient_spanning {mask : ℕ} {p : List (Fin n)} (h : Spanning mask p) :
    Spanning mask (orient p) := by
  unfold orient
  split
  · split <;> first | exact h | exact reverse_spanning h
  · exact h

private theorem turn_spanning {mask i : ℕ} {p q : List (Fin n)} (h : Spanning mask p)
    (done : turn mask i p = some q) : Spanning mask q := by
  have cut := List.take_append_drop i p
  cases hp : p.take i with
  | nil => simp [turn, hp] at done
  | cons a xs =>
    cases hs : p.drop i with
    | nil => simp [turn, hp, hs] at done
    | cons b ys =>
      rw [hp, hs] at cut
      simp only [turn, hp, hs] at done
      split at done
      next edge =>
        cases done
        apply orient_spanning
        have chain := h.2
        rw [← cut] at chain
        refine ⟨?_, (reverse_chain chain.left_of_append).append chain.right_of_append ?_⟩
        · exact ((List.reverse_perm (a :: xs)).append_right (b :: ys)).trans (cut ▸ h.1)
        · simp only [List.getLast?_reverse, List.head?_cons, Option.mem_some_iff]
          rintro _ rfl _ rfl
          exact edge
      next => cases done

private theorem run_spanning {mask : ℕ} (fuel code : ℕ) {p q : List (Fin n)}
    (h : Spanning mask p) (done : run mask fuel code p = some q) : Spanning mask q := by
  induction fuel generalizing code p q with
  | zero => cases done; exact h
  | succ fuel ih =>
    simp only [run] at done
    split at done
    next => cases done; exact h
    next =>
      let digit := code % (2*n+1) - 1
      let path := if digit < n then p else p.reverse
      cases step : turn mask (digit % n) path with
      | none => simp [digit, path] at step; simp [step] at done
      | some v =>
        have before : Spanning mask path := by
          dsimp only [path]; split <;> first | exact h | exact reverse_spanning h
        have after := turn_spanning before step
        dsimp only [digit, path] at step
        simp only [step] at done
        exact ih _ after done

private theorem head_endpoint {p : List (Fin n)} {u : Fin n} {mask : ℕ}
    (h : Spanning mask p) (head : p.head? = some u) : HasEndpoint (graph n mask) u := by
  obtain ⟨tail, rfl⟩ := List.head?_eq_some_iff.mp head
  exact ⟨tail, h.1.nodup_iff.mpr (List.nodup_finRange n),
    h.1.length_eq.trans List.length_finRange, h.2⟩

theorem endpoint_sound {mask code : ℕ} {u : Fin n}
    (base : (List.finRange n).IsChain (graph n mask).Adj)
    (done : endpoint n mask code = some u) : HasEndpoint (graph n mask) u := by
  have baseGood : Spanning mask (List.finRange n) := ⟨.refl _, base⟩
  unfold endpoint at done
  cases route : run mask (n*n+1) (code / 2) (List.finRange n) with
  | none => simp [route] at done
  | some p =>
    simp only [route] at done
    have good := run_spanning _ _ baseGood route
    split at done
    · exact head_endpoint good done
    · exact head_endpoint (reverse_spanning good) (List.head?_reverse.trans done)

/-- Direct validation for use as the endpoint field of a program checker. -/
def oracle (n : ℕ) : EndpointOracle n where
  get := endpoint n
  sound := endpoint_sound

end Erdos64SmallEnumeration.Rotations
