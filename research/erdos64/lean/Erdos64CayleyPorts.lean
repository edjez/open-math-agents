import Mathlib

/-! Counting unused port choices on all left translates of a word in a finite group. -/
namespace Erdos64CayleyPorts
open Finset
variable {G : Type*} [Group G] [Fintype G] {k : ℕ}

def population (mark : G → Fin 3) (j : Fin 3) : ℕ :=
  ∑ g, if mark g = j then 1 else 0

def frequency (omitted : Fin k → Fin 3) (j : Fin 3) : ℕ :=
  ∑ i, if omitted i = j then 1 else 0

def hits (mark : G → Fin 3) (vertices : Fin k → G) (omitted : Fin k → Fin 3) (g : G) : ℕ :=
  ∑ i, if mark (g * vertices i) = omitted i then 1 else 0

omit [Group G] in
theorem population_sum (mark : G → Fin 3) : (∑ j, population mark j) = Fintype.card G := by
  simp only [population]
  rw [sum_comm]
  simp

theorem translate_sum (mark : G → Fin 3) (vertices : Fin k → G) (omitted : Fin k → Fin 3) :
    (∑ g, hits mark vertices omitted g) = ∑ j, frequency omitted j * population mark j := by
  simp only [hits]
  rw [sum_comm]
  calc
    _ = ∑ i, population mark (omitted i) := by
      apply sum_congr rfl
      intro i _
      exact Function.Bijective.sum_comp (Group.mulRight_bijective (vertices i))
        (fun g => if mark g = omitted i then (1 : ℕ) else 0)
    _ = _ := by
      simp only [frequency, sum_mul, ite_mul, one_mul, zero_mul]
      rw [sum_comm]
      simp

/-- The orbit patterns (4,4,6) and (6,6,2) force some translate to have at most
four marks pointing outside the cycle, for every independent choice of marks. -/
theorem two_cycles (mark : G → Fin 3) (verticesA verticesB : Fin 14 → G)
    (portsA portsB : Fin 14 → Fin 3)
    (ha : frequency portsA = ![4,4,6]) (hb : frequency portsB = ![6,6,2]) :
    (∃ g, hits mark verticesA portsA g ≤ 4) ∨ (∃ g, hits mark verticesB portsB g ≤ 4) := by
  by_contra! bad
  have bound (vs : Fin 14 → G) (ps : Fin 14 → Fin 3) (h : ∀ g, 4 < hits mark vs ps g) :
      5 * Fintype.card G ≤ ∑ j, frequency ps j * population mark j := by
    rw [← translate_sum mark vs ps]
    calc
      _ = ∑ _ : G, 5 := by simp [Nat.mul_comm]
      _ ≤ _ := sum_le_sum fun g _ => h g
  have first := bound _ _ bad.1
  have second := bound _ _ bad.2
  have total := population_sum mark
  rw [ha] at first
  rw [hb] at second
  simp [Fin.sum_univ_succ] at first second total
  have positive : 0 < Fintype.card G := Fintype.card_pos
  omega

/-- Right multiplication of affine maps represented by their coefficients. -/
private def productMod (p : ℕ) (x y : ℕ × ℕ) : ℕ × ℕ :=
  (x.1 * y.1 % p, (x.1 * y.2 + x.2) % p)

private def affineGenerator (p a ai : ℕ) (letter : Fin 3) : ℕ × ℕ :=
  ![(a, 1), (ai, p-ai), (p-1, 0)] letter

/-- The word must return to the identity, have distinct prefix vertices,
and visit the specified omitted-port multiset on actual affine neighbors. -/
def validWord (p a ai : ℕ) (word : List (Fin 3)) (expected : List ℕ) : Prop :=
  let vertices := word.scanl (fun v j => productMod p v (affineGenerator p a ai j)) (1, 0)
  let path := vertices.dropLast
  let turns := (path.getLast! :: path).zip (path.zip (path.drop 1 ++ [path.head!]))
  let absent := turns.map fun (u,v,w) =>
    (List.finRange 3).filter fun j =>
      let neighbor := productMod p v (affineGenerator p a ai j)
      neighbor != u && neighbor != w
  p > 2 ∧ a * ai % p = 1 ∧ word.length = 14 ∧ vertices.getLast? = some (1, 0) ∧ path.Nodup ∧
    absent.all (fun choices => choices.length == 1) ∧
    (List.finRange 3).map (fun j => absent.count [j]) = expected

theorem affine_23_first : validWord 23 5 14
    [0,0,0,0,2,1,1,1,2,0,2,1,1,2] [4,4,6] := by
  unfold validWord
  decide +kernel

theorem affine_23_second : validWord 23 5 14
    [0,0,2,0,2,1,1,2,1,2,0,2,1,2] [6,6,2] := by
  unfold validWord
  decide +kernel

theorem affine_29_first : validWord 29 3 10
    [0,0,2,0,0,0,2,1,1,1,1,2,1,2] [4,4,6] := by
  unfold validWord
  decide +kernel

theorem affine_29_second : validWord 29 3 10
    [0,0,2,1,2,1,2,1,2,1,2,0,2,0] [6,6,2] := by
  unfold validWord
  decide +kernel

theorem affine_37_first : validWord 37 5 15
    [0,0,2,1,1,2,0,0,0,2,1,1,1,2] [4,4,6] := by
  unfold validWord
  decide +kernel

theorem affine_37_second : validWord 37 5 15
    [0,0,2,1,2,1,2,0,0,2,1,2,1,2] [6,6,2] := by
  unfold validWord
  decide +kernel

end Erdos64CayleyPorts
