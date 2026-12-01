import Mathlib

/-!
The residue module of Z/4 is the cokernel of multiplication by two.
The quotient onto Z/2 does not even split additively, so this module is
not projective over Z/4. Its identity therefore survives in the stable
category. This supplies a concrete ring for the non-absoluteness example.
-/

namespace DerivedTranspose

def reduceModTwo : ZMod 4 →+* ZMod 2 := ZMod.castHom (by decide : 2 ∣ 4) _

theorem reduceModTwo_surjective : Function.Surjective reduceModTwo := 
  ZMod.castHom_surjective (by decide)

theorem reduceModTwo_kernel (x : ZMod 4) :
    reduceModTwo x = 0 ↔ ∃ y : ZMod 4, x = 2 * y := by
  constructor
  · obtain ⟨k, rfl⟩ := ZMod.intCast_surjective x
    rw [map_intCast, ZMod.intCast_zmod_eq_zero_iff_dvd]
    rintro ⟨t, rfl⟩
    exact ⟨t, by push_cast; rfl⟩
  · rintro ⟨y, rfl⟩
    rw [map_mul, map_ofNat]
    have : (2 : ZMod 2) = 0 := by decide
    rw [this, zero_mul]

theorem reduceModTwo_does_not_split :
    ¬ ∃ s : ZMod 2 →+ ZMod 4, Function.RightInverse s reduceModTwo := by
  rintro ⟨s, hs⟩
  have twice := s.map_add (1 : ZMod 2) 1
  rw [show (1 : ZMod 2) + 1 = 0 by decide, s.map_zero] at twice
  have nonzero := hs (1 : ZMod 2)
  generalize s 1 = x at twice nonzero
  fin_cases x <;> simp_all +decide [reduceModTwo]

end DerivedTranspose
