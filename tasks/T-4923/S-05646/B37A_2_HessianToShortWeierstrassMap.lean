import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace B37A_2

def hesToSW {F : Type*} [Field F] (d : F) (P : F × F) : F × F :=
  let (u, v) := P
  let D := d ^ 3 - 27
  let z := 3 * (u + v) + d
  (12 * D / z - 9 * d ^ 2, 108 * D * (u - v) / z)

def swToHes {F : Type*} [Field F] (d : F) (Q : F × F) : F × F :=
  let (X, Y) := Q
  let D := d ^ 3 - 27
  let w := X + 9 * d ^ 2
  let s := (12 * D / w - d) / 3
  let t := Y / (9 * w)
  ((s + t) / 2, (s - t) / 2)

/-- Joye-Quisquater / Smart (2001) Hessian (`u^3 + v^3 + 1 = d*u*v`) `↔` Short-Weierstrass
    Birational Equivalence Theorem over ANY `Field F` (`2 ≠ 0, 3 ≠ 0, d^3 ≠ 27`). -/
theorem hessian_short_weierstrass_birational {F : Type*} [Field F]
    (d : F) (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) (hD : d ^ 3 - 27 ≠ 0) :
    let AH := -27 * d * (d ^ 3 + 216)
    let BH := 54 * (d ^ 6 - 540 * d ^ 3 - 5832)
    (∀ u v : F, u ^ 3 + v ^ 3 + 1 = d * u * v → 3 * (u + v) + d ≠ 0 →
      let (X, Y) := hesToSW d (u, v)
      Y ^ 2 = X ^ 3 + AH * X + BH ∧ swToHes d (X, Y) = (u, v)) ∧
    (∀ X Y : F, Y ^ 2 = X ^ 3 + AH * X + BH → X + 9 * d ^ 2 ≠ 0 →
      let (u, v) := swToHes d (X, Y)
      u ^ 3 + v ^ 3 + 1 = d * u * v ∧ hesToSW d (u, v) = (X, Y)) := by
  dsimp only
  set D := d ^ 3 - 27
  have h9 : (9 : F) ≠ 0 := by
    rw [show (9 : F) = 3 ^ 2 by ring]; exact pow_ne_zero 2 h3
  have h12 : (12 : F) ≠ 0 := by
    rw [show (12 : F) = 2 ^ 2 * 3 by ring]; exact mul_ne_zero (pow_ne_zero 2 h2) h3
  have h27 : (27 : F) ≠ 0 := by
    rw [show (27 : F) = 3 ^ 3 by ring]; exact pow_ne_zero 3 h3
  constructor
  · intro u v hon hz
    unfold hesToSW swToHes; dsimp only
    set z := 3 * (u + v) + d
    have hhes : u ^ 3 + v ^ 3 + 1 - d * u * v = 0 := sub_eq_zero.mpr hon
    constructor
    · rw [← sub_eq_zero]
      have hz3 : z ^ 3 ≠ 0 := pow_ne_zero 3 hz
      apply mul_left_cancel₀ hz3
      rw [mul_zero]
      have hcalc : z ^ 3 * ((108 * D * (u - v) / z) ^ 2 - ((12 * D / z - 9 * d ^ 2) ^ 3 +
          -27 * d * (d ^ 3 + 216) * (12 * D / z - 9 * d ^ 2) + 54 * (d ^ 6 - 540 * d ^ 3 - 5832))) =
          46656 * D ^ 2 * (u ^ 3 + v ^ 3 + 1 - d * u * v) := by
        field_simp [hz]; dsimp only [D, z]; ring
      rw [hcalc, hhes, mul_zero]
    · have hw : 12 * D / z - 9 * d ^ 2 + 9 * d ^ 2 = 12 * D / z := by ring
      have hw_ne : 12 * D / z ≠ 0 := div_ne_zero (mul_ne_zero h12 hD) hz
      rw [hw]
      apply Prod.ext
      · field_simp [hz, hD, h2, h3, h9, h12]; dsimp only [z]; ring
      · field_simp [hz, hD, h2, h3, h9, h12]; dsimp only [z]; ring
  · intro X Y hon hw
    unfold swToHes hesToSW; dsimp only
    set w := X + 9 * d ^ 2
    have hsw : Y ^ 2 - (X ^ 3 + -27 * d * (d ^ 3 + 216) * X + 54 * (d ^ 6 - 540 * d ^ 3 - 5832)) = 0 :=
      sub_eq_zero.mpr hon
    have hX : X = w - 9 * d ^ 2 := by dsimp only [w]; ring
    have hz_eq : 3 * (((12 * D / w - d) / 3 + Y / (9 * w)) / 2 +
        ((12 * D / w - d) / 3 - Y / (9 * w)) / 2) + d = 12 * D / w := by
      field_simp [hw, h2, h3, h9]; ring
    constructor
    · rw [← sub_eq_zero]
      have hdenw : 27 * w ^ 3 ≠ 0 := mul_ne_zero h27 (pow_ne_zero 3 hw)
      apply mul_left_cancel₀ hdenw
      rw [mul_zero]
      have hcalc : (27 * w ^ 3) * ((((12 * D / w - d) / 3 + Y / (9 * w)) / 2) ^ 3 +
          (((12 * D / w - d) / 3 - Y / (9 * w)) / 2) ^ 3 + 1 -
          d * (((12 * D / w - d) / 3 + Y / (9 * w)) / 2) *
          (((12 * D / w - d) / 3 - Y / (9 * w)) / 2)) =
          D * (Y ^ 2 - (X ^ 3 + -27 * d * (d ^ 3 + 216) * X + 54 * (d ^ 6 - 540 * d ^ 3 - 5832))) := by
        field_simp [hw, h2, h3, h9]; rw [hX]; dsimp only [D]; ring
      rw [hcalc, hsw, mul_zero]
    · rw [hz_eq]
      apply Prod.ext
      · field_simp [hw, hD, h12]; dsimp only [w]; ring
      · field_simp [hw, hD, h2, h3, h9, h12]; ring

end B37A_2
