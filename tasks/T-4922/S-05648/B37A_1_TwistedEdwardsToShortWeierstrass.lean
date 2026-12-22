import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace B37A_1

def tedToSW {F : Type*} [Field F] (a d : F) (P : F × F) : F × F :=
  let (u, v) := P
  (9 * (a - d) * (1 + v) / (1 - v) + 6 * (a + d),
   54 * (a - d) * (1 + v) / (u * (1 - v)))

def swToTed {F : Type*} [Field F] (a d : F) (Q : F × F) : F × F :=
  let (X, Y) := Q
  let Z := X - 6 * (a + d)
  (6 * Z / Y, (Z - 9 * (a - d)) / (Z + 9 * (a - d)))

/-- Direct Fraction-Free Twisted Edwards `↔` Short-Weierstrass Birational Equivalence Theorem
    over ANY `Field F` (`2 ≠ 0, 3 ≠ 0, a ≠ d`). -/
theorem twisted_edwards_short_weierstrass_birational {F : Type*} [Field F]
    (a d : F) (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) (had : a ≠ d) :
    let AW := -27 * (a ^ 2 + 14 * a * d + d ^ 2)
    let BW := -54 * (a + d) * (a ^ 2 - 34 * a * d + d ^ 2)
    (∀ u v : F, a * u ^ 2 + v ^ 2 = 1 + d * u ^ 2 * v ^ 2 → u ≠ 0 → v ≠ 1 →
      let (X, Y) := tedToSW a d (u, v)
      Y ^ 2 = X ^ 3 + AW * X + BW ∧
      (1 + v ≠ 0 → swToTed a d (X, Y) = (u, v))) ∧
    (∀ X Y : F, Y ^ 2 = X ^ 3 + AW * X + BW →
      Y ≠ 0 → X - 6 * (a + d) + 9 * (a - d) ≠ 0 →
      let (u, v) := swToTed a d (X, Y)
      a * u ^ 2 + v ^ 2 = 1 + d * u ^ 2 * v ^ 2 ∧
      (X - 6 * (a + d) ≠ 0 → tedToSW a d (u, v) = (X, Y))) := by
  dsimp only
  have hmd : a - d ≠ 0 := sub_ne_zero.mpr had
  have h6 : (6 : F) ≠ 0 := by
    have : (6 : F) = 2 * 3 := by ring
    rw [this]; exact mul_ne_zero h2 h3
  have h9 : (9 : F) ≠ 0 := by
    have : (9 : F) = 3 ^ 2 := by ring
    rw [this]; exact pow_ne_zero 2 h3
  have h18 : (18 : F) ≠ 0 := by
    have : (18 : F) = 2 * 9 := by ring
    rw [this]; exact mul_ne_zero h2 h9
  have h54 : (54 : F) ≠ 0 := by
    have : (54 : F) = 6 * 9 := by ring
    rw [this]; exact mul_ne_zero h6 h9
  constructor
  · intro u v hon hu hv1
    unfold tedToSW swToTed; dsimp only
    have h1v : 1 - v ≠ 0 := sub_ne_zero.mpr (Ne.symm hv1)
    have hed : a * u ^ 2 + v ^ 2 - (1 + d * u ^ 2 * v ^ 2) = 0 := sub_eq_zero.mpr hon
    constructor
    · rw [← sub_eq_zero]
      have hden : u ^ 2 * (1 - v) ^ 3 ≠ 0 := mul_ne_zero (pow_ne_zero 2 hu) (pow_ne_zero 3 h1v)
      apply mul_left_cancel₀ hden
      rw [mul_zero]
      have hcalc : (u ^ 2 * (1 - v) ^ 3) * ((54 * (a - d) * (1 + v) / (u * (1 - v))) ^ 2 -
          ((9 * (a - d) * (1 + v) / (1 - v) + 6 * (a + d)) ^ 3 +
          -27 * (a ^ 2 + 14 * a * d + d ^ 2) * (9 * (a - d) * (1 + v) / (1 - v) + 6 * (a + d)) +
          -54 * (a + d) * (a ^ 2 - 34 * a * d + d ^ 2))) =
          -2916 * (a - d) ^ 2 * (1 + v) * (a * u ^ 2 + v ^ 2 - (1 + d * u ^ 2 * v ^ 2)) := by
        field_simp [hu, h1v]; ring
      rw [hcalc, hed, mul_zero]
    · intro h1pv
      have hY : 54 * (a - d) * (1 + v) / (u * (1 - v)) ≠ 0 :=
        div_ne_zero (mul_ne_zero (mul_ne_zero h54 hmd) h1pv) (mul_ne_zero hu h1v)
      have hden : 9 * (a - d) * (1 + v) / (1 - v) + 6 * (a + d) - 6 * (a + d) + 9 * (a - d) =
          18 * (a - d) / (1 - v) := by field_simp [h1v]; ring
      have hden_ne : 9 * (a - d) * (1 + v) / (1 - v) + 6 * (a + d) - 6 * (a + d) + 9 * (a - d) ≠ 0 := by
        rw [hden]; exact div_ne_zero (mul_ne_zero h18 hmd) h1v
      apply Prod.ext
      · field_simp [hu, h1v, hY, hmd, h1pv, h54]; ring
      · rw [hden]; field_simp [h1v, hmd, h18]; ring
  · intro X Y hon hY hden
    unfold swToTed tedToSW; dsimp only
    set Z := X - 6 * (a + d)
    set D := Z + 9 * (a - d)
    have hD : D ≠ 0 := hden
    have hsw : Y ^ 2 - (X ^ 3 + -27 * (a ^ 2 + 14 * a * d + d ^ 2) * X +
        -54 * (a + d) * (a ^ 2 - 34 * a * d + d ^ 2)) = 0 := sub_eq_zero.mpr hon
    have hX : X = Z + 6 * (a + d) := by dsimp only [Z]; ring
    constructor
    · rw [← sub_eq_zero]
      have hden2 : Y ^ 2 * D ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero 2 hY) (pow_ne_zero 2 hD)
      apply mul_left_cancel₀ hden2
      rw [mul_zero]
      have hcalc : (Y ^ 2 * D ^ 2) * (a * (6 * Z / Y) ^ 2 + ((Z - 9 * (a - d)) / D) ^ 2 -
          (1 + d * (6 * Z / Y) ^ 2 * ((Z - 9 * (a - d)) / D) ^ 2)) =
          -36 * (a - d) * Z * (Y ^ 2 - (X ^ 3 + -27 * (a ^ 2 + 14 * a * d + d ^ 2) * X +
          -54 * (a + d) * (a ^ 2 - 34 * a * d + d ^ 2))) := by
        field_simp [hY, hD]; rw [hX]; dsimp only [D]; ring
      rw [hcalc, hsw, mul_zero]
    · intro hZ
      have h1mv : 1 - (Z - 9 * (a - d)) / D = 18 * (a - d) / D := by
        field_simp [hD]; dsimp only [D]; ring
      have h1mv_ne : 1 - (Z - 9 * (a - d)) / D ≠ 0 := by
        rw [h1mv]; exact div_ne_zero (mul_ne_zero h18 hmd) hD
      have hu_ne : 6 * Z / Y ≠ 0 := div_ne_zero (mul_ne_zero h6 hZ) hY
      apply Prod.ext
      · rw [h1mv]; field_simp [hD, hmd, h18]; dsimp only [D, Z]; ring
      · rw [h1mv]; field_simp [hD, hY, hZ, hmd, h6, h18]; dsimp only [D]; ring

end B37A_1
