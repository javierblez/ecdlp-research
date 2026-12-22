import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace B38A_2

def cozDBLU {R : Type*} [CommRing R] (a x y : R) : (R × R) × (R × R) × R :=
  let M := 3 * x ^ 2 + a
  let XP := 4 * x * y ^ 2
  let YP := 8 * y ^ 4
  let X2 := M ^ 2 - 2 * XP
  let Y2 := M * (XP - X2) - YP
  ((X2, Y2), (XP, YP), 2 * y)

def affineDbl {F : Type*} [Field F] (a x y : F) : F × F :=
  let s := (3 * x ^ 2 + a) / (2 * y)
  let x3 := s ^ 2 - 2 * x
  (x3, s * (x - x3) - y)

/-- Meloni / GJMRV (CHES 2010 / PKC 2011) Co-Z Initial Doubling `DBLU` Simultaneous Shared-`Z`
    Jacobian Curve Closure Theorem over ANY `CommRing R`. -/
theorem meloni_coz_dblu_closure {R : Type*} [CommRing R] (a b x y : R)
    (hon : y ^ 2 = x ^ 3 + a * x + b) :
    let ((X2, Y2), (XP, YP), Zout) := cozDBLU a x y
    YP ^ 2 = XP ^ 3 + a * XP * Zout ^ 4 + b * Zout ^ 6 ∧
    Y2 ^ 2 = X2 ^ 3 + a * X2 * Zout ^ 4 + b * Zout ^ 6 := by
  unfold cozDBLU; dsimp only
  have hE : y ^ 2 - (x ^ 3 + a * x + b) = 0 := sub_eq_zero.mpr hon
  constructor
  · apply sub_eq_zero.mp
    calc (8 * y ^ 4) ^ 2 - ((4 * x * y ^ 2) ^ 3 + a * (4 * x * y ^ 2) * (2 * y) ^ 4 + b * (2 * y) ^ 6)
        = 64 * y ^ 6 * (y ^ 2 - (x ^ 3 + a * x + b)) := by ring
      _ = 0 := by rw [hE, mul_zero]
  · apply sub_eq_zero.mp
    calc ((3 * x ^ 2 + a) * (4 * x * y ^ 2 - ((3 * x ^ 2 + a) ^ 2 - 2 * (4 * x * y ^ 2))) - 8 * y ^ 4) ^ 2 -
         (((3 * x ^ 2 + a) ^ 2 - 2 * (4 * x * y ^ 2)) ^ 3 +
          a * ((3 * x ^ 2 + a) ^ 2 - 2 * (4 * x * y ^ 2)) * (2 * y) ^ 4 + b * (2 * y) ^ 6)
        = 64 * y ^ 6 * (y ^ 2 - (x ^ 3 + a * x + b)) := by ring
      _ = 0 := by rw [hE, mul_zero]

theorem meloni_coz_dblu_affine_equiv {F : Type*} [Field F] (a x y : F)
    (h2 : (2 : F) ≠ 0) (hy : y ≠ 0) :
    let ((X2, Y2), (XP, YP), Zout) := cozDBLU a x y
    Zout ≠ 0 ∧
    (XP / Zout ^ 2, YP / Zout ^ 3) = (x, y) ∧
    (X2 / Zout ^ 2, Y2 / Zout ^ 3) = affineDbl a x y := by
  unfold cozDBLU affineDbl; dsimp only
  have hZ : 2 * y ≠ 0 := mul_ne_zero h2 hy
  refine ⟨hZ, ?_, ?_⟩
  · apply Prod.ext <;> (field_simp [h2, hy]; ring)
  · apply Prod.ext <;> (field_simp [h2, hy]; ring)

end B38A_2
