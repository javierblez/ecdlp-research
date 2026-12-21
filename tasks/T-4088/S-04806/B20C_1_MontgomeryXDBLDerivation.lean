import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace B20C_1

/-- Montgomery (1987) `2M + 2S + 1C` projective `x`-only doubling `xDBL` (with `4 * a24 = A + 2`). -/
def montXDBL {R : Type*} [CommRing R] (a24 X Z : R) : R × R :=
  let Q := (X + Z) ^ 2
  let Rm := (X - Z) ^ 2
  let E := Q - Rm
  (Q * Rm, E * (Rm + a24 * E))

/-- Projective `2M + 2S + 1C` `xDBL` exact expansion and homogeneity over ANY `CommRing R`. -/
theorem montXDBL_exact_and_homog {R : Type*} [CommRing R] (A a24 X Z s : R)
    (ha24 : 4 * a24 = A + 2) :
    (montXDBL a24 X Z = ((X ^ 2 - Z ^ 2) ^ 2, 4 * X * Z * (X ^ 2 + A * X * Z + Z ^ 2))) ∧
    (montXDBL a24 (s * X) (s * Z) =
      (s ^ 4 * (montXDBL a24 X Z).1, s ^ 4 * (montXDBL a24 X Z).2)) := by
  unfold montXDBL
  constructor
  · apply Prod.ext
    · ring
    · calc ((X + Z) ^ 2 - (X - Z) ^ 2) * ((X - Z) ^ 2 + a24 * ((X + Z) ^ 2 - (X - Z) ^ 2))
          = 4 * X * Z * (X ^ 2 - 2 * X * Z + Z ^ 2 + (4 * a24) * X * Z) := by ring
        _ = 4 * X * Z * (X ^ 2 - 2 * X * Z + Z ^ 2 + (A + 2) * X * Z) := by rw [ha24]
        _ = 4 * X * Z * (X ^ 2 + A * X * Z + Z ^ 2) := by ring
  · apply Prod.ext <;> ring

/-- Exact Affine Doubling Derivation of Montgomery `xDBL` over ANY field `F`:
    on `B * y^2 = x^3 + A * x^2 + x` (with `2 * B * y ≠ 0`), affine tangent doubling yields
    `x([2]P) = (x^2 - 1)^2 / (4 * x * (x^2 + A * x + 1))` (independent of `B` and `y`!). -/
theorem montgomery_affine_dbl_x_formula {F : Type*} [Field F] (A B x y : F)
    (hpt : B * y ^ 2 = x ^ 3 + A * x ^ 2 + x)
    (hden : 2 * B * y ≠ 0) (hden2 : 4 * x * (x ^ 2 + A * x + 1) ≠ 0) :
    B * ((3 * x ^ 2 + 2 * A * x + 1) / (2 * B * y)) ^ 2 - A - 2 * x =
      (x ^ 2 - 1) ^ 2 / (4 * x * (x ^ 2 + A * x + 1)) := by
  have h2 : (2 : F) ≠ 0 := fun h0 => hden (by rw [h0]; ring)
  have hB : B ≠ 0 := fun h0 => hden (by rw [h0]; ring)
  have hy : y ≠ 0 := fun h0 => hden (by rw [h0]; ring)
  have h4 : (4 : F) ≠ 0 := by
    have : (4 : F) = 2 * 2 := by ring
    rw [this]; exact mul_ne_zero h2 h2
  have h4By2 : 4 * B * y ^ 2 = 4 * x * (x ^ 2 + A * x + 1) := by
    calc 4 * B * y ^ 2 = 4 * (B * y ^ 2) := by ring
      _ = 4 * (x ^ 3 + A * x ^ 2 + x) := by rw [hpt]
      _ = 4 * x * (x ^ 2 + A * x + 1) := by ring
  have h4By2_ne : 4 * B * y ^ 2 ≠ 0 := by rw [h4By2]; exact hden2
  calc B * ((3 * x ^ 2 + 2 * A * x + 1) / (2 * B * y)) ^ 2 - A - 2 * x
      = ((3 * x ^ 2 + 2 * A * x + 1) ^ 2 - (A + 2 * x) * (4 * B * y ^ 2)) / (4 * B * y ^ 2) := by
          field_simp; ring
    _ = ((3 * x ^ 2 + 2 * A * x + 1) ^ 2 - (A + 2 * x) * (4 * x * (x ^ 2 + A * x + 1))) /
          (4 * x * (x ^ 2 + A * x + 1)) := by rw [h4By2]
    _ = (x ^ 2 - 1) ^ 2 / (4 * x * (x ^ 2 + A * x + 1)) := by
          congr 1; ring

end B20C_1
