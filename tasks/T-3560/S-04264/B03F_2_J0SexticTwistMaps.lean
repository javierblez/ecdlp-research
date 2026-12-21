import Mathlib.Tactic.Ring

namespace B03F_2

/-- D-type sextic untwisting map (used in BN254): given `xi * b' = b` and `w^6 = xi`,
    `(x', y') ↦ (w^2 * x', w^3 * y')` maps `E'_D : y'^2 = x'^3 + b'` onto `E : y^2 = x^3 + b`. -/
theorem j0_dtype_sextic_untwist {R : Type*} [CommRing R] (b b' xi w x' y' : R)
    (hb : xi * b' = b) (hw : w ^ 6 = xi) (hpt : y' ^ 2 = x' ^ 3 + b') :
    (w ^ 3 * y') ^ 2 = (w ^ 2 * x') ^ 3 + b := by
  calc
    (w ^ 3 * y') ^ 2 = w ^ 6 * y' ^ 2 := by ring
    _ = w ^ 6 * (x' ^ 3 + b') := by rw [hpt]
    _ = (w ^ 2 * x') ^ 3 + w ^ 6 * b' := by ring
    _ = (w ^ 2 * x') ^ 3 + xi * b' := by rw [hw]
    _ = (w ^ 2 * x') ^ 3 + b := by rw [hb]

/-- M-type sextic twisting map (used in BLS12-381): given `w^6 = xi`,
    `(x, y) ↦ (w^2 * x, w^3 * y)` maps `E : y^2 = x^3 + b` onto `E'_M : Y^2 = X^3 + xi * b`. -/
theorem j0_mtype_sextic_twist {R : Type*} [CommRing R] (b xi w x y : R)
    (hw : w ^ 6 = xi) (hpt : y ^ 2 = x ^ 3 + b) :
    (w ^ 3 * y) ^ 2 = (w ^ 2 * x) ^ 3 + xi * b := by
  calc
    (w ^ 3 * y) ^ 2 = w ^ 6 * y ^ 2 := by ring
    _ = w ^ 6 * (x ^ 3 + b) := by rw [hpt]
    _ = (w ^ 2 * x) ^ 3 + w ^ 6 * b := by ring
    _ = (w ^ 2 * x) ^ 3 + xi * b := by rw [hw]

/-- Quadratic-twist map on `j = 0`: `d * y^2 = x^3 + b` maps to `Y^2 = X^3 + d^3 * b`
    via `(X, Y) = (d * x, d^2 * y)`. -/
theorem j0_quadratic_twist_map {R : Type*} [CommRing R] (b d x y : R)
    (hpt : d * y ^ 2 = x ^ 3 + b) :
    (d ^ 2 * y) ^ 2 = (d * x) ^ 3 + d ^ 3 * b := by
  calc
    (d ^ 2 * y) ^ 2 = d ^ 3 * (d * y ^ 2) := by ring
    _ = d ^ 3 * (x ^ 3 + b) := by rw [hpt]
    _ = (d * x) ^ 3 + d ^ 3 * b := by ring

/-- Cubic-twist map on `j = 0`: given `t^3 = c`, `(x, y) ↦ (t^2 * x, c * y)` maps
    `y^2 = x^3 + b` onto `Y^2 = X^3 + c^2 * b`. -/
theorem j0_cubic_twist_map {R : Type*} [CommRing R] (b c t x y : R)
    (ht : t ^ 3 = c) (hpt : y ^ 2 = x ^ 3 + b) :
    (c * y) ^ 2 = (t ^ 2 * x) ^ 3 + c ^ 2 * b := by
  calc
    (c * y) ^ 2 = c ^ 2 * y ^ 2 := by ring
    _ = c ^ 2 * (x ^ 3 + b) := by rw [hpt]
    _ = (t ^ 3) ^ 2 * x ^ 3 + c ^ 2 * b := by rw [← ht]; ring
    _ = (t ^ 2 * x) ^ 3 + c ^ 2 * b := by ring

end B03F_2
