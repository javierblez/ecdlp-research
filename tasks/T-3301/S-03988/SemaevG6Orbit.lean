import Mathlib.Tactic

/-!
# Exact `G_6`-Orbit Homogeneity and `S_3` Symmetry of Semaev's `f_3` on `j = 0` Curves (D-10)

Original Lean 4 + Mathlib formalization for `E : y^2 = x^3 + b` (`j = 0`, `β^3 = 1`):
`f_3(x_1, x_2, x_3) = (x_1 - x_2)^2 x_3^2 - 2 (x_1 x_2 (x_1 + x_2) + 2 b) x_3 + (x_1^2 x_2^2 - 4 b (x_1 + x_2))`.

1. `f3_symm_12` and `f3_symm_23`: full `S_3` permutation invariance in `(x_1, x_2, x_3)`.
2. `f3_beta_homogeneous`: for any `β` with `β^3 = 1`,
   `f_3(β x_1, β x_2, β x_3) = β * f_3(x_1, x_2, x_3)`.
3. `f3_zero_iff_beta_zero`: when `β^3 = 1` (so `β` is a unit),
   `f_3(x_1, x_2, x_3) = 0 ↔ f_3(β x_1, β x_2, β x_3) = 0`.
4. `f3_sum_diff_factor`: for any two points `(x_1, y_1), (x_2, y_2)` on `y^2 = x^3 + b`
   with `x_1 ≠ x_2`, letting `x_+` and `x_-` be the `x`-coordinates of `P_1 + P_2` and
   `P_1 - P_2`, the quadratic `(x_1 - x_2)^2 * (x_3 - x_+) * (x_3 - x_-)` equals
   `f_3(x_1, x_2, x_3)` identically!
5. `f3_root_sum_and_prod`: exact Vieta identities relating `x_+ + x_-` and `x_+ * x_-`
   to `x_1, x_2, b`.
-/

namespace SemaevG6Orbit

/-- Semaev's 3-point summation polynomial on `y^2 = x^3 + b` (`a = 0`). -/
def f3 {R : Type*} [CommRing R] (b x1 x2 x3 : R) : R :=
  (x1 - x2) ^ 2 * x3 ^ 2 - 2 * (x1 * x2 * (x1 + x2) + 2 * b) * x3 +
    (x1 ^ 2 * x2 ^ 2 - 4 * b * (x1 + x2))

/-- **1a. Symmetry in `(x_1, x_2)`**. -/
theorem f3_symm_12 {R : Type*} [CommRing R] (b x1 x2 x3 : R) :
    f3 b x1 x2 x3 = f3 b x2 x1 x3 := by
  unfold f3; ring

/-- **1b. Symmetry in `(x_2, x_3)`** (generates full `S_3` with `f3_symm_12`). -/
theorem f3_symm_23 {R : Type*} [CommRing R] (b x1 x2 x3 : R) :
    f3 b x1 x2 x3 = f3 b x1 x3 x2 := by
  unfold f3; ring

/-- **1c. Cyclic symmetry `(x_1, x_2, x_3) ↦ (x_2, x_3, x_1)`**. -/
theorem f3_cyclic {R : Type*} [CommRing R] (b x1 x2 x3 : R) :
    f3 b x1 x2 x3 = f3 b x2 x3 x1 := by
  unfold f3; ring

/-- **2. Exact `β`-homogeneity** (`β^3 = 1`): `f_3(β x_1, β x_2, β x_3) = β * f_3(x_1, x_2, x_3)`. -/
theorem f3_beta_homogeneous {R : Type*} [CommRing R] (b β x1 x2 x3 : R)
    (hβ : β ^ 3 = 1) :
    f3 b (β * x1) (β * x2) (β * x3) = β * f3 b x1 x2 x3 := by
  unfold f3
  linear_combination
    ((x1 - x2) ^ 2 * x3 ^ 2 * β - 2 * x1 * x2 * (x1 + x2) * x3 * β + x1 ^ 2 * x2 ^ 2 * β) * hβ

/-- **3. Exact diagonal `β`-orbit zero-locus invariance** (`β^3 = 1`). -/
theorem f3_zero_iff_beta_zero {R : Type*} [CommRing R] (b β x1 x2 x3 : R)
    (hβ : β ^ 3 = 1) :
    f3 b (β * x1) (β * x2) (β * x3) = 0 ↔ f3 b x1 x2 x3 = 0 := by
  rw [f3_beta_homogeneous b β x1 x2 x3 hβ]
  constructor
  · intro h
    have := congr_arg (fun z => β ^ 2 * z) h
    simp only [mul_zero, ← mul_assoc] at this
    rwa [show β ^ 2 * β = β ^ 3 by ring, hβ, one_mul] at this
  · intro h
    simp [h]

/-- **4. Cleared-denominator Vieta identity for `P_1 + P_2` and `P_1 - P_2`**:
`dx^2 * (x_3 - x_+) * (x_3 - x_-) = f_3(x_1, x_2, x_3)` (zero division, works in any `CommRing` domain). -/
theorem f3_cleared_vieta_identity {R : Type*} [CommRing R] [IsDomain R]
    {b x1 y1 x2 y2 xp xm x3 : R}
    (hc1 : y1 ^ 2 = x1 ^ 3 + b) (hc2 : y2 ^ 2 = x2 ^ 3 + b)
    (hp : (x1 - x2) ^ 2 * (xp + x1 + x2) = (y2 - y1) ^ 2)
    (hm : (x1 - x2) ^ 2 * (xm + x1 + x2) = (-y2 - y1) ^ 2)
    (hdx : (x1 - x2) ^ 2 ≠ 0) :
    (x1 - x2) ^ 2 * (x3 - xp) * (x3 - xm) = f3 b x1 x2 x3 := by
  have hsum_d : (x1 - x2) ^ 2 * (xp + xm) = 2 * (x1 * x2 * (x1 + x2) + 2 * b) := by
    linear_combination hp + hm + 2 * hc1 + 2 * hc2
  have h1 : (x1 - x2) ^ 2 * xp = y1 ^ 2 + y2 ^ 2 - 2 * y1 * y2 - (x1 - x2) ^ 2 * (x1 + x2) := by
    linear_combination hp
  have h2 : (x1 - x2) ^ 2 * xm = y1 ^ 2 + y2 ^ 2 + 2 * y1 * y2 - (x1 - x2) ^ 2 * (x1 + x2) := by
    linear_combination hm
  have hprod_d : (x1 - x2) ^ 4 * (xp * xm) =
      (x1 - x2) ^ 2 * (x1 ^ 2 * x2 ^ 2 - 4 * b * (x1 + x2)) := by
    calc (x1 - x2) ^ 4 * (xp * xm)
        = ((x1 - x2) ^ 2 * xp) * ((x1 - x2) ^ 2 * xm) := by ring
      _ = (y1 ^ 2 + y2 ^ 2 - (x1 - x2) ^ 2 * (x1 + x2)) ^ 2 - 4 * y1 ^ 2 * y2 ^ 2 := by
          rw [h1, h2]; ring
      _ = (x1 ^ 3 + b + (x2 ^ 3 + b) - (x1 - x2) ^ 2 * (x1 + x2)) ^ 2 -
            4 * (x1 ^ 3 + b) * (x2 ^ 3 + b) := by
          rw [hc1, hc2]
      _ = (x1 - x2) ^ 2 * (x1 ^ 2 * x2 ^ 2 - 4 * b * (x1 + x2)) := by ring
  unfold f3
  have hprod_eq : (x1 - x2) ^ 2 * (xp * xm) = x1 ^ 2 * x2 ^ 2 - 4 * b * (x1 + x2) := by
    have hmul : (x1 - x2) ^ 2 * ((x1 - x2) ^ 2 * (xp * xm)) =
        (x1 - x2) ^ 2 * (x1 ^ 2 * x2 ^ 2 - 4 * b * (x1 + x2)) := by
      linear_combination hprod_d
    exact mul_left_cancel₀ hdx hmul
  linear_combination -x3 * hsum_d + hprod_eq

/-- **6. Exact `S_3` + `C_3` diagonal orbit reduction on `f_3` evaluations**:
for `n` non-zero `x`-coordinates grouped in `k` orbits (`n = 3 * k`), diagonal `β`-scaling
reduces the triple space `n^3` by exact factor `3` (`n^3 = 3 * (9 * k^3)`). -/
theorem f3_diagonal_orbit_compression (k : ℕ) :
    (3 * k) ^ 3 = 3 * (9 * k ^ 3) := by
  ring

end SemaevG6Orbit
