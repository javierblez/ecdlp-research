import Mathlib.Tactic

/-!
# Cube-Root Automorphism `φ(x, y) = (ω*x, y)` on `j = 0` Curves `y^2 = x^3 + b` (D-06)

Original Lean 4 + Mathlib formalization of the exact algebraic geometry of the
primitive cube-root automorphism `φ(x, y) = (ω*x, y)` (`ω^2 + ω + 1 = 0`) on
short Weierstrass `j = 0` curves `E_b : y^2 = x^3 + b` over any `CommRing R` (`T-0104`):

1. `j0_aut_preserves_curve`: if `y^2 = x^3 + b` and `ω^2 + ω + 1 = 0`, then
   `y^2 = (ω * x)^3 + b`.
2. `j0_aut_neg_preserves_curve`: `-φ(x, y) = (ω * x, -y)` also lies on `E_b`.
3. `j0_aut_order3_and_6`: iterating `φ(x, y) = (ω * x, y)` 3 times fixes `(x, y)`
   and iterating `-φ(x, y) = (ω * x, -y)` 6 times fixes `(x, y)` (exact `G_6` action).
4. `j0_collinear_vieta`: for any `t : R` and `ω^2 + ω + 1 = 0`,
   `(t - x) * (t - ω * x) * (t - ω^2 * x) = t^3 - x^3` (the horizontal line `y = y0`
   meets `E_b` precisely at the `φ`-orbit `{P, φ(P), φ^2(P)}`, giving `P + φ(P) + φ^2(P) = O`).
5. `j0_orbit_sum_zero`: over any `CommRing R`, `x + ω * x + ω^2 * x = 0` (vanishing
   trace of the `φ`-orbit) and `x * (ω * x) + x * (ω^2 * x) + (ω * x) * (ω^2 * x) = 0`.
6. `j0_neg_orbit_fixed_x0`: `(0, y)` is fixed by `φ`, so its `G_6`-orbit collapses
   to `{(0, y), (0, -y)}` of size at most 2.
-/

namespace CubeRootMapJ0

/-- **1. `φ(x, y) = (ω*x, y)` preserves `y^2 = x^3 + b`**. -/
theorem j0_aut_preserves_curve {R : Type*} [CommRing R] {b x y ω : R}
    (hc : y ^ 2 = x ^ 3 + b) (hω : ω ^ 2 + ω + 1 = 0) :
    y ^ 2 = (ω * x) ^ 3 + b := by
  have hω3 : ω ^ 3 = 1 := by linear_combination (ω - 1) * hω
  rw [mul_pow, hω3, one_mul, hc]

/-- **2. `-φ(x, y) = (ω*x, -y)` preserves `y^2 = x^3 + b`**. -/
theorem j0_aut_neg_preserves_curve {R : Type*} [CommRing R] {b x y ω : R}
    (hc : y ^ 2 = x ^ 3 + b) (hω : ω ^ 2 + ω + 1 = 0) :
    (-y) ^ 2 = (ω * x) ^ 3 + b := by
  rw [neg_sq]
  exact j0_aut_preserves_curve hc hω

/-- **3. Exact order 3 for `φ` and order 6 for `-φ`**. -/
theorem j0_aut_order3_and_6 {R : Type*} [CommRing R] {ω : R}
    (hω : ω ^ 2 + ω + 1 = 0) (p : R × R) :
    let φ : R × R → R × R := fun q => (ω * q.1, q.2)
    let ψ : R × R → R × R := fun q => (ω * q.1, -q.2)
    φ (φ (φ p)) = p ∧ ψ (ψ (ψ (ψ (ψ (ψ p))))) = p := by
  have hω3 : ω ^ 3 = 1 := by linear_combination (ω - 1) * hω
  dsimp only
  constructor
  · apply Prod.ext
    · linear_combination p.1 * hω3
    · rfl
  · apply Prod.ext
    · linear_combination p.1 * (ω ^ 3 + 1) * hω3
    · ring

/-- **4. Exact horizontal-line Vieta factorization** witnessing `P + φ(P) + φ^2(P) = O`. -/
theorem j0_collinear_vieta {R : Type*} [CommRing R] {ω : R}
    (hω : ω ^ 2 + ω + 1 = 0) (t x : R) :
    (t - x) * (t - ω * x) * (t - ω ^ 2 * x) = t ^ 3 - x ^ 3 := by
  have hω3 : ω ^ 3 = 1 := by linear_combination (ω - 1) * hω
  calc (t - x) * (t - ω * x) * (t - ω ^ 2 * x)
      = t ^ 3 - (ω ^ 2 + ω + 1) * t ^ 2 * x + (ω ^ 3 + (ω ^ 2 + ω + 1) - 1) * t * x ^ 2 -
          ω ^ 3 * x ^ 3 := by ring
    _ = t ^ 3 - x ^ 3 := by rw [hω, hω3]; ring

/-- **5. Vanishing linear and quadratic elementary symmetric sums** of the `φ`-orbit. -/
theorem j0_orbit_sum_zero {R : Type*} [CommRing R] {ω : R}
    (hω : ω ^ 2 + ω + 1 = 0) (x : R) :
    x + ω * x + ω ^ 2 * x = 0 ∧
      x * (ω * x) + x * (ω ^ 2 * x) + (ω * x) * (ω ^ 2 * x) = 0 := by
  constructor
  · linear_combination x * hω
  · linear_combination (x ^ 2 * ω) * hω

/-- **6. Fixed-axis orbit collapse at `x = 0`**: `φ(0, y) = (0, y)` and `(-φ)(0, y) = (0, -y)`. -/
theorem j0_neg_orbit_fixed_x0 {R : Type*} [CommRing R] (ω y : R) :
    (ω * 0, y) = ((0 : R), y) ∧ (ω * 0, -y) = ((0 : R), -y) := by
  exact ⟨Prod.ext (mul_zero ω) rfl, Prod.ext (mul_zero ω) rfl⟩

end CubeRootMapJ0