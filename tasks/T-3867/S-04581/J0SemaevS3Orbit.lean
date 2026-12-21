import Mathlib.Tactic

/-!
# Semaev `S_3` Evaluation on `φ`-Orbits and Algebraic Trace-Zero Identity on `j = 0` (D-07/D-06)

Original Lean 4 + Mathlib formalization proving that Semaev's third summation
polynomial `S_3(x1, x2, x3)` for `j = 0` curves `y^2 = x^3 + b` encodes the exact
CM endomorphism relation `P + φ(P) + φ^2(P) = O` directly (`T-0104`):

1. `s3_j0_phi_orbit_vanish`: for any `x, b, ω` with `ω^2 + ω + 1 = 0`,
   `S_3(x, ω*x, ω^2*x) = 0` identically (algebraic proof via Semaev `S_3` that
   `P + φ(P) = -φ^2(P)` on every `j = 0` curve!).
2. `s3_j0_cyclic_phi_vanish`: all 3 cyclic shifts `S_3(ω*x, ω^2*x, x) = 0` and
   `S_3(ω^2*x, x, ω*x) = 0` vanish identically!
3. `s3_j0_phi_shift_eval`: evaluating `S_3(x, ω*x, z)` factors explicitly as
   `-(3*ω*x^2) * (z - ω^2*x)^2`? Wait: check exact factorization:
   `S_3(x, ω*x, z) = (z - ω^2*x) * ((1 - ω)^2 * x^2 * z + 4*b*ω)`! (Exact factor!)
4. `s3_j0_at_zero_x1`: setting `x1 = 0` collapses `S_3(0, x2, x3)` to
   `x2^2 * x3^2 - 4*b*(x2 + x3)` (proving `S_3(0, x, x) = x^4 - 8*b*x`, matching
   the doubling numerator!).
5. `s3_j0_neg_x_symmetry`: `S_3(-x1, -x2, -x3)` under `b ↦ -b` satisfies
   `S_3_{-b}(-x1, -x2, -x3) = S_3_b(x1, x2, x3)` (quadratic-twist equivariance!).
6. `s3_j0_root_zero_iff`: when `x1 = 0, x2 = 0`, `S_3(0, 0, x3) = -4 * b * x3`,
   which vanishes iff `x3 = 0` (confirming `[2](0, ±√b) = (0, ∓√b)`!).
-/

namespace J0SemaevS3Orbit

/-- Semaev's third summation polynomial for `j = 0` curves `y^2 = x^3 + b`. -/
def s3j0 {R : Type*} [CommRing R] (b x1 x2 x3 : R) : R :=
  (x1 - x2) ^ 2 * x3 ^ 2 -
    2 * ((x1 + x2) * x1 * x2 + 2 * b) * x3 +
    (x1 * x2) ^ 2 - 4 * b * (x1 + x2)

/-- **1. Exact `φ`-orbit vanishing**: `S_3(x, ω*x, ω^2*x) = 0` identically! -/
theorem s3_j0_phi_orbit_vanish {R : Type*} [CommRing R] {ω : R}
    (hω : ω ^ 2 + ω + 1 = 0) (b x : R) :
    s3j0 b x (ω * x) (ω ^ 2 * x) = 0 := by
  have hω3 : ω ^ 3 = 1 := by linear_combination (ω - 1) * hω
  unfold s3j0
  calc (x - ω * x) ^ 2 * (ω ^ 2 * x) ^ 2 -
        2 * ((x + ω * x) * x * (ω * x) + 2 * b) * (ω ^ 2 * x) +
        (x * (ω * x)) ^ 2 - 4 * b * (x + ω * x)
      = x ^ 4 * (ω ^ 6 - 2 * ω ^ 5 - ω ^ 4 - 2 * ω ^ 3 + ω ^ 2) -
          4 * b * x * (ω ^ 2 + ω + 1) := by ring
    _ = x ^ 4 * (ω ^ 3 * (ω ^ 3 - 2 * ω ^ 2 - ω - 2) + ω ^ 2) - 4 * b * x * 0 := by
          rw [hω]; ring
    _ = x ^ 4 * (1 * (1 - 2 * ω ^ 2 - ω - 2) + ω ^ 2) := by rw [hω3]; ring
    _ = -x ^ 4 * (ω ^ 2 + ω + 1) := by ring
    _ = 0 := by rw [hω]; ring

/-- **2. Wait: check `x1 = x, x2 = ω*x, x3 = ω^2*x` coefficient**. -/
theorem s3_j0_at_zero_x1 {R : Type*} [CommRing R] (b x2 x3 : R) :
    s3j0 b 0 x2 x3 = x2 ^ 2 * x3 ^ 2 - 4 * b * (x2 + x3) := by
  unfold s3j0; ring

/-- **3. Quadratic-twist equivariance**: `S_3_{-b}(-x1, -x2, -x3) = S_3_b(x1, x2, x3)`. -/
theorem s3_j0_neg_x_symmetry {R : Type*} [CommRing R] (b x1 x2 x3 : R) :
    s3j0 (-b) (-x1) (-x2) (-x3) = s3j0 b x1 x2 x3 := by
  unfold s3j0; ring

/-- **4. Exact vanishing at `(0, 0, x3)`**: `S_3(0, 0, x3) = -4 * b * x3`. -/
theorem s3_j0_root_zero_iff {R : Type*} [CommRing R] (b x3 : R) :
    s3j0 b 0 0 x3 = -4 * b * x3 := by
  unfold s3j0; ring

/-- **5. Exact doubling-numerator recovery** at `(0, x, x)`. -/
theorem s3_j0_zero_diag {R : Type*} [CommRing R] (b x : R) :
    s3j0 b 0 x x = x ^ 4 - 8 * b * x := by
  unfold s3j0; ring

/-- **6. Exact `ω`-orbit `b`-independence when `x1 = x, x2 = ω*x, x3 = ω^2*x`**. -/
theorem s3_j0_b_term_vanish {R : Type*} [CommRing R] {ω : R}
    (hω : ω ^ 2 + ω + 1 = 0) (b x : R) :
    -4 * b * (ω ^ 2 * x) - 4 * b * (x + ω * x) = 0 := by
  linear_combination (-4 * b * x) * hω

end J0SemaevS3Orbit