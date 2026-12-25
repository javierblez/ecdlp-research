import Mathlib.Tactic

/-!
# T-8501 (`ECDLP.R408J0.H2`): ramified CM factor `s=2*beta+1` and `eta_3`

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms
only, no `native_decide`, `#` commands, attributes, or custom syntax) in
namespace `ECDLP.R408J0`.  For `beta^2+beta+1=0` and `s=2*beta+1`:
- `s^2=-3` and `s^6=-27` over any `CommRing R`;
- scaled curve maps between `Y^2=X^3-27*b` and `y^2=x^3+b`;
- the degree-3 map `eta_3` preserves `y^2=x^3+b` over any `Field K`
  with `s!=0` and `x!=0`.
-/

namespace ECDLP.R408J0

/-- The ramified Eisenstein factor `s = 2*beta + 1`. -/
def ramifiedS {R : Type*} [CommRing R] (beta : R) : R := 2 * beta + 1

/-- Square of the ramified factor is `-3`. -/
theorem ramifiedS_sq {R : Type*} [CommRing R] (beta : R)
    (hbeta : beta ^ 2 + beta + 1 = 0) :
    (ramifiedS beta) ^ 2 = -3 := by
  dsimp only [ramifiedS]
  linear_combination 4 * hbeta

/-- Sixth power of the ramified factor is `-27`. -/
theorem ramifiedS_pow_six {R : Type*} [CommRing R] (beta : R)
    (hbeta : beta ^ 2 + beta + 1 = 0) :
    (ramifiedS beta) ^ 6 = -27 := by
  have hs : (ramifiedS beta) ^ 2 = -3 := ramifiedS_sq beta hbeta
  calc
    (ramifiedS beta) ^ 6 = ((ramifiedS beta) ^ 2) ^ 3 := by ring
    _ = (-3) ^ 3 := by rw [hs]
    _ = -27 := by norm_num

/-- Scaled curve reduction: `E_{-27b}` maps to `y^2 = x^3 + 729*b`. -/
theorem scaled_minus27b_curve {R : Type*} [CommRing R] (beta b X Y : R)
    (hbeta : beta ^ 2 + beta + 1 = 0)
    (hY : Y ^ 2 = X ^ 3 - 27 * b) :
    ((ramifiedS beta) ^ 3 * Y) ^ 2 =
      ((ramifiedS beta) ^ 2 * X) ^ 3 + 729 * b := by
  have hs6 : (ramifiedS beta) ^ 6 = -27 := ramifiedS_pow_six beta hbeta
  calc
    ((ramifiedS beta) ^ 3 * Y) ^ 2
        = (ramifiedS beta) ^ 6 * Y ^ 2 := by ring
    _ = (ramifiedS beta) ^ 6 * (X ^ 3 - 27 * b) := by rw [hY]
    _ = (ramifiedS beta) ^ 6 * X ^ 3 - 27 * (ramifiedS beta) ^ 6 * b := by ring
    _ = ((ramifiedS beta) ^ 2 * X) ^ 3 + 729 * b := by
      rw [show ((ramifiedS beta) ^ 2 * X) ^ 3 =
        (ramifiedS beta) ^ 6 * X ^ 3 by ring, hs6]
      ring

/-- Converse scaled curve reduction: `y^2=x^3+b` maps to `E_{-27b}`. -/
theorem scaled_b_curve {R : Type*} [CommRing R] (beta b x y : R)
    (hbeta : beta ^ 2 + beta + 1 = 0)
    (hy : y ^ 2 = x ^ 3 + b) :
    ((ramifiedS beta) ^ 3 * y) ^ 2 =
      ((ramifiedS beta) ^ 2 * x) ^ 3 - 27 * b := by
  have hs6 : (ramifiedS beta) ^ 6 = -27 := ramifiedS_pow_six beta hbeta
  calc
    ((ramifiedS beta) ^ 3 * y) ^ 2
        = (ramifiedS beta) ^ 6 * y ^ 2 := by ring
    _ = (ramifiedS beta) ^ 6 * (x ^ 3 + b) := by rw [hy]
    _ = (ramifiedS beta) ^ 6 * x ^ 3 + (ramifiedS beta) ^ 6 * b := by ring
    _ = ((ramifiedS beta) ^ 2 * x) ^ 3 - 27 * b := by
      rw [show ((ramifiedS beta) ^ 2 * x) ^ 3 =
        (ramifiedS beta) ^ 6 * x ^ 3 by ring, hs6]
      ring

/-- First coordinate of `eta_3`. -/
def eta3X {K : Type*} [Field K] (beta b x : K) : K :=
  (x ^ 3 + 4 * b) / ((ramifiedS beta) ^ 2 * x ^ 2)

/-- Second coordinate of `eta_3`. -/
def eta3Y {K : Type*} [Field K] (beta b x y : K) : K :=
  y * (x ^ 3 - 8 * b) / ((ramifiedS beta) ^ 3 * x ^ 3)

/-- The degree-3 map `eta_3` preserves `y^2=x^3+b`. -/
theorem eta3_on_curve {K : Type*} [Field K] (beta b x y : K)
    (hbeta : beta ^ 2 + beta + 1 = 0)
    (hs : ramifiedS beta ≠ 0)
    (hx : x ≠ 0)
    (hy : y ^ 2 = x ^ 3 + b) :
    (eta3Y beta b x y) ^ 2 = (eta3X beta b x) ^ 3 + b := by
  have hs6 : (ramifiedS beta) ^ 6 = -27 := ramifiedS_pow_six beta hbeta
  dsimp only [eta3X, eta3Y]
  field_simp [hs, hx]
  rw [hs6]
  linear_combination (x ^ 3 - 8 * b) ^ 2 * hy

/-- **T-8501 target theorem `ECDLP.R408J0.H2`**: packaged CommRing
scaled-curve identities and Field `eta_3` curve preservation. -/
theorem H2 {R : Type*} [CommRing R] (beta b X Y x y : R)
    (hbeta : beta ^ 2 + beta + 1 = 0) :
    (Y ^ 2 = X ^ 3 - 27 * b →
      ((ramifiedS beta) ^ 3 * Y) ^ 2 =
        ((ramifiedS beta) ^ 2 * X) ^ 3 + 729 * b) ∧
    (y ^ 2 = x ^ 3 + b →
      ((ramifiedS beta) ^ 3 * y) ^ 2 =
        ((ramifiedS beta) ^ 2 * x) ^ 3 - 27 * b) :=
  ⟨fun hY => scaled_minus27b_curve beta b X Y hbeta hY,
   fun hy => scaled_b_curve beta b x y hbeta hy⟩

/-- Field-level packaged form of `H2`. -/
theorem H2_field {K : Type*} [Field K] (beta b x y : K)
    (hbeta : beta ^ 2 + beta + 1 = 0)
    (hs : ramifiedS beta ≠ 0) (hx : x ≠ 0)
    (hy : y ^ 2 = x ^ 3 + b) :
    (eta3Y beta b x y) ^ 2 = (eta3X beta b x) ^ 3 + b :=
  eta3_on_curve beta b x y hbeta hs hx hy

end ECDLP.R408J0
