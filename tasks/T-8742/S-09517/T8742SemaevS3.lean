import Mathlib.Tactic

/-!
# T-8742 (`ECDLP.R410J0.H1`): j=0 Semaev S_3 symmetric collapse,
collinearity vanishing, and doubling specialization

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms
only, no `native_decide`, `#` commands, attributes, or custom syntax) in
namespace `ECDLP.R410J0`.

For `j = 0` curves `E_b : y^2 = x^3 + b`, over any commutative ring:
- `s3 b X1 X2 X3 = e2^2 - 4*e1*(e3+b)` equals the expanded Semaev cubic
  `(X1-X2)^2 X3^2 - 2(X1 X2 (X1+X2)+2b) X3 + (X1^2 X2^2 - 4b(X1+X2))`;
- `s3` is invariant under all 6 permutations of `(X1,X2,X3)`;
- on collinear Vieta data `e1=m^2`, `e2=-2mc`, `e3=c^2-b`, `s3 = 0`;
- doubling specialization gives `s3 b x x X3 = -4(x^3+b)X3 + x(x^3-8b)`,
  and for field points with `y^2=x^3+b`, `2y != 0`, the affine doubling
  x-coordinate `(3x^2/(2y))^2 - 2x` makes `s3` vanish.
-/

namespace ECDLP.R410J0

/-- Semaev S_3 in symmetric-polynomial form. -/
def s3 {R : Type*} [CommRing R] (b X1 X2 X3 : R) : R :=
  let e1 := X1 + X2 + X3
  let e2 := X1 * X2 + X2 * X3 + X3 * X1
  let e3 := X1 * X2 * X3
  e2 ^ 2 - 4 * e1 * (e3 + b)

/-- Expanded Semaev S_3 cubic for `j = 0`. -/
def s3Expanded {R : Type*} [CommRing R] (b X1 X2 X3 : R) : R :=
  (X1 - X2) ^ 2 * X3 ^ 2 -
    2 * (X1 * X2 * (X1 + X2) + 2 * b) * X3 +
    (X1 ^ 2 * X2 ^ 2 - 4 * b * (X1 + X2))

/-- Symmetric collapse: `e2^2 - 4 e1 (e3+b)` equals the expanded formula. -/
theorem s3_eq_expanded {R : Type*} [CommRing R] (b X1 X2 X3 : R) :
    s3 b X1 X2 X3 = s3Expanded b X1 X2 X3 := by
  unfold s3 s3Expanded
  ring

/-- `S_3` invariance under all six permutations of `(X1, X2, X3)`. -/
theorem s3_all_permutations {R : Type*} [CommRing R] (b X1 X2 X3 : R) :
    s3 b X1 X2 X3 = s3 b X2 X1 X3 ∧
    s3 b X1 X2 X3 = s3 b X3 X2 X1 ∧
    s3 b X1 X2 X3 = s3 b X1 X3 X2 ∧
    s3 b X1 X2 X3 = s3 b X2 X3 X1 ∧
    s3 b X1 X2 X3 = s3 b X3 X1 X2 := by
  unfold s3
  refine ⟨by ring, by ring, by ring, by ring, by ring⟩

/-- Collinearity vanishing: Vieta data for `y = m x + c` on `y^2 = x^3 + b`
makes `S_3` vanish. -/
theorem s3_collinear_zero {R : Type*} [CommRing R]
    (b m c x1 x2 x3 : R)
    (h1 : x1 + x2 + x3 = m ^ 2)
    (h2 : x1 * x2 + x2 * x3 + x3 * x1 = -2 * m * c)
    (h3 : x1 * x2 * x3 = c ^ 2 - b) :
    s3 b x1 x2 x3 = 0 := by
  unfold s3
  rw [h1, h2, h3]
  ring

/-- Doubling specialization over any commutative ring. -/
theorem s3_double_spec {R : Type*} [CommRing R] (b x X3 : R) :
    s3 b x x X3 = -4 * (x ^ 3 + b) * X3 + x * (x ^ 3 - 8 * b) := by
  unfold s3
  ring

/-- Field doubling: for `y^2 = x^3 + b` and `2y != 0`, the affine doubling
x-coordinate kills `S_3`. -/
theorem s3_double_on_curve {K : Type*} [Field K] (b x y : K)
    (h : y ^ 2 = x ^ 3 + b) (hy : 2 * y ≠ 0) :
    s3 b x x (((3 * x ^ 2) / (2 * y)) ^ 2 - 2 * x) = 0 := by
  have hy0 : y ≠ 0 := fun h0 => hy (by rw [h0, mul_zero])
  have h2 : (2 : K) ≠ 0 := fun h2 => hy (by rw [h2, zero_mul])
  rw [s3_double_spec]
  field_simp [hy0, h2]
  rw [h]
  ring

/-- **T-8742 target theorem `ECDLP.R410J0.H1`** (commutative-ring part). -/
theorem H1 {R : Type*} [CommRing R]
    (b X1 X2 X3 m c x1 x2 x3 x : R)
    (h1 : x1 + x2 + x3 = m ^ 2)
    (h2 : x1 * x2 + x2 * x3 + x3 * x1 = -2 * m * c)
    (h3 : x1 * x2 * x3 = c ^ 2 - b) :
    s3 b X1 X2 X3 = s3Expanded b X1 X2 X3 ∧
    s3 b X1 X2 X3 = s3 b X2 X1 X3 ∧
    s3 b X1 X2 X3 = s3 b X3 X2 X1 ∧
    s3 b X1 X2 X3 = s3 b X1 X3 X2 ∧
    s3 b X1 X2 X3 = s3 b X2 X3 X1 ∧
    s3 b X1 X2 X3 = s3 b X3 X1 X2 ∧
    s3 b x1 x2 x3 = 0 ∧
    s3 b x x X3 = -4 * (x ^ 3 + b) * X3 + x * (x ^ 3 - 8 * b) := by
  refine ⟨s3_eq_expanded b X1 X2 X3,
    s3_all_permutations b X1 X2 X3 |>.1,
    s3_all_permutations b X1 X2 X3 |>.2.1,
    s3_all_permutations b X1 X2 X3 |>.2.2.1,
    s3_all_permutations b X1 X2 X3 |>.2.2.2.1,
    s3_all_permutations b X1 X2 X3 |>.2.2.2.2,
    s3_collinear_zero b m c x1 x2 x3 h1 h2 h3,
    s3_double_spec b x X3⟩

/-- Field-point doubling specialization (companion to `H1`). -/
theorem H1_field {K : Type*} [Field K] (b x y : K)
    (h : y ^ 2 = x ^ 3 + b) (hy : 2 * y ≠ 0) :
    s3 b x x (((3 * x ^ 2) / (2 * y)) ^ 2 - 2 * x) = 0 :=
  s3_double_on_curve b x y h hy

end ECDLP.R410J0
