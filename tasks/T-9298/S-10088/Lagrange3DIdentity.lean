import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

namespace ECDLP.Lagrange3D

section CommRingIdentities

variable {R : Type*} [CommRing R]

/-- Three-dimensional Lagrange sum-of-squares product identity over any commutative ring `R`:
`(a^2 + b^2 + c^2) * (x^2 + y^2 + z^2) =
  (a*x + b*y + c*z)^2 + (a*y - b*x)^2 + (a*z - c*x)^2 + (b*z - c*y)^2`. -/
theorem lagrange_3d (a b c x y z : R) :
    (a ^ 2 + b ^ 2 + c ^ 2) * (x ^ 2 + y ^ 2 + z ^ 2) =
      (a * x + b * y + c * z) ^ 2 + (a * y - b * x) ^ 2 +
        (a * z - c * x) ^ 2 + (b * z - c * y) ^ 2 := by
  ring

/-- Cross-product norm form:
`|u|^2 * |v|^2 - (u · v)^2 = |u × v|^2`. -/
theorem lagrange_3d_cross_norm (a b c x y z : R) :
    (a ^ 2 + b ^ 2 + c ^ 2) * (x ^ 2 + y ^ 2 + z ^ 2) - (a * x + b * y + c * z) ^ 2 =
      (b * z - c * y) ^ 2 + (c * x - a * z) ^ 2 + (a * y - b * x) ^ 2 := by
  ring

/-- Orthogonal specialization: if `a*x + b*y + c*z = 0`, the product equals the
sum of the three `2×2` minor squares. -/
theorem lagrange_3d_orthogonal {a b c x y z : R} (h : a * x + b * y + c * z = 0) :
    (a ^ 2 + b ^ 2 + c ^ 2) * (x ^ 2 + y ^ 2 + z ^ 2) =
      (a * y - b * x) ^ 2 + (a * z - c * x) ^ 2 + (b * z - c * y) ^ 2 := by
  rw [lagrange_3d, h]
  ring

/-- Collinear specialization `(x, y, z) = (k*a, k*b, k*c)`: all cross terms vanish. -/
theorem lagrange_3d_collinear (k a b c : R) :
    (a ^ 2 + b ^ 2 + c ^ 2) * ((k * a) ^ 2 + (k * b) ^ 2 + (k * c) ^ 2) =
      (a * (k * a) + b * (k * b) + c * (k * c)) ^ 2 := by
  ring

/-- Symmetry under swapping `(a, b, c)` and `(x, y, z)`. -/
theorem lagrange_3d_swap (a b c x y z : R) :
    (x * a + y * b + z * c) ^ 2 + (x * b - y * a) ^ 2 +
        (x * c - z * a) ^ 2 + (y * c - z * b) ^ 2 =
      (a * x + b * y + c * z) ^ 2 + (a * y - b * x) ^ 2 +
        (a * z - c * x) ^ 2 + (b * z - c * y) ^ 2 := by
  ring

/-- Two-dimensional specialization (`c = 0, z = 0`) recovering Brahmagupta-Fibonacci. -/
theorem lagrange_3d_dim2_specialization (a b x y : R) :
    (a ^ 2 + b ^ 2) * (x ^ 2 + y ^ 2) = (a * x + b * y) ^ 2 + (a * y - b * x) ^ 2 := by
  ring

/-- Degree-4 homogeneity under scaling `(a, b, c) ↦ (s*a, s*b, s*c)` and
`(x, y, z) ↦ (t*x, t*y, t*z)`. -/
theorem lagrange_3d_scale (s t a b c x y z : R) :
    ((s * a) ^ 2 + (s * b) ^ 2 + (s * c) ^ 2) *
        ((t * x) ^ 2 + (t * y) ^ 2 + (t * z) ^ 2) =
      (s * t) ^ 2 *
        ((a * x + b * y + c * z) ^ 2 + (a * y - b * x) ^ 2 +
          (a * z - c * x) ^ 2 + (b * z - c * y) ^ 2) := by
  ring

end CommRingIdentities

/-- 3D Cauchy-Schwarz inequality over `ℤ` as an immediate corollary of `lagrange_3d`. -/
theorem cauchy_schwarz_3d_int (a b c x y z : ℤ) :
    (a * x + b * y + c * z) ^ 2 ≤
      (a ^ 2 + b ^ 2 + c ^ 2) * (x ^ 2 + y ^ 2 + z ^ 2) := by
  have h := lagrange_3d a b c x y z
  nlinarith [sq_nonneg (a * y - b * x), sq_nonneg (a * z - c * x), sq_nonneg (b * z - c * y)]

/-- Specialization to modular arithmetic rings `ZMod n`. -/
theorem lagrange_3d_zmod (n : ℕ) (a b c x y z : ZMod n) :
    (a ^ 2 + b ^ 2 + c ^ 2) * (x ^ 2 + y ^ 2 + z ^ 2) =
      (a * x + b * y + c * z) ^ 2 + (a * y - b * x) ^ 2 +
        (a * z - c * x) ^ 2 + (b * z - c * y) ^ 2 :=
  lagrange_3d a b c x y z

end ECDLP.Lagrange3D
