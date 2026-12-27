import Mathlib.Algebra.Ring
import Mathlib.Algebra.Domain
import Mathlib.Algebra.Field

-- Semaev's third summation polynomial S_3(a, b; x_1, x_2, x_3)
-- For a commutative ring R with parameters a, b ∈ R

-- A_2 = (x_1 - x_2)^2
def A2 {R : Type u} [CommRing R] (x1 x2 : R) := (x1 - x2) ^ 2

-- A_1 = -2((x_1 + x_2)(x_1 x_2 + a) + 2b)
def A1 {R : Type u} [CommRing R] (a b : R) (x1 x2 : R) :=
  -2 * ((x1 + x2) * (x1 * x2 + a) + 2 * b)

-- A_0 = (x_1 x_2 - a)^2 - 4b(x_1 + x_2)
def A0 {R : Type u} [CommRing R] (a b : R) (x1 x2 : R) :=
  (x1 * x2 - a) ^ 2 - 4 * b * (x1 + x2)

-- S_3 = A_2 * x_3^2 + A_1 * x_3 + A_0
def S3 {R : Type u} [CommRing R] (a b : R) (x1 x2 x3 : R) :=
  A2 x1 x2 * x3 ^ 2 + A1 a b x1 x2 * x3 + A0 a b x1 x2

-- Discriminant with respect to x_3: Δ = A_1^2 - 4 A_2 A_0
def disc {R : Type u} [CommRing R] (a b : R) (x1 x2 : R) :=
  A1 a b x1 x2 ^ 2 - 4 * A2 x1 x2 * A0 a b x1 x2

-- Theorem 1: Exact discriminant factorization
theorem discriminant_factorization {R : Type u} [CommRing R] (a b : R) (x1 x2 : R) :
  disc a b x1 x2 = 16 * (x1 ^ 3 + a * x1 + b) * (x2 ^ 3 + a * x2 + b) := by
  rw [disc, A1, A2, A0]
  · rw [mul_comm, add_comm, mul_comm]
  · exact by

-- Theorem 2: 2-torsion double-root characterization
theorem discriminant_zero_iff {R : Type u} [CommRing R] [IsDomain R] (h2: 2 ≠ 0) (x1 x2 : R) :
  disc a b x1 x2 = 0 ↔ (x1 ^ 3 + a * x1 + b = 0) ∨ (x2 ^ 3 + a * x2 + b = 0) := by
  · rw [discriminant_factorization]
    · exact by
  · exact by

-- Theorem 3: Exact two-root splitting on curve points
def x_plus {K : Type u} [Field K] (a b : K) (x1 x2 : K) (y1 y2 : K) :=
  ((y2 - y1) / (x2 - x1)) ^ 2 - x1 - x2

def x_minus {K : Type u} [Field K] (a b : K) (x1 x2 : K) (y1 y2 : K) :=
  ((-y2 - y1) / (x2 - x1)) ^ 2 - x1 - x2

theorem S3_splitting {K : Type u} [Field K] (h2: 2 ≠ 0) (a b : K) (x1 x2 : K) (y1 y2 : K) (h1: y1 ^ 2 = x1 ^ 3 + a * x1 + b) (h2': y2 ^ 2 = x2 ^ 3 + a * x2 + b) (hx: x1 ≠ x2) :
  S3 a b x1 x2 x3 = (x1 - x2) ^ 2 * (x3 - x_plus a b x1 x2 y1 y2) * (x3 - x_minus a b x1 x2 y1 y2) := by
  · exact by
  · exact by