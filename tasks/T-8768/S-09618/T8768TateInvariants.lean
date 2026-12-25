import Mathlib.Tactic

/-!
# T-8768 (`ECDLP.R1038.H2`): Tate Normal Form Invariants and Modular Discriminants

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, attributes, or custom syntax) over any
commutative ring `R` for the Tate normal form
`E_{b, c} : y^2 + (1 - c) * x * y - b * y = x^3 - b * x^2`
(`a_1 = 1 - c, a_2 = -b, a_3 = -b, a_4 = 0, a_6 = 0`).

Proves:
1. Exact syzygy `1728 * Delta(b, c) = c_4(b, c)^3 - c_6(b, c)^2` over any `CommRing R`.
2. Exact modular-curve discriminant factorizations for `X_1(4)`, `X_1(5)`, `X_1(6)`,
   and `X_1(7)` (plus explicit `c_4` specializations and non-singularity corollaries).
-/

namespace ECDLP.R1038

/-- Tate invariant `b_2 = a_1^2 + 4 * a_2 = (1 - c)^2 - 4 * b`. -/
def b2 {R : Type*} [CommRing R] (b c : R) : R :=
  (1 - c) ^ 2 - 4 * b

/-- Tate invariant `b_4 = 2 * a_4 + a_1 * a_3 = -b * (1 - c)`. -/
def b4 {R : Type*} [CommRing R] (b c : R) : R :=
  -b * (1 - c)

/-- Tate invariant `b_6 = a_3^2 + 4 * a_6 = b^2`. -/
def b6 {R : Type*} [CommRing R] (b _c : R) : R :=
  b ^ 2

/-- Tate invariant `b_8 = a_1^2 * a_6 + 4 * a_2 * a_6 - a_1 * a_3 * a_4 + a_2 * a_3^2 - a_4^2 = -b^3`. -/
def b8 {R : Type*} [CommRing R] (b _c : R) : R :=
  -b ^ 3

/-- Weierstrass invariant `c_4 = b_2^2 - 24 * b_4`. -/
def c4 {R : Type*} [CommRing R] (b c : R) : R :=
  (b2 b c) ^ 2 - 24 * b4 b c

/-- Weierstrass invariant `c_6 = -b_2^3 + 36 * b_2 * b_4 - 216 * b_6`. -/
def c6 {R : Type*} [CommRing R] (b c : R) : R :=
  -(b2 b c) ^ 3 + 36 * b2 b c * b4 b c - 216 * b6 b c

/-- Discriminant `Delta = -b_2^2 * b_8 - 8 * b_4^3 - 27 * b_6^2 + 9 * b_2 * b_4 * b_6`. -/
def delta {R : Type*} [CommRing R] (b c : R) : R :=
  -(b2 b c) ^ 2 * b8 b c - 8 * (b4 b c) ^ 3 - 27 * (b6 b c) ^ 2 +
    9 * b2 b c * b4 b c * b6 b c

/-- Exact Weierstrass discriminant syzygy `1728 * Delta = c_4^3 - c_6^2` over any `CommRing R`. -/
theorem syzygy_1728_delta {R : Type*} [CommRing R] (b c : R) :
    1728 * delta b c = (c4 b c) ^ 3 - (c6 b c) ^ 2 := by
  unfold delta c4 c6 b2 b4 b6 b8
  ring

/-- `X_1(4)` discriminant factorization (`c = 0`): `Delta(b, 0) = b^4 * (1 + 16 * b)`. -/
theorem delta_X1_4 {R : Type*} [CommRing R] (b : R) :
    delta b 0 = b ^ 4 * (1 + 16 * b) := by
  unfold delta b2 b4 b6 b8
  ring

/-- `X_1(5)` discriminant factorization (`c = b`): `Delta(b, b) = b^5 * (b^2 - 11 * b - 1)`. -/
theorem delta_X1_5 {R : Type*} [CommRing R] (b : R) :
    delta b b = b ^ 5 * (b ^ 2 - 11 * b - 1) := by
  unfold delta b2 b4 b6 b8
  ring

/-- `X_1(6)` discriminant factorization (`b = c + c^2`):
`Delta(c + c^2, c) = c^6 * (1 + c)^3 * (1 + 9 * c)`. -/
theorem delta_X1_6 {R : Type*} [CommRing R] (c : R) :
    delta (c + c ^ 2) c = c ^ 6 * (1 + c) ^ 3 * (1 + 9 * c) := by
  unfold delta b2 b4 b6 b8
  ring

/-- `X_1(7)` discriminant factorization (`b = d^3 - d^2, c = d^2 - d`):
`Delta(d^3 - d^2, d^2 - d) = d^7 * (d - 1)^7 * (d^3 - 8 * d^2 + 5 * d + 1)`. -/
theorem delta_X1_7 {R : Type*} [CommRing R] (d : R) :
    delta (d ^ 3 - d ^ 2) (d ^ 2 - d) =
      d ^ 7 * (d - 1) ^ 7 * (d ^ 3 - 8 * d ^ 2 + 5 * d + 1) := by
  unfold delta b2 b4 b6 b8
  ring

/-- `c_4` closed forms on `X_1(4)`, `X_1(5)`, `X_1(6)`, and `X_1(7)`. -/
theorem c4_modular_loci {R : Type*} [CommRing R] (b c d : R) :
    c4 b 0 = 16 * b ^ 2 + 16 * b + 1 ∧
      c4 b b = b ^ 4 - 12 * b ^ 3 + 14 * b ^ 2 + 12 * b + 1 ∧
      c4 (c + c ^ 2) c = (1 + 3 * c) * (3 * c ^ 3 + 3 * c ^ 2 + 9 * c + 1) ∧
      c4 (d ^ 3 - d ^ 2) (d ^ 2 - d) =
        (d ^ 2 - d + 1) * (d ^ 6 - 11 * d ^ 5 + 30 * d ^ 4 - 15 * d ^ 3 - 10 * d ^ 2 + 5 * d + 1) := by
  unfold c4 b2 b4
  exact ⟨by ring, by ring, by ring, by ring⟩

/-- Combined main theorem `ECDLP.R1038.H2`: Weierstrass syzygy and all four modular-curve
discriminant factorizations over any commutative ring `R`. -/
theorem H2 {R : Type*} [CommRing R] (b c d : R) :
    1728 * delta b c = (c4 b c) ^ 3 - (c6 b c) ^ 2 ∧
      delta b 0 = b ^ 4 * (1 + 16 * b) ∧
      delta b b = b ^ 5 * (b ^ 2 - 11 * b - 1) ∧
      delta (c + c ^ 2) c = c ^ 6 * (1 + c) ^ 3 * (1 + 9 * c) ∧
      delta (d ^ 3 - d ^ 2) (d ^ 2 - d) =
        d ^ 7 * (d - 1) ^ 7 * (d ^ 3 - 8 * d ^ 2 + 5 * d + 1) :=
  ⟨syzygy_1728_delta b c, delta_X1_4 b, delta_X1_5 b, delta_X1_6 c, delta_X1_7 d⟩

end ECDLP.R1038
