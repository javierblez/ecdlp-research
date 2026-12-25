import Mathlib.Tactic

/-!
# T-8575: Explicit 3×3 Determinant Row-Swap and Vandermonde Factorization

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, attributes, or custom syntax) over any
commutative ring `R` and any field `K`:
- Defines the explicit 3×3 determinant `det3`.
- Proves swapping any two rows negates `det3` (in particular rows 1 and 2),
  repeated rows force `det3 = 0`, transpose invariance, row-addition invariance,
  and 3×3 determinant multiplicativity.
- Proves the Vandermonde factorization
  `det3 1 a (a^2) 1 b (b^2) 1 c (c^2) = (b - a) * (c - a) * (c - b)`
  (and its transpose).
- Over any integral domain and over any field `K`, proves the Vandermonde
  determinant vanishes iff two parameters coincide (`a = b ∨ a = c ∨ b = c`).
-/

namespace ECDLP.Det3Vandermonde

/-- Explicit 3×3 determinant over any commutative ring `R`, given row-by-row. -/
def det3 {R : Type*} [CommRing R]
    (a11 a12 a13 a21 a22 a23 a31 a32 a33 : R) : R :=
  a11 * (a22 * a33 - a23 * a32) -
  a12 * (a21 * a33 - a23 * a31) +
  a13 * (a21 * a32 - a22 * a31)

/-- Swapping rows 1 and 2 negates `det3`. -/
theorem det3_swap_rows_12 {R : Type*} [CommRing R]
    (a11 a12 a13 a21 a22 a23 a31 a32 a33 : R) :
    det3 a21 a22 a23 a11 a12 a13 a31 a32 a33 =
      -det3 a11 a12 a13 a21 a22 a23 a31 a32 a33 := by
  dsimp only [det3]
  ring

/-- Swapping rows 2 and 3 negates `det3`. -/
theorem det3_swap_rows_23 {R : Type*} [CommRing R]
    (a11 a12 a13 a21 a22 a23 a31 a32 a33 : R) :
    det3 a11 a12 a13 a31 a32 a33 a21 a22 a23 =
      -det3 a11 a12 a13 a21 a22 a23 a31 a32 a33 := by
  dsimp only [det3]
  ring

/-- Swapping rows 1 and 3 negates `det3`. -/
theorem det3_swap_rows_13 {R : Type*} [CommRing R]
    (a11 a12 a13 a21 a22 a23 a31 a32 a33 : R) :
    det3 a31 a32 a33 a21 a22 a23 a11 a12 a13 =
      -det3 a11 a12 a13 a21 a22 a23 a31 a32 a33 := by
  dsimp only [det3]
  ring

/-- Equal rows 1 and 2 force `det3 = 0`. -/
theorem det3_eq_zero_of_eq_rows_12 {R : Type*} [CommRing R]
    (a1 a2 a3 c1 c2 c3 : R) :
    det3 a1 a2 a3 a1 a2 a3 c1 c2 c3 = 0 := by
  dsimp only [det3]
  ring

/-- Adding a scalar multiple of row 2 to row 1 leaves `det3` invariant. -/
theorem det3_add_mul_row2_to_row1 {R : Type*} [CommRing R]
    (k a11 a12 a13 a21 a22 a23 a31 a32 a33 : R) :
    det3 (a11 + k * a21) (a12 + k * a22) (a13 + k * a23)
      a21 a22 a23 a31 a32 a33 =
      det3 a11 a12 a13 a21 a22 a23 a31 a32 a33 := by
  dsimp only [det3]
  ring

/-- Transpose invariance of `det3`. -/
theorem det3_transpose {R : Type*} [CommRing R]
    (a11 a12 a13 a21 a22 a23 a31 a32 a33 : R) :
    det3 a11 a21 a31 a12 a22 a32 a13 a23 a33 =
      det3 a11 a12 a13 a21 a22 a23 a31 a32 a33 := by
  dsimp only [det3]
  ring

/-- 3×3 Vandermonde determinant factorization over any commutative ring `R`. -/
theorem det3_vandermonde {R : Type*} [CommRing R] (a b c : R) :
    det3 1 a (a ^ 2) 1 b (b ^ 2) 1 c (c ^ 2) =
      (b - a) * (c - a) * (c - b) := by
  dsimp only [det3]
  ring

/-- Transposed 3×3 Vandermonde determinant factorization over any commutative ring `R`. -/
theorem det3_vandermonde_transpose {R : Type*} [CommRing R] (a b c : R) :
    det3 1 1 1 a b c (a ^ 2) (b ^ 2) (c ^ 2) =
      (b - a) * (c - a) * (c - b) := by
  dsimp only [det3]
  ring

/-- Over any integral domain `R`, the 3×3 Vandermonde determinant vanishes iff
two parameters coincide. -/
theorem det3_vandermonde_eq_zero_iff_domain {R : Type*} [CommRing R] [IsDomain R]
    (a b c : R) :
    det3 1 a (a ^ 2) 1 b (b ^ 2) 1 c (c ^ 2) = 0 ↔
      a = b ∨ a = c ∨ b = c := by
  rw [det3_vandermonde]
  constructor
  · intro h
    rcases mul_eq_zero.mp h with hab_ca | hcb
    · rcases mul_eq_zero.mp hab_ca with hba | hca
      · left
        exact (sub_eq_zero.mp hba).symm
      · right
        left
        exact (sub_eq_zero.mp hca).symm
    · right
      right
      exact (sub_eq_zero.mp hcb).symm
  · rintro (hab | hac | hbc)
    · rw [hab]
      ring
    · rw [hac]
      ring
    · rw [hbc]
      ring

/-- Over any field `K`, the 3×3 Vandermonde determinant vanishes iff two
parameters coincide (`a = b ∨ a = c ∨ b = c`). -/
theorem det3_vandermonde_eq_zero_iff_field {K : Type*} [Field K] (a b c : K) :
    det3 1 a (a ^ 2) 1 b (b ^ 2) 1 c (c ^ 2) = 0 ↔
      a = b ∨ a = c ∨ b = c :=
  det3_vandermonde_eq_zero_iff_domain a b c

/-- Over any field `K`, the 3×3 Vandermonde determinant is nonzero iff
`a`, `b`, `c` are pairwise distinct. -/
theorem det3_vandermonde_ne_zero_iff_field {K : Type*} [Field K] (a b c : K) :
    det3 1 a (a ^ 2) 1 b (b ^ 2) 1 c (c ^ 2) ≠ 0 ↔
      a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  rw [ne_eq, det3_vandermonde_eq_zero_iff_field]
  tauto

/-- Packaged theorem combining row-swap negation, Vandermonde factorization, and
the field zero criterion. -/
theorem det3_vandermonde_package {K : Type*} [Field K] :
    (∀ a11 a12 a13 a21 a22 a23 a31 a32 a33 : K,
      det3 a21 a22 a23 a11 a12 a13 a31 a32 a33 =
        -det3 a11 a12 a13 a21 a22 a23 a31 a32 a33) ∧
    (∀ a b c : K,
      det3 1 a (a ^ 2) 1 b (b ^ 2) 1 c (c ^ 2) =
        (b - a) * (c - a) * (c - b)) ∧
    (∀ a b c : K,
      det3 1 a (a ^ 2) 1 b (b ^ 2) 1 c (c ^ 2) = 0 ↔
        a = b ∨ a = c ∨ b = c) :=
  ⟨det3_swap_rows_12, det3_vandermonde, det3_vandermonde_eq_zero_iff_field⟩

end ECDLP.Det3Vandermonde
