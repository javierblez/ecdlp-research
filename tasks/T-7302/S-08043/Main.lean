import Mathlib

namespace ECDLP.R348J0

/-- The 3-division polynomial factor on a j = 0 curve E_b : y^2 = x^3 + b. -/
def psi3 {R : Type*} [CommRing R] (b x : R) : R :=
  3 * x * (x ^ 3 + 4 * b)

/-- Non-zero-x 3-torsion branch on E_b : y^2 = x^3 + b.
    If x^3 = -4b and y^2 = x^3 + b, then y^2 = -3b and (3x^2)^2 = 12xy^2. -/
theorem H2 {R : Type*} [CommRing R] (b x y : R)
    (hx : x ^ 3 = -4 * b) (hy : y ^ 2 = x ^ 3 + b) :
    y ^ 2 = -3 * b ∧ (3 * x ^ 2) ^ 2 = 12 * x * y ^ 2 := by
  have hy3 : y ^ 2 = -3 * b := by
    rw [hy, hx]
    ring
  refine ⟨hy3, ?_⟩
  rw [hy3]
  calc
    (3 * x ^ 2) ^ 2 = 9 * x * x ^ 3 := by ring
    _ = 9 * x * (-4 * b) := by rw [hx]
    _ = 12 * x * (-3 * b) := by ring

/-- The x = 0 3-torsion branch on E_b : y^2 = x^3 + b. -/
theorem H2_x0_branch {R : Type*} [CommRing R] (b x y : R)
    (hx : x = 0) (hy : y ^ 2 = x ^ 3 + b) :
    y ^ 2 = b ∧ (3 * x ^ 2) ^ 2 = 12 * x * y ^ 2 := by
  subst hx
  constructor
  · rw [hy]; ring
  · ring

/-- Whenever omega^2 + omega + 1 = 0 in a commutative ring R, -3 is a square: (2*omega + 1)^2 = -3. -/
theorem neg_three_eq_sq_of_omega {R : Type*} [CommRing R] (ω : R)
    (hω : ω ^ 2 + ω + 1 = 0) :
    (2 * ω + 1) ^ 2 = -3 := by
  linear_combination 4 * hω

/-- Over a field K containing a primitive cube root of unity omega (omega^2 + omega + 1 = 0)
    with char(K) != 3, -3*b is a square if and only if b is a square. -/
theorem isSquare_neg_three_mul_iff {K : Type*} [Field K] (ω b : K)
    (hω : ω ^ 2 + ω + 1 = 0) (h3 : (3 : K) ≠ 0) :
    IsSquare (-3 * b) ↔ IsSquare b := by
  have hsq : (2 * ω + 1) ^ 2 = -3 := neg_three_eq_sq_of_omega ω hω
  have hne : 2 * ω + 1 ≠ 0 := by
    intro hz
    have hneg3 : (-3 : K) = 0 := by
      rw [← hsq, hz]
      ring
    apply h3
    linear_combination -hneg3
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨s / (2 * ω + 1), ?_⟩
    have hmul : s / (2 * ω + 1) * (s / (2 * ω + 1)) = (s * s) / (2 * ω + 1) ^ 2 := by
      rw [div_mul_div_comm, ← pow_two (2 * ω + 1)]
    rw [hmul, ← hs, hsq, eq_div_iff (neg_ne_zero.mpr h3)]
    ring
  · rintro ⟨r, hr⟩
    refine ⟨(2 * ω + 1) * r, ?_⟩
    calc
      -3 * b = (2 * ω + 1) ^ 2 * (r * r) := by rw [hsq, hr]
      _ = ((2 * ω + 1) * r) * ((2 * ω + 1) * r) := by ring

/-- Full algebraic Legendre criterion for 3-torsion existence on E_b over a field K
    with omega^2 + omega + 1 = 0 and char(K) != 3:
    E_b(K) has an affine point with psi3(b, x) = 0 if and only if b is a square in K. -/
theorem exists_psi3_point_iff_isSquare {K : Type*} [Field K] (ω b : K)
    (hω : ω ^ 2 + ω + 1 = 0) (h3 : (3 : K) ≠ 0) :
    (∃ x y : K, y ^ 2 = x ^ 3 + b ∧ psi3 b x = 0) ↔ IsSquare b := by
  constructor
  · rintro ⟨x, y, hy, hpsi⟩
    unfold psi3 at hpsi
    have hmul : (3 : K) * (x * (x ^ 3 + 4 * b)) = 0 := by
      rw [← mul_assoc]
      exact hpsi
    have hfac : x = 0 ∨ x ^ 3 + 4 * b = 0 := by
      rcases mul_eq_zero.mp hmul with h30 | hrest
      · exact False.elim (h3 h30)
      · exact mul_eq_zero.mp hrest
    rcases hfac with hx0 | hx3
    · refine ⟨y, ?_⟩
      have hb : y ^ 2 = b := (H2_x0_branch b x y hx0 hy).1
      rw [← pow_two]
      exact hb.symm
    · have hx3' : x ^ 3 = -4 * b := by linear_combination hx3
      have hneg3 : y ^ 2 = -3 * b := (H2 b x y hx3' hy).1
      have hsq_neg3 : IsSquare (-3 * b) := ⟨y, by rw [← pow_two]; exact hneg3.symm⟩
      exact (isSquare_neg_three_mul_iff ω b hω h3).mp hsq_neg3
  · rintro ⟨y, hy⟩
    refine ⟨0, y, ?_, ?_⟩
    · rw [hy]; ring
    · unfold psi3; ring

end ECDLP.R348J0
