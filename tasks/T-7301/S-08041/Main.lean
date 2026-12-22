import Mathlib

namespace ECDLP.R348J0

/-- The 3-division polynomial factor on a j = 0 curve E_b : y^2 = x^3 + b. -/
def psi3 {R : Type*} [CommRing R] (b x : R) : R :=
  3 * x * (x ^ 3 + 4 * b)

/-- Core doubling fixed-point polynomial identity for E_b : y^2 = x^3 + b. -/
theorem H1 {R : Type*} [CommRing R] (b x y : R) (hy : y ^ 2 = x ^ 3 + b) :
    (3 * x ^ 2) ^ 2 - 12 * x * y ^ 2 = -psi3 b x := by
  unfold psi3
  rw [hy]
  ring

/-- Expanded form of H1 directly displaying -3x(x^3 + 4b). -/
theorem H1_expanded {R : Type*} [CommRing R] (b x y : R) (hy : y ^ 2 = x ^ 3 + b) :
    (3 * x ^ 2) ^ 2 - 12 * x * y ^ 2 = -(3 * x * (x ^ 3 + 4 * b)) :=
  H1 b x y hy

/-- Zero-locus equivalence for the cleared-denominator doubling equation. -/
theorem H1_zero_iff {R : Type*} [CommRing R] (b x y : R) (hy : y ^ 2 = x ^ 3 + b) :
    (3 * x ^ 2) ^ 2 = 12 * x * y ^ 2 ↔ psi3 b x = 0 := by
  have h := H1 b x y hy
  constructor
  · intro heq
    have hneg : -psi3 b x = 0 := by
      rw [← h, heq, sub_self]
    exact neg_eq_zero.mp hneg
  · intro hpsi
    have hsub : (3 * x ^ 2) ^ 2 - 12 * x * y ^ 2 = 0 := by
      rw [h, hpsi, neg_zero]
    exact sub_eq_zero.mp hsub

/-- Every root of psi3(b, x) = 0 on E_b (b != 0, char != 3) is non-2-torsion (y != 0). -/
theorem psi3_zero_implies_y_ne_zero {K : Type*} [Field K] (b x y : K)
    (hy : y ^ 2 = x ^ 3 + b) (hb : b ≠ 0) (h3 : (3 : K) ≠ 0) (hpsi : psi3 b x = 0) :
    y ≠ 0 := by
  intro hy0
  have hzero : x ^ 3 + b = 0 := by
    rw [← hy, hy0]
    ring
  unfold psi3 at hpsi
  have hfac : x = 0 ∨ x ^ 3 + 4 * b = 0 := by
    have hmul : (3 : K) * (x * (x ^ 3 + 4 * b)) = 0 := by
      rw [← mul_assoc]
      exact hpsi
    rcases mul_eq_zero.mp hmul with h30 | hrest
    · exact False.elim (h3 h30)
    · exact mul_eq_zero.mp hrest
  rcases hfac with hx0 | hx3
  · rw [hx0] at hzero
    apply hb
    linear_combination hzero
  · have h3b : (3 : K) * b = 0 := by
      linear_combination hx3 - hzero
    rcases mul_eq_zero.mp h3b with h30 | hb0
    · exact h3 h30
    · exact hb hb0

/-- Over any field of characteristic != 2, a non-2-torsion point P = (x, y) on E_b
    satisfies x(2P) = x if and only if psi3(b, x) = 0. -/
theorem doubling_x_fixed_iff_psi3_zero {K : Type*} [Field K] (b x y : K)
    (hy : y ^ 2 = x ^ 3 + b) (h2 : (2 : K) ≠ 0) (hy0 : y ≠ 0) :
    (3 * x ^ 2 / (2 * y)) ^ 2 - 2 * x = x ↔ psi3 b x = 0 := by
  have hden : (2 * y) ^ 2 ≠ 0 := pow_ne_zero 2 (mul_ne_zero h2 hy0)
  rw [← H1_zero_iff b x y hy]
  constructor
  · intro hx2
    have hq : (3 * x ^ 2) ^ 2 / (2 * y) ^ 2 = 3 * x := by
      have h1 : (3 * x ^ 2 / (2 * y)) ^ 2 = 3 * x := by
        linear_combination hx2
      rwa [div_pow] at h1
    have hm : (3 * x ^ 2) ^ 2 = 3 * x * (2 * y) ^ 2 := (div_eq_iff hden).mp hq
    linear_combination hm
  · intro heq
    have hq : (3 * x ^ 2) ^ 2 / (2 * y) ^ 2 = 3 * x := by
      rw [div_eq_iff hden]
      linear_combination heq
    rw [div_pow]
    linear_combination hq

/-- If psi3(b, x) = 0 on E_b with char != 2, 3 and b != 0, then the affine doubling
    formulas give 2P = (x, -y) = -P, i.e., exact order 3. -/
theorem doubling_gives_neg_of_psi3_zero {K : Type*} [Field K] (b x y : K)
    (hy : y ^ 2 = x ^ 3 + b) (hb : b ≠ 0) (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
    (hpsi : psi3 b x = 0) :
    let lam := 3 * x ^ 2 / (2 * y)
    let x2 := lam ^ 2 - 2 * x
    let y2 := lam * (x - x2) - y
    y ≠ 0 ∧ x2 = x ∧ y2 = -y := by
  have hy0 : y ≠ 0 := psi3_zero_implies_y_ne_zero b x y hy hb h3 hpsi
  have hx2 : (3 * x ^ 2 / (2 * y)) ^ 2 - 2 * x = x :=
    (doubling_x_fixed_iff_psi3_zero b x y hy h2 hy0).mpr hpsi
  refine ⟨hy0, hx2, ?_⟩
  simp only [hx2, sub_self, mul_zero, zero_sub]

end ECDLP.R348J0
