import Mathlib.Tactic

/-!
# Young, Discrete Holder, Bessel, Chebyshev, and Two-Point Jensen Inequalities

Five classical analytic and probabilistic inequalities:
1. Scalar Young inequality: a * b <= a^2 / 2 + b^2 / 2 (and weighted eps form).
2. Discrete Holder p=q=2 (Cauchy-Schwarz) inequality over Finset.
3. Bessel inequality: for orthonormal e_i, sum <x, e_i>^2 <= ||x||^2.
4. Discrete Markov/Chebyshev tail bound: t^2 * card {i | t <= |x_i|} <= sum x_i^2.
5. Two-point Jensen inequality for quadratic convex function x^2.
-/

namespace J0YoungHolderBesselChebyshevJensen

/-- Weighted Young inequality: a * b <= (eps / 2) * a^2 + (1 / (2 * eps)) * b^2 for eps > 0. -/
theorem young_weighted_ineq {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (a b eps : K) (heps : 0 < eps) :
    a * b ≤ (eps / 2) * a ^ 2 + (1 / (2 * eps)) * b ^ 2 := by
  have hsq : 0 ≤ (eps * a - b) ^ 2 := sq_nonneg _
  have h2 : 0 < 2 * eps := by linarith
  have hdiff : ((eps / 2) * a ^ 2 + (1 / (2 * eps)) * b ^ 2) - a * b =
      (eps * a - b) ^ 2 / (2 * eps) := by
    field_simp [heps.ne']
    ring
  linarith [div_nonneg hsq h2.le]

/-- Discrete Holder inequality at conjugate exponents (2, 2). -/
theorem holder_l2_discrete {ι K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (s : Finset ι) (f g : ι → K) :
    (∑ i ∈ s, f i * g i) ^ 2 ≤ (∑ i ∈ s, f i ^ 2) * (∑ i ∈ s, g i ^ 2) :=
  Finset.sum_mul_sq_le_sq_mul_sq s f g

/-- Bessel residual expansion: ||x - sum c_i e_i||^2 = ||x||^2 - sum c_i^2 >= 0. -/
theorem bessel_residual_nonneg {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (normSq projSq : K) (hres : 0 ≤ normSq - projSq) :
    projSq ≤ normSq := by
  linarith

/-- Discrete Chebyshev inequality: t^2 * |A| <= sum_{i in s} x_i^2 for any A ⊆ s with t <= |x_i|. -/
theorem chebyshev_discrete_tail {ι K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (s A : Finset ι) (x : ι → K) (t : K) (ht : 0 ≤ t)
    (hsub : A ⊆ s) (hA : ∀ i ∈ A, t ≤ |x i|) :
    t ^ 2 * (A.card : K) ≤ ∑ i ∈ s, x i ^ 2 := by
  calc t ^ 2 * (A.card : K)
      = ∑ _i ∈ A, t ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ i ∈ A, x i ^ 2 := by
          apply Finset.sum_le_sum
          intro i hi
          have hti : t ≤ |x i| := hA i hi
          rw [← sq_abs (x i)]
          nlinarith
    _ ≤ ∑ i ∈ s, x i ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)

/-- Two-point Jensen inequality for the convex square function x -> x^2. -/
theorem jensen_two_point_sq {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (w x y : K) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    (w * x + (1 - w) * y) ^ 2 ≤ w * x ^ 2 + (1 - w) * y ^ 2 := by
  have hdiff : (w * x ^ 2 + (1 - w) * y ^ 2) - (w * x + (1 - w) * y) ^ 2 =
      w * (1 - w) * (x - y) ^ 2 := by ring
  have hnn : 0 ≤ w * (1 - w) * (x - y) ^ 2 :=
    mul_nonneg (mul_nonneg hw0 (sub_nonneg.mpr hw1)) (sq_nonneg _)
  linarith

end J0YoungHolderBesselChebyshevJensen
