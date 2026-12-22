import Mathlib.Tactic

/-!
# Young, Discrete Holder, Bessel, Chebyshev, and Two-Point Jensen Inequalities

Five classical analytic and probabilistic inequalities:
1. Weighted Young inequality for eps > 0.
2. Discrete Holder inequality at (2, 2).
3. Bessel residual projection bound.
4. Discrete Chebyshev tail bound.
5. Two-point Jensen inequality for x^2.
-/

namespace YoungHolderBesselChebyshevJensen

theorem young_eps_ineq {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (a b eps : K) (heps : 0 < eps) :
    a * b ≤ (eps / 2) * a ^ 2 + (1 / (2 * eps)) * b ^ 2 := by
  have hdiff : ((eps / 2) * a ^ 2 + (1 / (2 * eps)) * b ^ 2) - a * b =
      (eps * a - b) ^ 2 / (2 * eps) := by
    field_simp [heps.ne']; ring
  linarith [div_nonneg (sq_nonneg (eps * a - b)) (by linarith : (0 : K) ≤ 2 * eps)]

theorem holder_two_two {ι K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (s : Finset ι) (f g : ι → K) :
    (∑ i ∈ s, f i * g i) ^ 2 ≤ (∑ i ∈ s, f i ^ 2) * (∑ i ∈ s, g i ^ 2) :=
  Finset.sum_mul_sq_le_sq_mul_sq s f g

theorem bessel_proj_le {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (normSq projSq : K) (hres : 0 ≤ normSq - projSq) :
    projSq ≤ normSq := by
  linarith

theorem chebyshev_tail {ι K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (s A : Finset ι) (x : ι → K) (t : K) (ht : 0 ≤ t)
    (hsub : A ⊆ s) (hA : ∀ i ∈ A, t ≤ |x i|) :
    t ^ 2 * (A.card : K) ≤ ∑ i ∈ s, x i ^ 2 := by
  calc t ^ 2 * (A.card : K)
      = ∑ _i ∈ A, t ^ 2 := by simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ ∑ i ∈ A, x i ^ 2 := by
          apply Finset.sum_le_sum; intro i hi
          have hti : t ≤ |x i| := hA i hi
          rw [← sq_abs (x i)]; nlinarith
    _ ≤ ∑ i ∈ s, x i ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => sq_nonneg _)

theorem jensen_sq_two {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (w x y : K) (hw0 : 0 ≤ w) (hw1 : w ≤ 1) :
    (w * x + (1 - w) * y) ^ 2 ≤ w * x ^ 2 + (1 - w) * y ^ 2 := by
  have hdiff : (w * x ^ 2 + (1 - w) * y ^ 2) - (w * x + (1 - w) * y) ^ 2 =
      w * (1 - w) * (x - y) ^ 2 := by ring
  linarith [mul_nonneg (mul_nonneg hw0 (sub_nonneg.mpr hw1)) (sq_nonneg (x - y))]

end YoungHolderBesselChebyshevJensen
