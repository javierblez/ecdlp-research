import Mathlib.Tactic

/-!
# Shannon-Wiener, Stefan Flow, Hazen-Williams, Prandtl Mixing, and Reynolds Stress

Five ecology-entropy, mass-transfer, hydraulics, and turbulence theorems:
1. Shannon-Wiener surrogate nonnegativity.
2. Stefan flow concentration monotonicity.
3. Hazen-Williams length monotonicity.
4. Prandtl eddy viscosity zero iff.
5. Reynolds shear stress Cauchy-Schwarz bound.
-/

namespace ShannonWienerStefanFlowHazenWilliamsPrandtlReynolds

theorem shannon_proxy_nonneg {ι K : Type*} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] (s : Finset ι) (p : ι → K)
    (h0 : ∀ i ∈ s, 0 ≤ p i) (h1 : ∀ i ∈ s, p i ≤ 1) :
    0 ≤ ∑ i ∈ s, p i * (1 - p i) :=
  Finset.sum_nonneg fun i hi => mul_nonneg (h0 i hi) (by linarith [h1 i hi])

theorem stefan_mono {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (D c1 c2 r L : K) (hD : 0 < D) (hc : c1 < c2) (hr : 0 < r) (hL : 0 < L) :
    D * c1 * r / L < D * c2 * r / L :=
  div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hc hD) hr) hL

theorem hazen_williams_mono {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (k L1 L2 q d : K) (hk : 0 < k) (hL : L1 < L2) (hq : 0 < q) (hd : 0 < d) :
    k * L1 * q / d < k * L2 * q / d :=
  div_lt_div_of_pos_right (mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left hL hk) hq) hd

theorem prandtl_zero_iff {K : Type*} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] (lm g : K) :
    0 ≤ lm ^ 2 * |g| ∧ (lm ^ 2 * |g| = 0 ↔ lm = 0 ∨ g = 0) := by
  refine ⟨mul_nonneg (sq_nonneg lm) (abs_nonneg g), ?_⟩
  rw [mul_eq_zero, sq_eq_zero_iff, abs_eq_zero]

theorem reynolds_cs {ι K : Type*} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] (s : Finset ι) (u v : ι → K) :
    (∑ i ∈ s, u i * v i) ^ 2 ≤ (∑ i ∈ s, u i ^ 2) * ∑ i ∈ s, v i ^ 2 :=
  Finset.sum_mul_sq_le_sq_mul_sq s u v

end ShannonWienerStefanFlowHazenWilliamsPrandtlReynolds
