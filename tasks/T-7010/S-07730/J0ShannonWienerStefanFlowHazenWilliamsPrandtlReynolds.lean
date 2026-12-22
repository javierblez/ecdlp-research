import Mathlib.Tactic

/-!
# Shannon-Wiener, Stefan Flow, Hazen-Williams, Prandtl Mixing, and Reynolds Stress

Five ecology-entropy, mass-transfer, hydraulics, and turbulence theorems:
1. Shannon-Wiener quadratic proxy sum p_i * (1 - p_i) is nonnegative on [0, 1].
2. Stefan flow mass-transfer factor D * c / L * ln_ratio grows strictly with concentration c.
3. Hazen-Williams head loss ratio k * L * q / d grows strictly with flow rate q.
4. Prandtl mixing-length eddy viscosity lm^2 * |du/dy| is nonnegative and zero iff lm = 0 or du/dy = 0.
5. Reynolds shear stress -rho * cov(u', v') is bounded by Cauchy-Schwarz: (sum u_i v_i)^2 <= (sum u_i^2)(sum v_i^2).
-/

namespace J0ShannonWienerStefanFlowHazenWilliamsPrandtlReynolds

/-- Shannon-Wiener linear-surrogate term sum p_i * (1 - p_i) >= 0 for p_i in [0, 1]. -/
theorem shannon_wiener_proxy_nonneg {ι K : Type*} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] (s : Finset ι) (p : ι → K)
    (h0 : ∀ i ∈ s, 0 ≤ p i) (h1 : ∀ i ∈ s, p i ≤ 1) :
    0 ≤ ∑ i ∈ s, p i * (1 - p i) :=
  Finset.sum_nonneg fun i hi => mul_nonneg (h0 i hi) (by linarith [h1 i hi])

/-- Stefan flow mass-transfer flux D * c * r / L grows strictly with molar density c. -/
theorem stefan_flow_mono {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (D c1 c2 r L : K) (hD : 0 < D) (hc : c1 < c2) (hr : 0 < r) (hL : 0 < L) :
    D * c1 * r / L < D * c2 * r / L := by
  have h1 : D * c1 < D * c2 := mul_lt_mul_of_pos_left hc hD
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right h1 hr) hL

/-- Hazen-Williams head loss factor k * L * q / d strictly grows with pipe length L. -/
theorem hazen_williams_length_mono {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (k L1 L2 q d : K) (hk : 0 < k) (hL : L1 < L2) (hq : 0 < q) (hd : 0 < d) :
    k * L1 * q / d < k * L2 * q / d := by
  have h1 : k * L1 < k * L2 := mul_lt_mul_of_pos_left hL hk
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right h1 hq) hd

/-- Prandtl mixing-length eddy viscosity lm^2 * |g| >= 0 vanishes iff lm = 0 or g = 0. -/
theorem prandtl_mixing_zero_iff {K : Type*} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] (lm g : K) :
    0 ≤ lm ^ 2 * |g| ∧ (lm ^ 2 * |g| = 0 ↔ lm = 0 ∨ g = 0) := by
  refine ⟨mul_nonneg (sq_nonneg lm) (abs_nonneg g), ?_⟩
  rw [mul_eq_zero, sq_eq_zero_iff, abs_eq_zero]

/-- Reynolds stress correlation satisfies Cauchy-Schwarz (sum u_i v_i)^2 <= (sum u_i^2)(sum v_i^2). -/
theorem reynolds_stress_cs {ι K : Type*} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] (s : Finset ι) (u v : ι → K) :
    (∑ i ∈ s, u i * v i) ^ 2 ≤ (∑ i ∈ s, u i ^ 2) * ∑ i ∈ s, v i ^ 2 :=
  Finset.sum_mul_sq_le_sq_mul_sq s u v

end J0ShannonWienerStefanFlowHazenWilliamsPrandtlReynolds
