import Mathlib.Tactic

/-!
# Breusch-Pagan, White Test, Dickey-Fuller, Ljung-Box, and Newey-West

Five econometrics and time-series diagnostic theorems:
1. Breusch-Pagan LM statistic n * R^2 lies in [0, n] and vanishes iff R^2 = 0.
2. White heteroskedasticity statistic n * R^2 scales linearly in sample size n.
3. Augmented Dickey-Fuller unit-root identity: phi = 1 iff delta = phi - 1 = 0.
4. Ljung-Box Q statistic sum rho_k^2 / (n - k) is nonnegative and zero iff all rho_k = 0.
5. Newey-West Bartlett lag kernel w_l = 1 - l / (L + 1) lies in (0, 1] and decays linearly.
-/

namespace J0BreuschPaganWhiteADFLLjungBoxNeweyWest

/-- Breusch-Pagan LM statistic n * R^2 stays in [0, n] and vanishes iff R^2 = 0. -/
theorem breusch_pagan_lm_bounds {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (n r2 : K) (hn : 0 < n) (h0 : 0 ≤ r2) (h1 : r2 ≤ 1) :
    0 ≤ n * r2 ∧ n * r2 ≤ n ∧ (n * r2 = 0 ↔ r2 = 0) := by
  refine ⟨mul_nonneg hn.le h0, by nlinarith, ?_⟩
  simp [hn.ne']

/-- White test statistic n * R^2 is monotone in both sample size n and auxiliary R^2. -/
theorem white_test_monotone {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (n1 n2 r1 r2 : K) (hn1 : 0 ≤ n1) (hnn : n1 ≤ n2) (hr1 : 0 ≤ r1) (hrr : r1 ≤ r2) :
    n1 * r1 ≤ n2 * r2 := by
  nlinarith

/-- Dickey-Fuller reparameterization delta = phi - 1 maps unit root phi = 1 to delta = 0. -/
theorem dickey_fuller_unit_root {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (phi : K) :
    let delta := phi - 1
    (delta = 0 ↔ phi = 1) ∧ (delta < 0 ↔ phi < 1) ∧ (0 < delta ↔ 1 < phi) := by
  dsimp only
  exact ⟨⟨fun h => by linarith, fun h => by linarith⟩,
    ⟨fun h => by linarith, fun h => by linarith⟩,
    ⟨fun h => by linarith, fun h => by linarith⟩⟩

/-- Ljung-Box Q statistic is nonnegative and vanishes iff all sample autocorrelations vanish. -/
theorem ljung_box_q_zero_iff {ι K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (s : Finset ι) (rho denom : ι → K) (hd : ∀ k ∈ s, 0 < denom k)
    (n : K) (hn : 0 < n) :
    let Q := n * (n + 2) * ∑ k ∈ s, rho k ^ 2 / denom k
    0 ≤ Q ∧ (Q = 0 ↔ ∀ k ∈ s, rho k = 0) := by
  dsimp only
  have hc : 0 < n * (n + 2) := mul_pos hn (by linarith)
  have hnn : ∀ k ∈ s, 0 ≤ rho k ^ 2 / denom k := fun k hk =>
    div_nonneg (sq_nonneg _) (hd k hk).le
  refine ⟨mul_nonneg hc.le (Finset.sum_nonneg hnn), ?_⟩
  rw [mul_eq_zero, or_iff_right hc.ne', Finset.sum_eq_zero_iff_of_nonneg hnn]
  constructor
  · intro h k hk
    have hsq : rho k ^ 2 = 0 := (div_eq_zero_iff.mp (h k hk)).resolve_right (hd k hk).ne'
    exact sq_eq_zero_iff.mp hsq
  · intro h k hk; simp [h k hk]

/-- Newey-West Bartlett lag weight 1 - l / (L + 1) lies in (0, 1] and strictly decreases in l. -/
theorem newey_west_bartlett_kernel {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (l1 l2 L : K) (hl1 : 0 ≤ l1) (hlt : l1 < l2) (hL : l2 ≤ L) :
    let w (l : K) := 1 - l / (L + 1)
    0 < w l2 ∧ w l2 < w l1 ∧ w l1 ≤ 1 := by
  dsimp only
  have hd : 0 < L + 1 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · have : l2 / (L + 1) < 1 := (div_lt_one hd).mpr (by linarith)
    linarith
  · have : l1 / (L + 1) < l2 / (L + 1) := div_lt_div_of_pos_right hlt hd
    linarith
  · have : 0 ≤ l1 / (L + 1) := div_nonneg hl1 hd.le
    linarith

end J0BreuschPaganWhiteADFLLjungBoxNeweyWest
