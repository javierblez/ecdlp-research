import Mathlib.Tactic

/-!
# Breusch-Pagan, White Test, Dickey-Fuller, Ljung-Box, and Newey-West

Five econometrics and time-series diagnostic theorems:
1. Breusch-Pagan LM statistic n * R^2 bounds and zero characterization.
2. White test monotonicity in sample size n and auxiliary R^2.
3. Dickey-Fuller reparameterization delta = phi - 1 unit-root equivalence.
4. Ljung-Box Q statistic nonnegativity and zero iff all autocorrelations vanish.
5. Newey-West Bartlett lag weight lies in (0, 1] and decreases strictly.
-/

namespace BreuschPaganWhiteADFLjungBoxNeweyWest

/-- Breusch-Pagan LM statistic n * R^2 lies in [0, n] and vanishes iff R^2 = 0. -/
theorem bp_lm_bounds {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (n r2 : K) (hn : 0 < n) (h0 : 0 ≤ r2) (h1 : r2 ≤ 1) :
    0 ≤ n * r2 ∧ n * r2 ≤ n ∧ (n * r2 = 0 ↔ r2 = 0) :=
  ⟨mul_nonneg hn.le h0, by nlinarith, by simp [hn.ne']⟩

/-- White test statistic n * R^2 is monotone in n and R^2. -/
theorem white_lm_mono {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (n1 n2 r1 r2 : K) (hn1 : 0 ≤ n1) (hnn : n1 ≤ n2) (hr1 : 0 ≤ r1) (hrr : r1 ≤ r2) :
    n1 * r1 ≤ n2 * r2 := by
  nlinarith

/-- Dickey-Fuller delta = phi - 1 preserves sign relative to unit root phi = 1. -/
theorem adf_unit_root {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (phi : K) :
    let delta := phi - 1
    (delta = 0 ↔ phi = 1) ∧ (delta < 0 ↔ phi < 1) ∧ (0 < delta ↔ 1 < phi) := by
  dsimp only
  exact ⟨⟨fun h => by linarith, fun h => by linarith⟩,
    ⟨fun h => by linarith, fun h => by linarith⟩,
    ⟨fun h => by linarith, fun h => by linarith⟩⟩

/-- Ljung-Box Q statistic is nonnegative and zero iff all rho k = 0. -/
theorem ljung_box_zero_iff {ι K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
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
    exact sq_eq_zero_iff.mp ((div_eq_zero_iff.mp (h k hk)).resolve_right (hd k hk).ne')
  · intro h k hk; simp [h k hk]

/-- Newey-West Bartlett weight 1 - l / (L + 1) lies in (0, 1] and strictly decays. -/
theorem newey_west_bartlett {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (l1 l2 L : K) (hl1 : 0 ≤ l1) (hlt : l1 < l2) (hL : l2 ≤ L) :
    let w (l : K) := 1 - l / (L + 1)
    0 < w l2 ∧ w l2 < w l1 ∧ w l1 ≤ 1 := by
  dsimp only
  have hd : 0 < L + 1 := by linarith
  exact ⟨by linarith [(div_lt_one hd).mpr (by linarith : l2 < L + 1)],
    by linarith [div_lt_div_of_pos_right hlt hd],
    by linarith [div_nonneg hl1 hd.le]⟩

end BreuschPaganWhiteADFLjungBoxNeweyWest
