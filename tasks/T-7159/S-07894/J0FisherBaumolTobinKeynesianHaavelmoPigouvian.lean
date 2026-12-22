import Mathlib.Tactic

/-!
# Fisher Equation, Baumol-Tobin, Keynesian Multiplier, Haavelmo, and Pigouvian Tax

Five monetary-economics and public-finance theorems:
1. Fisher real-interest identity (1 + r) * (1 + pi) = 1 + i implies i = r + pi + r * pi.
2. Baumol-Tobin money-demand cost squared inequality (b * Y / M + i * M / 2)^2 >= 2 * b * Y * i.
3. Keynesian multiplier 1 / (1 - c) > 1 iff 0 < c < 1 (marginal propensity to consume).
4. Haavelmo balanced-budget multiplier identity: 1 / (1 - c) - c / (1 - c) = 1.
5. Pigouvian optimal tax aligns private marginal cost c + t with social marginal cost c + e.
-/

namespace J0FisherBaumolTobinKeynesianHaavelmoPigouvian

/-- Exact Fisher equation: (1 + r) * (1 + pi) = 1 + i iff i = r + pi + r * pi. -/
theorem fisher_exact_iff {K : Type*} [CommRing K] (i r pi : K) :
    (1 + r) * (1 + pi) = 1 + i ↔ i = r + pi + r * pi :=
  ⟨fun h => by linear_combination -h, fun h => by linear_combination -h⟩

/-- Baumol-Tobin cash-management cost satisfies (b * Y / M + i * M / 2)^2 >= 2 * b * Y * i. -/
theorem baumol_tobin_sq_lb {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (b Y i M : K) (hM : M ≠ 0) :
    2 * b * Y * i ≤ (b * Y / M + i * M / 2) ^ 2 := by
  have hd : 0 ≤ (b * Y / M - i * M / 2) ^ 2 := sq_nonneg _
  have hid : (b * Y / M + i * M / 2) ^ 2 - (b * Y / M - i * M / 2) ^ 2 = 2 * b * Y * i := by
    field_simp [hM]
    ring
  linarith

/-- Keynesian spending multiplier 1 / (1 - c) exceeds 1 when 0 < c < 1. -/
theorem keynesian_multiplier_gt_one {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (c : K) (h0 : 0 < c) (h1 : c < 1) :
    1 < 1 / (1 - c) :=
  (one_lt_div (by linarith)).mpr (by linarith)

/-- Haavelmo balanced-budget theorem: spending minus tax multiplier equals 1. -/
theorem haavelmo_unit_multiplier {K : Type*} [Field K] (c : K) (hc : 1 - c ≠ 0) :
    1 / (1 - c) - c / (1 - c) = 1 := by
  rw [← sub_div, div_self hc]

/-- Pigouvian tax internalizes externality e iff t = e. -/
theorem pigouvian_tax_iff {K : Type*} [CommRing K] (c t e : K) :
    c + t = c + e ↔ t = e :=
  ⟨fun h => by linear_combination h, fun h => by rw [h]⟩

end J0FisherBaumolTobinKeynesianHaavelmoPigouvian
