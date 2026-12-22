import Mathlib.Tactic

/-!
# Fisher Equation, Baumol-Tobin, Keynesian Multiplier, Haavelmo, and Pigouvian Tax

Five monetary-economics and public-finance theorems:
1. Exact Fisher interest identity iff.
2. Baumol-Tobin squared cost lower bound.
3. Keynesian multiplier exceeds 1.
4. Haavelmo unit balanced-budget multiplier.
5. Pigouvian tax alignment iff.
-/

namespace FisherBaumolTobinKeynesianHaavelmoPigouvian

theorem fisher_iff {K : Type*} [CommRing K] (i r pi : K) :
    (1 + r) * (1 + pi) = 1 + i ↔ i = r + pi + r * pi :=
  ⟨fun h => by linear_combination -h, fun h => by linear_combination -h⟩

theorem bt_sq_lb {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (b Y i M : K) (hM : M ≠ 0) : 2 * b * Y * i ≤ (b * Y / M + i * M / 2) ^ 2 := by
  have hd : 0 ≤ (b * Y / M - i * M / 2) ^ 2 := sq_nonneg _
  have hid : (b * Y / M + i * M / 2) ^ 2 - (b * Y / M - i * M / 2) ^ 2 = 2 * b * Y * i := by
    field_simp [hM]; ring
  linarith

theorem keynesian_gt {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (c : K) (h0 : 0 < c) (h1 : c < 1) : 1 < 1 / (1 - c) :=
  (one_lt_div (by linarith)).mpr (by linarith)

theorem haavelmo_one {K : Type*} [Field K] (c : K) (hc : 1 - c ≠ 0) :
    1 / (1 - c) - c / (1 - c) = 1 := by
  rw [← sub_div, div_self hc]

theorem pigouvian_iff {K : Type*} [CommRing K] (c t e : K) : c + t = c + e ↔ t = e :=
  ⟨fun h => by linear_combination h, fun h => by rw [h]⟩

end FisherBaumolTobinKeynesianHaavelmoPigouvian
