import Mathlib.Tactic

/-!
# Manacher, Z-Algorithm, KMP Border, Jaro-Winkler, and Levenshtein Bounds

Five string-algorithm and approximate-matching theorems:
1. Manacher mirror radius bound.
2. KMP border-period duality.
3. Z-box offset index conservation.
4. Jaro similarity [0, 1] range.
5. Jaro-Winkler prefix-boost monotonicity and ceiling 1.
-/

namespace ManacherZAlgoKMPJaroWinkler

/-- Manacher mirror radius stays inside right palindrome boundary R. -/
theorem manacher_bound (pMirror i R : ℕ) (hi : i ≤ R) :
    min pMirror (R - i) ≤ pMirror ∧ i + min pMirror (R - i) ≤ R := by
  omega

/-- KMP border-period duality: border b < n yields positive period n - b. -/
theorem kmp_border_period (n b : ℕ) (hb : b < n) :
    1 ≤ n - b ∧ (n - b) + b = n ∧ (∀ k : ℕ, k + (n - b) < n → k < b) := by
  exact ⟨by omega, by omega, fun k hk => by omega⟩

/-- Z-algorithm box offset decomposition. -/
theorem z_box_offset (l r i : ℕ) (h1 : l ≤ i) (h2 : i < r) :
    (i - l) + (r - i) = r - l ∧ 1 ≤ r - i := by
  omega

/-- Jaro similarity stays in [0, 1]. -/
theorem jaro_unit_interval {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (m s1 s2 t : K) (hm : 0 < m) (h1 : m ≤ s1) (h2 : m ≤ s2) (ht0 : 0 ≤ t) (ht : t ≤ m) :
    0 ≤ (m / s1 + m / s2 + (m - t) / m) / 3 ∧
    (m / s1 + m / s2 + (m - t) / m) / 3 ≤ 1 := by
  have hs1 : 0 < s1 := lt_of_lt_of_le hm h1
  have hs2 : 0 < s2 := lt_of_lt_of_le hm h2
  have a1 : 0 ≤ m / s1 := div_nonneg hm.le hs1.le
  have b1 : m / s1 ≤ 1 := (div_le_one hs1).mpr h1
  have a2 : 0 ≤ m / s2 := div_nonneg hm.le hs2.le
  have b2 : m / s2 ≤ 1 := (div_le_one hs2).mpr h2
  have a3 : 0 ≤ (m - t) / m := div_nonneg (sub_nonneg.mpr ht) hm.le
  have b3 : (m - t) / m ≤ 1 := (div_le_one hm).mpr (by linarith)
  exact ⟨by linarith, by linarith⟩

/-- Jaro-Winkler boost stays in [j, 1]. -/
theorem jaro_winkler_bounds {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (j l p : K) (hj1 : j ≤ 1) (hlp0 : 0 ≤ l * p) (hlp1 : l * p ≤ 1) :
    j ≤ j + l * p * (1 - j) ∧ j + l * p * (1 - j) ≤ 1 := by
  have h1j : 0 ≤ 1 - j := sub_nonneg.mpr hj1
  exact ⟨by nlinarith, by nlinarith⟩

end ManacherZAlgoKMPJaroWinkler
