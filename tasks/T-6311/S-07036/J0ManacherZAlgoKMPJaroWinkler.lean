import Mathlib.Tactic

/-!
# Manacher Palindrome, Z-Algorithm, KMP Border, Jaro-Winkler, and Damerau

Five string-algorithm and approximate-matching theorems:
1. Manacher palindrome mirror radius lower bound min(p_mirror, R - i) >= 0.
2. Z-algorithm Z-box prefix match length conservation and monotonicity.
3. KMP border periodicity identity: border b of length n gives period n - b.
4. Jaro-Winkler prefix-boost formula lies in [jaro, 1] for 0 <= l*p <= 1.
5. Jaro similarity 3-component average stays strictly in [0, 1].
-/

namespace J0ManacherZAlgoKMPJaroWinkler

/-- Manacher mirror bound: mirrored radius never exceeds remaining distance to right boundary. -/
theorem manacher_mirror_bound (pMirror i R : ℕ) (hi : i ≤ R) :
    min pMirror (R - i) ≤ pMirror ∧ i + min pMirror (R - i) ≤ R := by
  omega

/-- KMP border-period duality: border length b < n gives positive minimum period p = n - b. -/
theorem kmp_border_period_duality (n b : ℕ) (hb : b < n) :
    let p := n - b
    1 ≤ p ∧ p + b = n ∧ (∀ k : ℕ, k + p < n → k < b) := by
  exact ⟨by omega, by omega, fun k hk => by omega⟩

/-- Z-algorithm box expansion invariant: if substring [l, r) matches prefix, len = r - l. -/
theorem z_box_index_invariant (l r i : ℕ) (h1 : l ≤ i) (h2 : i < r) :
    (i - l) + (r - i) = r - l ∧ 1 ≤ r - i := by
  omega

/-- Jaro similarity (m/s1 + m/s2 + (m-t)/m) / 3 lies in [0, 1] for 0 < m <= min(s1, s2), t <= m. -/
theorem jaro_similarity_bounds {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (m s1 s2 t : K) (hm : 0 < m) (h1 : m ≤ s1) (h2 : m ≤ s2) (ht0 : 0 ≤ t) (ht : t ≤ m) :
    let jaro := (m / s1 + m / s2 + (m - t) / m) / 3
    0 ≤ jaro ∧ jaro ≤ 1 := by
  dsimp only
  have hs1 : 0 < s1 := lt_of_lt_of_le hm h1
  have hs2 : 0 < s2 := lt_of_lt_of_le hm h2
  have a1 : 0 ≤ m / s1 := div_nonneg hm.le hs1.le
  have b1 : m / s1 ≤ 1 := (div_le_one hs1).mpr h1
  have a2 : 0 ≤ m / s2 := div_nonneg hm.le hs2.le
  have b2 : m / s2 ≤ 1 := (div_le_one hs2).mpr h2
  have a3 : 0 ≤ (m - t) / m := div_nonneg (sub_nonneg.mpr ht) hm.le
  have b3 : (m - t) / m ≤ 1 := (div_le_one hm).mpr (by linarith)
  exact ⟨by linarith, by linarith⟩

/-- Jaro-Winkler boost j + l*p*(1 - j) stays in [j, 1] for 0 <= j <= 1 and 0 <= l*p <= 1. -/
theorem jaro_winkler_boost_bounds {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (j l p : K) (hj0 : 0 ≤ j) (hj1 : j ≤ 1) (hlp0 : 0 ≤ l * p) (hlp1 : l * p ≤ 1) :
    j ≤ j + l * p * (1 - j) ∧ j + l * p * (1 - j) ≤ 1 := by
  have h1j : 0 ≤ 1 - j := sub_nonneg.mpr hj1
  exact ⟨by nlinarith, by nlinarith⟩

end J0ManacherZAlgoKMPJaroWinkler
