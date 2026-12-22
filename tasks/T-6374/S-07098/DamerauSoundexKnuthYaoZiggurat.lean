import Mathlib.Tactic

/-!
# Damerau-Levenshtein, Soundex, Knuth-Yao, Ziggurat, and Aho-Corasick

Five string-distance, phonetic, sampling, and automata theorems:
1. Damerau adjacent transposition involution.
2. Knuth-Yao dyadic coin-flip tree sum = 1.
3. Ziggurat horizontal layer area decomposition.
4. Aho-Corasick failure-link depth drop termination bound.
5. Soundex fixed 4-character padding length invariant.
-/

namespace DamerauSoundexKnuthYaoZiggurat

theorem damerau_swap_idem {α : Type*} (a b : α) : Prod.swap (Prod.swap (a, b)) = (a, b) := rfl

theorem knuth_yao_sum_one {K : Type*} [Field K] [CharZero K] (k : ℕ) :
    ∑ _i ∈ Finset.range (2 ^ k), ((1 : K) / 2 ^ k) = 1 := by
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hne : (2 : K) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
  push_cast
  field_simp [hne]

theorem ziggurat_area_split {K : Type*} [CommRing K] (xp xc yc yn : K) :
    xc * (yn - yc) + (xp - xc) * (yn - yc) = xp * (yn - yc) := by ring

theorem aho_corasick_depth_drop (d1 d2 : ℕ) (h : d1 < d2) : d1 ≤ d2 - 1 ∧ 1 ≤ d2 := by omega

theorem soundex_len_four (n : ℕ) :
    ((List.replicate n (0 : ℕ) ++ List.replicate 4 0).take 4).length = 4 := by
  simp [List.length_take]

end DamerauSoundexKnuthYaoZiggurat
