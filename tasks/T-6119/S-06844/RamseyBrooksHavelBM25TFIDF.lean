import Mathlib.Tactic

/-!
# Ramsey R(3,3), Brooks Bound, Havel-Hakimi, BM25 Saturation, and TF-IDF

Five combinatorics, graph-theory, and information-retrieval theorems:
1. Ramsey R(3,3) pigeonhole split of 5 edges into 2 colors.
2. Brooks greedy coloring free-color existence within Delta + 1 colors.
3. Havel-Hakimi parity invariance under degree elimination.
4. BM25 term-frequency saturation monotonicity and fixed point at f = 1.
5. TF-IDF ratio N / df >= 1 for 0 < df <= N.
-/

namespace RamseyBrooksHavelBM25TFIDF

/-- Ramsey R(3,3) pigeonhole step: red + blue = 5 forces at least 3 of one color. -/
theorem ramsey_pigeonhole_five (red blue : ℕ) (h : red + blue = 5) :
    3 ≤ red ∨ 3 ≤ blue := by
  omega

/-- Greedy/Brooks coloring guarantees an available color among Delta + 1 colors. -/
theorem brooks_free_color (delta used : ℕ) (h : used ≤ delta) : used < delta + 1 := by
  omega

/-- Havel-Hakimi degree-sum parity survives removing d and decrementing d neighbors. -/
theorem havel_hakimi_even (S d : ℕ) (heven : Even S) (hd : 2 * d ≤ S) : Even (S - 2 * d) := by
  rcases heven with ⟨k, rfl⟩
  exact ⟨k - d, by omega⟩

/-- BM25 term-frequency saturation is monotone in f, bounded by k1 + 1, and fixes 1. -/
theorem bm25_saturation {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (k1 f1 f2 : K) (hk : 0 < k1) (hf1 : 0 ≤ f1) (hlt : f1 < f2) :
    let bm (f : K) := f * (k1 + 1) / (f + k1)
    0 ≤ bm f1 ∧ bm f1 < k1 + 1 ∧ bm f1 < bm f2 ∧ bm 1 = 1 := by
  dsimp only
  have hd1 : 0 < f1 + k1 := by linarith
  have hd2 : 0 < f2 + k1 := by linarith
  refine ⟨div_nonneg (mul_nonneg hf1 (by linarith)) hd1.le, ?_, ?_, ?_⟩
  · rw [div_lt_iff₀ hd1]; nlinarith [mul_pos hk (show 0 < k1 + 1 by linarith)]
  · rw [div_lt_div_iff₀ hd1 hd2]
    nlinarith [mul_pos (mul_pos hk (show 0 < k1 + 1 by linarith)) (sub_pos.mpr hlt)]
  · field_simp [show (1 : K) + k1 ≠ 0 by linarith]
    ring

/-- TF-IDF inverse document ratio N / df >= 1 whenever 0 < df <= N. -/
theorem tfidf_ge_one {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (N df : K) (hdf : 0 < df) (hle : df ≤ N) : 1 ≤ N / df :=
  (one_le_div hdf).mpr hle

end RamseyBrooksHavelBM25TFIDF
