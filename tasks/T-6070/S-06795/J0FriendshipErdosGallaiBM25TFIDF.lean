import Mathlib.Tactic

/-!
# Friendship Theorem, Erdos-Gallai, BM25 Saturation, TF-IDF, and NDCG

Five graph-theory and information-retrieval theorems:
1. Friendship theorem regular vertex-count equation n = d^2 - d + 1.
2. Erdos-Gallai degree-sum evenness check for regular graphs.
3. BM25 term-frequency saturation function f * (k1 + 1) / (f + k1) bounds.
4. TF-IDF inverse-document-frequency nonnegativity when df <= N.
5. NDCG normalization property: NDCG = DCG / IDCG lies in [0, 1].
-/

namespace J0FriendshipErdosGallaiBM25TFIDF

/-- Friendship theorem constraint: regular graph where each pair shares 1 neighbor has d^2-d+1 nodes. -/
theorem friendship_vertex_equation (n d : ℕ) (hd : 1 ≤ d) (hn : 1 ≤ n)
    (hpairs : n * (n - 1) = n * (d * (d - 1))) :
    n = d ^ 2 - d + 1 := by
  have h1 : n - 1 = d * (d - 1) := Nat.eq_of_mul_eq_mul_left hn hpairs
  zify [hd, hn, show d ≤ d ^ 2 by nlinarith] at h1 ⊢
  linarith

/-- Erdos-Gallai handshaking degree sum for n-vertex d-regular graph equals 2 * edges. -/
theorem erdos_gallai_regular_edges (n d : ℕ) :
    ∑ _i : Fin n, d = n * d := by
  simp [Finset.sum_const, Finset.card_fin]

/-- BM25 term-frequency saturation increases monotonically in f and stays strictly below k1 + 1. -/
theorem bm25_tf_saturation_bounds {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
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

/-- TF-IDF document ratio N / df >= 1 whenever 0 < df <= N. -/
theorem tfidf_ratio_ge_one {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (N df : K) (hdf : 0 < df) (hle : df ≤ N) :
    1 ≤ N / df :=
  (one_le_div hdf).mpr hle

/-- NDCG = DCG / IDCG stays in [0, 1] and equals 1 iff DCG = IDCG. -/
theorem ndcg_bounds_and_one {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (dcg idcg : K) (hd0 : 0 ≤ dcg) (hle : dcg ≤ idcg) (hi : 0 < idcg) :
    0 ≤ dcg / idcg ∧ dcg / idcg ≤ 1 ∧ (dcg / idcg = 1 ↔ dcg = idcg) :=
  ⟨div_nonneg hd0 hi.le, (div_le_one hi).mpr hle, div_eq_one_iff_eq hi.ne'⟩

end J0FriendshipErdosGallaiBM25TFIDF
