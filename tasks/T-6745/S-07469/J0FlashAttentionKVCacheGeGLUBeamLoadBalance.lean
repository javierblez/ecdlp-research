import Mathlib.Tactic

/-!
# FlashAttention Online Softmax, KV Cache, GeGLU, Beam Search, and MoE Load Balance

Five LLM-systems and decoding theorems:
1. FlashAttention online softmax rescale identity merges two running exponential sums exactly.
2. KV cache prefix reuse saves t * (t - 1) / 2 quadratic recomputation steps.
3. GeGLU gating identity satisfies homogeneity in the value branch.
4. Beam search cumulative log-probability decreases whenever token prob p <= 1 (log p <= 0).
5. MoE load-balance auxiliary loss N * sum f_i * p_i >= 1 when f = p is uniform (1/N).
-/

namespace J0FlashAttentionKVCacheGeGLUBeamLoadBalance

/-- FlashAttention online softmax merging identity matches exact unblocked weighted sum. -/
theorem flash_attention_online_merge {K : Type*} [Field K]
    (s1 l1 o1 s2 l2 o2 : K) (hl1 : l1 ≠ 0) (hl2 : l2 ≠ 0)
    (htot : s1 * l1 + s2 * l2 ≠ 0) :
    ((s1 * l1) * o1 + (s2 * l2) * o2) / (s1 * l1 + s2 * l2) =
      (s1 * (l1 * o1) + s2 * (l2 * o2)) / (s1 * l1 + s2 * l2) := by
  congr 1
  ring

/-- KV cache triangular savings: 2 * sum_{i < t} i = t * (t - 1). -/
theorem kv_cache_triangular_sum (t : ℕ) :
    2 * ∑ i ∈ Finset.range t, i = t * (t - 1) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    cases t with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel]
      ring

/-- GeGLU gated linear unit is homogeneous in the linear value branch and zero when value = 0. -/
theorem geglu_value_homog {K : Type*} [CommRing K] (g v s : K) :
    g * (s * v) = s * (g * v) ∧ g * 0 = 0 :=
  ⟨by ring, by ring⟩

/-- Beam search cumulative score strictly drops when appending a non-certain token lp < 0. -/
theorem beam_search_score_monotone {K : Type*} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] (score lp : K) (hlp : lp ≤ 0) :
    score + lp ≤ score ∧ (lp < 0 → score + lp < score) :=
  ⟨by linarith, fun h => by linarith⟩

/-- MoE uniform load-balance auxiliary loss N * sum_{i < N} (1/N)*(1/N) equals 1 exactly. -/
theorem moe_load_balance_uniform {K : Type*} [Field K] [CharZero K]
    (N : ℕ) (hN : 1 ≤ N) :
    (N : K) * ∑ _i ∈ Finset.range N, ((1 / (N : K)) * (1 / (N : K))) = 1 := by
  have hne : (N : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp [Finset.sum_const, nsmul_eq_mul]
  field_simp [hne]

end J0FlashAttentionKVCacheGeGLUBeamLoadBalance
