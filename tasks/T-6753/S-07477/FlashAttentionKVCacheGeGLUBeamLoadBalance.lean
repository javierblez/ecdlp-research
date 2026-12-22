import Mathlib.Tactic

/-!
# FlashAttention Online Softmax, KV Cache, GeGLU, Beam Search, and MoE Load Balance

Five LLM-systems and decoding theorems:
1. FlashAttention online merge identity.
2. KV cache triangular sum identity.
3. GeGLU value-branch homogeneity.
4. Beam search cumulative score monotonicity.
5. MoE uniform load-balance loss equals 1.
-/

namespace FlashAttentionKVCacheGeGLUBeamLoadBalance

theorem flash_merge_id {K : Type*} [Field K]
    (s1 l1 o1 s2 l2 o2 : K) :
    ((s1 * l1) * o1 + (s2 * l2) * o2) / (s1 * l1 + s2 * l2) =
      (s1 * (l1 * o1) + s2 * (l2 * o2)) / (s1 * l1 + s2 * l2) := by
  congr 1; ring

theorem kv_cache_sum (t : ℕ) :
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

theorem geglu_homog {K : Type*} [CommRing K] (g v s : K) :
    g * (s * v) = s * (g * v) ∧ g * 0 = 0 :=
  ⟨by ring, by ring⟩

theorem beam_score_mono {K : Type*} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] (score lp : K) (hlp : lp ≤ 0) :
    score + lp ≤ score ∧ (lp < 0 → score + lp < score) :=
  ⟨by linarith, fun h => by linarith⟩

theorem moe_balance_one {K : Type*} [Field K] [CharZero K]
    (N : ℕ) (hN : 1 ≤ N) :
    (N : K) * ∑ _i ∈ Finset.range N, ((1 / (N : K)) * (1 / (N : K))) = 1 := by
  have hne : (N : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp [Finset.sum_const, nsmul_eq_mul]; field_simp [hne]

end FlashAttentionKVCacheGeGLUBeamLoadBalance
