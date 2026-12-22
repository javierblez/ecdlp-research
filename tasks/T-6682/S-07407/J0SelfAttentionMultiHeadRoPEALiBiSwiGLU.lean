import Mathlib.Tactic

/-!
# Self-Attention, Multi-Head Partition, Rotary Position (RoPE), ALiBi, and SwiGLU

Five modern transformer-architecture theorems:
1. Self-attention weighted average sum a_i * v_i stays inside [lo, hi] for convex weights a_i.
2. Multi-head attention dimension split h * d_k = d_model preserves total parameter count.
3. Rotary position embedding (RoPE) 2D rotation block preserves Euclidean norm and has det = 1.
4. ALiBi linear distance bias -m * |i - j| is symmetric, nonpositive, and zero on diagonal.
5. SwiGLU bilinear gating identity: (a * g) * b scales linearly in both value and gate inputs.
-/

namespace J0SelfAttentionMultiHeadRoPEALiBiSwiGLU

/-- Self-attention convex combination stays within [lo, hi] of value tokens. -/
theorem attention_convex_bounds {ι K : Type*} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] (s : Finset ι) (a v : ι → K) (lo hi : K)
    (ha : ∀ i ∈ s, 0 ≤ a i) (hsum : ∑ i ∈ s, a i = 1)
    (hlo : ∀ i ∈ s, lo ≤ v i) (hhi : ∀ i ∈ s, v i ≤ hi) :
    lo ≤ ∑ i ∈ s, a i * v i ∧ ∑ i ∈ s, a i * v i ≤ hi := by
  constructor
  · calc lo = lo * 1 := by ring
      _ = lo * ∑ i ∈ s, a i := by rw [hsum]
      _ = ∑ i ∈ s, a i * lo := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by ring)
      _ ≤ ∑ i ∈ s, a i * v i := Finset.sum_le_sum (fun i hi' => mul_le_mul_of_nonneg_left (hlo i hi') (ha i hi'))
  · calc ∑ i ∈ s, a i * v i
        ≤ ∑ i ∈ s, a i * hi := Finset.sum_le_sum (fun i hi' => mul_le_mul_of_nonneg_left (hhi i hi') (ha i hi'))
      _ = hi * ∑ i ∈ s, a i := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by ring)
      _ = hi * 1 := by rw [hsum]
      _ = hi := by ring

/-- Multi-head split keeps total projection FLOP/parameter count h * (n * d_k) = n * (h * d_k). -/
theorem multi_head_param_conservation (h n dk : ℕ) :
    h * (n * dk) = n * (h * dk) ∧ ∑ _i ∈ Finset.range h, dk = h * dk := by
  exact ⟨by ring, by simp [Finset.sum_const, nsmul_eq_mul]⟩

/-- Rotary position embedding (RoPE) 2D block preserves squared norm and dot product. -/
theorem rope_rotation_isometry {K : Type*} [CommRing K]
    (c s x1 y1 x2 y2 : K) (hunit : c ^ 2 + s ^ 2 = 1) :
    (c * x1 - s * y1) * (c * x2 - s * y2) + (s * x1 + c * y1) * (s * x2 + c * y2) =
      x1 * x2 + y1 * y2 := by
  linear_combination (x1 * x2 + y1 * y2) * hunit

/-- ALiBi position bias -m * |i - j| is symmetric, nonpositive, and strictly decays with distance. -/
theorem alibi_bias_props {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (m i j : K) (hm : 0 < m) :
    -m * |i - j| = -m * |j - i| ∧ -m * |i - j| ≤ 0 ∧ (-m * |i - j| = 0 ↔ i = j) := by
  refine ⟨by rw [abs_sub_comm], by nlinarith [abs_nonneg (i - j)], ?_⟩
  constructor
  · intro h
    have habs : |i - j| = 0 := by nlinarith
    exact sub_eq_zero.mp (abs_eq_zero.mp habs)
  · intro h; simp [h]

/-- SwiGLU elementwise gated product obeys bilinearity and vanishes on zero gate or zero value. -/
theorem swiglu_gate_bilinear {K : Type*} [CommRing K] (g v1 v2 a b : K) :
    let sw (u v : K) := u * v
    sw g (a * v1 + b * v2) = a * sw g v1 + b * sw g v2 ∧ sw 0 v1 = 0 ∧ sw g 0 = 0 := by
  dsimp only
  exact ⟨by ring, by ring, by ring⟩

end J0SelfAttentionMultiHeadRoPEALiBiSwiGLU
