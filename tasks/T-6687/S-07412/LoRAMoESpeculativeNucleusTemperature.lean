import Mathlib.Tactic

/-!
# LoRA Rank Bound, Mixture of Experts, Speculative Decoding, Nucleus Sampling, Temperature

Five LLM-efficiency and decoding theorems:
1. LoRA factorization savings.
2. Mixture-of-Experts convex gate blend bounds.
3. Speculative decoding acceptance probability in [0, 1].
4. Nucleus top-p renormalization boosts retained probability.
5. Temperature scaling preserves logit ordering for T > 0.
-/

namespace LoRAMoESpeculativeNucleusTemperature

theorem lora_param_bound (m n r : ℕ) (h : r * (m + n) < m * n) :
    r * m + r * n < m * n := by
  linarith

theorem moe_gate_bounds {ι K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (s : Finset ι) (g e : ι → K) (lo hi : K)
    (hg : ∀ i ∈ s, 0 ≤ g i) (hsum : ∑ i ∈ s, g i = 1)
    (hlo : ∀ i ∈ s, lo ≤ e i) (hhi : ∀ i ∈ s, e i ≤ hi) :
    lo ≤ ∑ i ∈ s, g i * e i ∧ ∑ i ∈ s, g i * e i ≤ hi := by
  constructor
  · calc lo = lo * ∑ i ∈ s, g i := by rw [hsum, mul_one]
      _ = ∑ i ∈ s, g i * lo := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by ring)
      _ ≤ ∑ i ∈ s, g i * e i := Finset.sum_le_sum (fun i hi' => mul_le_mul_of_nonneg_left (hlo i hi') (hg i hi'))
  · calc ∑ i ∈ s, g i * e i
        ≤ ∑ i ∈ s, g i * hi := Finset.sum_le_sum (fun i hi' => mul_le_mul_of_nonneg_left (hhi i hi') (hg i hi'))
      _ = hi * ∑ i ∈ s, g i := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by ring)
      _ = hi := by rw [hsum, mul_one]

theorem spec_decode_accept {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (p q : K) (hp : 0 ≤ p) (hq : 0 < q) :
    0 ≤ min 1 (p / q) ∧ min 1 (p / q) ≤ 1 :=
  ⟨le_min (by norm_num) (div_nonneg hp hq.le), min_le_left _ _⟩

theorem nucleus_boost {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (p mass : K) (hp : 0 ≤ p) (hm0 : 0 < mass) (hm1 : mass ≤ 1) :
    p ≤ p / mass ∧ (mass = 1 → p / mass = p) :=
  ⟨(le_div_iff₀ hm0).mpr (by nlinarith), fun h => by simp [h]⟩

theorem temp_scale_order {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (z1 z2 T : K) (hT : 0 < T) :
    z1 / T < z2 / T ↔ z1 < z2 :=
  div_lt_div_iff_of_pos_right hT

end LoRAMoESpeculativeNucleusTemperature
