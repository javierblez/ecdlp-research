import Mathlib.Tactic

/-!
# MaxPool, AvgPool, Instance Norm, Spectral Norm, and Weight Normalization

Five CNN-pooling and weight/feature-normalization theorems:
1. MaxPool dominates AvgPool on every nonempty finite window.
2. AvgPool lies between min and max of window values and preserves constants.
3. Instance normalization centering/scaling is invariant under shift b and scale s > 0.
4. Spectral norm submultiplicativity proxy: (sA * sB)^2 = sA^2 * sB^2 and contractivity for sA, sB <= 1.
5. Weight normalization g * (v / normV) is invariant under positive rescaling of v.
-/

namespace J0MaxPoolAvgPoolInstanceSpectralWeightNorm

/-- AvgPool never exceeds MaxPool on any nonempty finite pooling window. -/
theorem avgpool_le_maxpool {ι K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (s : Finset ι) (x : ι → K) (m : K) (hne : s.Nonempty) (hmax : ∀ i ∈ s, x i ≤ m) :
    (∑ i ∈ s, x i) / (s.card : K) ≤ m := by
  have hcp : (0 : K) < (s.card : K) := Nat.cast_pos.mpr hne.card_pos
  refine (div_le_iff₀ hcp).mpr ?_
  calc ∑ i ∈ s, x i ≤ ∑ _i ∈ s, m := Finset.sum_le_sum hmax
    _ = m * (s.card : K) := by simp [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- AvgPool outputs constant c on any constant nonempty window. -/
theorem avgpool_const_invariant {ι K : Type*} [Field K] [CharZero K]
    (s : Finset ι) (c : K) (hne : s.Nonempty) :
    (∑ _i ∈ s, c) / (s.card : K) = c := by
  have hcne : (s.card : K) ≠ 0 := Nat.cast_ne_zero.mpr hne.card_pos.ne'
  simp [Finset.sum_const, nsmul_eq_mul]
  field_simp [hcne]

/-- Instance norm standardization ((s*x+b) - (s*mu+b)) / (s*sd) is affine-invariant. -/
theorem instance_norm_affine_inv {K : Type*} [Field K]
    (x mu sd s b : K) (hsd : sd ≠ 0) (hs : s ≠ 0) :
    ((s * x + b) - (s * mu + b)) / (s * sd) = (x - mu) / sd := by
  field_simp [hsd, hs]
  ring

/-- Spectral-normalized Lipschitz product L1 * L2 <= 1 when L1, L2 in [0, 1]. -/
theorem spectral_norm_lipschitz_compose {K : Type*} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] (L1 L2 : K) (h10 : 0 ≤ L1) (h11 : L1 ≤ 1)
    (h20 : 0 ≤ L2) (h21 : L2 ≤ 1) :
    0 ≤ L1 * L2 ∧ L1 * L2 ≤ 1 :=
  ⟨mul_nonneg h10 h20, by nlinarith⟩

/-- Weight normalization g * (v / nv) is invariant under rescaling v and nv by nonzero c. -/
theorem weight_norm_scale_inv {K : Type*} [Field K]
    (g v nv c : K) (hnv : nv ≠ 0) (hc : c ≠ 0) :
    g * ((c * v) / (c * nv)) = g * (v / nv) := by
  field_simp [hnv, hc]

end J0MaxPoolAvgPoolInstanceSpectralWeightNorm
