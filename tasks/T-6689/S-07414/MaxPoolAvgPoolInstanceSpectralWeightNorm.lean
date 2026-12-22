import Mathlib.Tactic

/-!
# MaxPool, AvgPool, Instance Norm, Spectral Norm, and Weight Normalization

Five CNN-pooling and weight/feature-normalization theorems:
1. AvgPool <= MaxPool on every nonempty finite window.
2. AvgPool preserves constant windows.
3. Instance norm affine invariance.
4. Spectral norm Lipschitz composition bound.
5. Weight normalization scale invariance.
-/

namespace MaxPoolAvgPoolInstanceSpectralWeightNorm

theorem avgpool_le_max {ι K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (s : Finset ι) (x : ι → K) (m : K) (hne : s.Nonempty) (hmax : ∀ i ∈ s, x i ≤ m) :
    (∑ i ∈ s, x i) / (s.card : K) ≤ m := by
  refine (div_le_iff₀ (Nat.cast_pos.mpr hne.card_pos)).mpr ?_
  calc ∑ i ∈ s, x i ≤ ∑ _i ∈ s, m := Finset.sum_le_sum hmax
    _ = m * (s.card : K) := by simp [Finset.sum_const, nsmul_eq_mul, mul_comm]

theorem avgpool_const {ι K : Type*} [Field K] [CharZero K]
    (s : Finset ι) (c : K) (hne : s.Nonempty) :
    (∑ _i ∈ s, c) / (s.card : K) = c := by
  have hcne : (s.card : K) ≠ 0 := Nat.cast_ne_zero.mpr hne.card_pos.ne'
  simp [Finset.sum_const, nsmul_eq_mul]; field_simp [hcne]

theorem instance_norm_inv {K : Type*} [Field K]
    (x mu sd s b : K) (hsd : sd ≠ 0) (hs : s ≠ 0) :
    ((s * x + b) - (s * mu + b)) / (s * sd) = (x - mu) / sd := by
  field_simp [hsd, hs]; ring

theorem spectral_lipschitz {K : Type*} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] (L1 L2 : K) (h10 : 0 ≤ L1) (h11 : L1 ≤ 1)
    (h20 : 0 ≤ L2) (h21 : L2 ≤ 1) :
    0 ≤ L1 * L2 ∧ L1 * L2 ≤ 1 :=
  ⟨mul_nonneg h10 h20, by nlinarith⟩

theorem weight_norm_inv {K : Type*} [Field K]
    (g v nv c : K) (hnv : nv ≠ 0) (hc : c ≠ 0) :
    g * ((c * v) / (c * nv)) = g * (v / nv) := by
  field_simp [hnv, hc]

end MaxPoolAvgPoolInstanceSpectralWeightNorm
