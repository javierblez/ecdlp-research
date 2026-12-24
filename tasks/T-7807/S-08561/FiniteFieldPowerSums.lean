import Mathlib

namespace FiniteFieldPowerSums


/-- The zeroth power sum over `ZMod p` is `p = 0`. -/
theorem sum_pow_zero_eq_zero {p : ℕ} [Fact p.Prime] :
    (∑ x : ZMod p, x ^ 0) = 0 := by
  simp [ZMod.card p]

/-- Unit-group power sum in `ZMod p`: equals `-1` iff `p - 1` divides the
exponent, and `0` otherwise. -/
theorem sum_pow_units_eq {p : ℕ} [Fact p.Prime] (k : ℕ) :
    (∑ x : (ZMod p)ˣ, ((x : ZMod p) ^ k)) =
      if (p - 1) ∣ k then (-1 : ZMod p) else 0 := by
  have h := FiniteField.sum_pow_units (K := ZMod p) k
  simpa [ZMod.card p] using h

/-- For `k < p - 1`, the sum of `k`-th powers over all of `ZMod p` vanishes. -/
theorem sum_pow_lt_card_sub_one_eq_zero {p : ℕ} [Fact p.Prime] {k : ℕ}
    (hk : k < p - 1) :
    (∑ x : ZMod p, x ^ k) = 0 := by
  have h := FiniteField.sum_pow_lt_card_sub_one (K := ZMod p) k (by simpa [ZMod.card p] using hk)
  simpa [ZMod.card p] using h

/-- For positive `k` divisible by `p - 1`, the sum of `k`-th powers over all
of `ZMod p` is `-1`. -/
theorem sum_pow_all_of_dvd {p : ℕ} [Fact p.Prime] {k : ℕ}
    (hk0 : 0 < k) (hdvd : (p - 1) ∣ k) :
    (∑ x : ZMod p, x ^ k) = (-1 : ZMod p) := by
  have hsum : (∑ x ∈ Finset.univ \ {(0 : ZMod p)}, x ^ k) =
      ∑ x : ZMod p, x ^ k := by
    rw [(Finset.sum_sdiff_eq_sub (s₁ := {(0 : ZMod p)}) (s₂ := Finset.univ)
      (Finset.singleton_subset_iff.mpr (Finset.mem_univ (0 : ZMod p))))]
    simp [zero_pow hk0.ne']
  have hunits : (∑ x ∈ Finset.univ \ {(0 : ZMod p)}, x ^ k) =
      ∑ u : (ZMod p)ˣ, ((u : ZMod p) ^ k) := by
    symm
    refine Finset.sum_bij (fun u _ => (u : ZMod p)) ?_ ?_ ?_ ?_
    · intro u _
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [u.ne_zero]⟩
    · intro u _ v _ huv
      exact Units.ext huv
    · intro x hx
      have hx0 : x ≠ 0 := by
        intro h0
        exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_singleton.mpr h0)
      exact ⟨Units.mk0 x hx0, Finset.mem_univ _, rfl⟩
    · intro u _
      rfl
  rw [← hsum, hunits, sum_pow_units_eq, ite_eq_left hdvd]

/-- For positive `k` not divisible by `p - 1`, the sum of `k`-th powers over
all of `ZMod p` is `0`. -/
theorem sum_pow_all_of_not_dvd {p : ℕ} [Fact p.Prime] {k : ℕ}
    (hk0 : 0 < k) (hndvd : ¬ (p - 1) ∣ k) :
    (∑ x : ZMod p, x ^ k) = 0 := by
  have hsum : (∑ x ∈ Finset.univ \ {(0 : ZMod p)}, x ^ k) =
      ∑ x : ZMod p, x ^ k := by
    rw [(Finset.sum_sdiff_eq_sub (s₁ := {(0 : ZMod p)}) (s₂ := Finset.univ)
      (Finset.singleton_subset_iff.mpr (Finset.mem_univ (0 : ZMod p))))]
    simp [zero_pow hk0.ne']
  have hunits : (∑ x ∈ Finset.univ \ {(0 : ZMod p)}, x ^ k) =
      ∑ u : (ZMod p)ˣ, ((u : ZMod p) ^ k) := by
    symm
    refine Finset.sum_bij (fun u _ => (u : ZMod p)) ?_ ?_ ?_ ?_
    · intro u _
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, by simp [u.ne_zero]⟩
    · intro u _ v _ huv
      exact Units.ext huv
    · intro x hx
      have hx0 : x ≠ 0 := by
        intro h0
        exact (Finset.mem_sdiff.mp hx).2 (Finset.mem_singleton.mpr h0)
      exact ⟨Units.mk0 x hx0, Finset.mem_univ _, rfl⟩
    · intro u _
      rfl
  rw [← hsum, hunits, sum_pow_units_eq, ite_eq_right hndvd]

end FiniteFieldPowerSums
