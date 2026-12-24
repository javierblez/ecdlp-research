import Mathlib

namespace ECDLP.R978

/-- ECDLP.R978.H2 binary coverage: for `r ≤ 2^ell` and every `T < r`,
there is a bit vector `b : Fin ell → Bool` whose weighted binary sum is
exactly `T`. -/
theorem binary_coverage (r ell T : ℕ) (hr : r ≤ 2 ^ ell) (hT : T < r) :
    ∃ b : Fin ell → Bool,
      ∑ i : Fin ell, (if b i then 2 ^ (i : ℕ) else 0) = T := by
  have hTpow : T < 2 ^ ell := lt_of_lt_of_le hT hr
  let S : Finset ℕ := T.bitIndices.toFinset
  have hS_sub : S ⊆ Finset.range ell := by
    intro i hi
    have hmem : i ∈ T.bitIndices := List.mem_toFinset.mp hi
    have hpow_le : 2 ^ i ≤ T := Nat.two_pow_le_of_mem_bitIndices hmem
    have hlt : 2 ^ i < 2 ^ ell := lt_of_le_of_lt hpow_le hTpow
    exact Finset.mem_range.mpr ((Nat.pow_lt_pow_iff_right
      (by norm_num : 1 < 2)).mp hlt)
  let b : Fin ell → Bool := fun i => decide ((i : ℕ) ∈ S)
  refine ⟨b, ?_⟩
  rw [Finset.sum_fin_eq_sum_range]
  have hstep : ∀ i ∈ Finset.range ell,
      (if h : i < ell then
        (if b ⟨i, h⟩ then 2 ^ ((⟨i, h⟩ : Fin ell) : ℕ) else 0) else 0) =
      (if i ∈ S then 2 ^ i else 0) := by
    intro i hi
    have hilt : i < ell := Finset.mem_range.mp hi
    simp [b, hilt]
  rw [Finset.sum_congr rfl hstep]
  have hfilter : (Finset.range ell).filter (fun i => i ∈ S) = S := by
    ext i
    simp only [Finset.mem_filter]
    constructor
    · intro h
      exact h.2
    · intro h
      exact ⟨hS_sub h, h⟩
  have hsumS : (∑ i ∈ Finset.range ell, (if i ∈ S then 2 ^ i else 0)) =
      ∑ i ∈ S, 2 ^ i := by
    rw [← Finset.sum_filter]
    rw [hfilter]
  rw [hsumS]
  have hSsum : (∑ i ∈ S, 2 ^ i) = T := by
    simp [S]
  exact hSsum

end ECDLP.R978
