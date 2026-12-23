import Mathlib.Tactic

namespace ECDLP.R328K3

/-- Bounded-divisibility zero extraction: if a positive integer `r` divides
`d` and `-r < d < r`, then `d = 0`. -/
theorem eq_zero_of_dvd_of_abs_lt (r d : ℤ) (hr : 0 < r) (hdvd : r ∣ d)
    (hlo : -r < d) (hhi : d < r) : d = 0 := by
  rcases hdvd with ⟨q, rfl⟩
  rcases lt_trichotomy q 0 with hq | hq | hq
  · have hqle : q ≤ -1 := by omega
    have hmul : r * q ≤ r * (-1) :=
      mul_le_mul_of_nonneg_left hqle (le_of_lt hr)
    nlinarith
  · rw [hq, mul_zero]
  · have hqge : 1 ≤ q := by omega
    have hmul : r * 1 ≤ r * q :=
      mul_le_mul_of_nonneg_left hqge (le_of_lt hr)
    nlinarith

/-- Exact midpoint-seeded tame-wild recovery from a modular collision when the
signed scalar difference lies strictly within `(-r, r)`. -/
theorem kangaroo_exact_int_recovery (r k m0 dT dW : ℤ) (hr : 0 < r)
    (hdvd : r ∣ (m0 + dT) - (k + dW))
    (hlo : -r < (m0 + dT) - (k + dW))
    (hhi : (m0 + dT) - (k + dW) < r) :
    k = m0 + dT - dW := by
  have hzero :=
    eq_zero_of_dvd_of_abs_lt r ((m0 + dT) - (k + dW)) hr hdvd hlo hhi
  linarith

/-- AM-GM jump-size optimality inequality:
`(W + 2m²)² ≥ 8 m² W` for nonnegative integers `W, m`. -/
theorem kangaroo_jump_amgm (W m : ℤ) :
    8 * m ^ 2 * W ≤ (W + 2 * m ^ 2) ^ 2 := by
  nlinarith [sq_nonneg (W - 2 * m ^ 2)]

/-- Aggregate work bound: if each of `M` parallel processors takes at most `C`
steps, total aggregate work is at most `M * C`. -/
theorem parallel_aggregate_bound (M C : ℕ) (steps : Fin M → ℕ)
    (h : ∀ i, steps i ≤ C) :
    ∑ i : Fin M, steps i ≤ M * C := by
  calc
    ∑ i : Fin M, steps i ≤ ∑ _i : Fin M, C :=
      Finset.sum_le_sum (fun i _ => h i)
    _ = M * C := by simp

/-- Per-processor average work identity: dividing fixed aggregate work `total`
by `M` processors gives `total / M`, so per-processor work scales as `1/M`
when aggregate work is conserved. -/
theorem parallel_per_processor_average (M total : ℕ) (hM : 0 < M) :
    (M : ℚ) * ((total : ℚ) / M) = total := by
  have hMq : (M : ℚ) ≠ 0 := by exact_mod_cast (ne_of_gt hM)
  field_simp

/-- Packaged synthesis of the Kangaroo AM-GM, recovery, and parallel-work
support results. -/
theorem main (r k m0 dT dW : ℤ) (hr : 0 < r)
    (hdvd : r ∣ (m0 + dT) - (k + dW))
    (hlo : -r < (m0 + dT) - (k + dW))
    (hhi : (m0 + dT) - (k + dW) < r)
    (W m : ℤ)
    (M C : ℕ) (steps : Fin M → ℕ) (h : ∀ i, steps i ≤ C) :
    (k = m0 + dT - dW) ∧
    (8 * m ^ 2 * W ≤ (W + 2 * m ^ 2) ^ 2) ∧
    (∑ i : Fin M, steps i ≤ M * C) := by
  exact ⟨kangaroo_exact_int_recovery r k m0 dT dW hr hdvd hlo hhi,
    kangaroo_jump_amgm W m,
    parallel_aggregate_bound M C steps h⟩

end ECDLP.R328K3
