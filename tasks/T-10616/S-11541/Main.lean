import Mathlib

/-!
# ECDLP.R1014.H2: G6-quotient BSGS time-memory conservation

For a prime-order j = 0 CM curve `E_b / F_p : y^2 = x^3 + b` with
`r = #E_b(F_p) > 3`, `6 | (r - 1)`, and `N6 = (r - 1) / 6` non-identity
`G6`-orbits, a deterministic BSGS algorithm that stores `M` baby-step
`G6`-orbits and performs `T` giant-step `G6`-orbits with full orbit coverage
`T * M >= N6` satisfies:

* `6 * T * M >= r - 1`, and
* `3 * (T + M)^2 >= 2 * (r - 1)`.

The first inequality is the exact orbit-count conservation law obtained by
multiplying `T * M >= N6` by 6 and using `r - 1 = 6 * N6`.  The second is the
AM-GM combined-cost floor: `(T + M)^2 = (T - M)^2 + 4 * T * M >= 4 * T * M`,
hence `3 * (T + M)^2 >= 12 * T * M = 2 * (6 * T * M) >= 2 * (r - 1)`.
In particular no time-memory balance with `T + M = o(sqrt r)` is possible.
-/

namespace ECDLP.R1014

/-- `ECDLP.R1014.H2`: exact `G6`-quotient BSGS time-memory conservation and
AM-GM combined cost floor. -/
theorem H2 (r N6 T M : ℕ)
    (hr : r - 1 = 6 * N6)
    (hcover : N6 ≤ T * M) :
    (6 * T * M ≥ r - 1) ∧ (3 * (T + M) ^ 2 ≥ 2 * (r - 1)) := by
  constructor
  · -- Exact orbit-count conservation: `6 * (T * M) >= 6 * N6 = r - 1`.
    calc
      r - 1 = 6 * N6 := hr
      _ ≤ 6 * (T * M) := Nat.mul_le_mul_left 6 hcover
      _ = 6 * T * M := by ring
  · -- AM-GM: `4 * T * M <= (T + M)^2`, then scale by 3 and bound `N6`.
    have hsq : (0 : ℤ) ≤ ((T : ℤ) - (M : ℤ)) ^ 2 := sq_nonneg _
    have hAM_int : (4 : ℤ) * ((T * M : ℕ) : ℤ) ≤ ((T + M : ℕ) : ℤ) ^ 2 := by
      push_cast
      nlinarith
    have hAM : 4 * (T * M) ≤ (T + M) ^ 2 := by
      exact_mod_cast hAM_int
    calc
      2 * (r - 1) = 2 * (6 * N6) := by rw [hr]
      _ = 12 * N6 := by ring
      _ ≤ 12 * (T * M) := Nat.mul_le_mul_left 12 hcover
      _ = 3 * (4 * (T * M)) := by ring
      _ ≤ 3 * (T + M) ^ 2 := Nat.mul_le_mul_left 3 hAM

/-- Alias matching the reduction branch main label. -/
theorem main (r N6 T M : ℕ)
    (hr : r - 1 = 6 * N6)
    (hcover : N6 ≤ T * M) :
    (6 * T * M ≥ r - 1) ∧ (3 * (T + M) ^ 2 ≥ 2 * (r - 1)) :=
  H2 r N6 T M hr hcover

/-- The two conservation inequalities bundled as a single conjunction. -/
theorem H2_conservation (r N6 T M : ℕ)
    (hr : r - 1 = 6 * N6)
    (hcover : N6 ≤ T * M) :
    (r - 1 ≤ 6 * T * M) ∧ (2 * (r - 1) ≤ 3 * (T + M) ^ 2) := by
  obtain ⟨h1, h2⟩ := H2 r N6 T M hr hcover
  exact ⟨h1, h2⟩

/-- Real-valued square-root corollary: under the same hypotheses, for
`r >= 1` the combined cost satisfies `2 * (r - 1) <= 3 * (T + M)^2`, and if
`r > 1` then `sqrt (2 * (r - 1) / 3) <= (T + M : ℝ)`. -/
theorem H2_sqrt (r N6 T M : ℕ)
    (hr : r - 1 = 6 * N6)
    (hcover : N6 ≤ T * M)
    (hr1 : 1 < r) :
    Real.sqrt (2 * ((r : ℝ) - 1) / 3) ≤ ((T + M : ℕ) : ℝ) := by
  obtain ⟨_, h2⟩ := H2 r N6 T M hr hcover
  have hrge : 1 ≤ r := Nat.le_of_lt hr1
  have hcast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
    rw [Nat.cast_sub hrge]
    norm_num
  have h2R0 : ((2 * (r - 1) : ℕ) : ℝ) ≤ ((3 * (T + M) ^ 2 : ℕ) : ℝ) := by
    exact_mod_cast h2
  have h2R : 2 * ((r : ℝ) - 1) ≤ 3 * ((T + M : ℕ) : ℝ) ^ 2 := by
    push_cast at h2R0 ⊢
    rwa [hcast] at h2R0
  have hdiv : 2 * ((r : ℝ) - 1) / 3 ≤ ((T + M : ℕ) : ℝ) ^ 2 := by
    rw [div_le_iff₀ (by norm_num : (3 : ℝ) > 0)]
    linarith [h2R]
  have hnn : 0 ≤ ((T + M : ℕ) : ℝ) := by positivity
  have hs := Real.sqrt_le_sqrt hdiv
  rwa [Real.sqrt_sq hnn] at hs

end ECDLP.R1014
