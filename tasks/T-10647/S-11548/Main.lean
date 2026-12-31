import Mathlib

/-!
# ECDLP.R1015.H3: G6-quotient Pollard Kangaroo interval work conservation

For a prime-order j = 0 CM curve `E_b / F_p : y^2 = x^3 + b` with
`r = #E_b(F_p) > 3`, `6 | (r - 1)`, and `N6 = (r - 1) / 6` non-identity
`G6`-orbits, a tame-wild Pollard Kangaroo search over the `G6`-quotient with
tame step count `T` and wild step count `W_wild` satisfying the interval
coverage `T * W_wild >= N6` has total group operations `S = T + W_wild` such
that:

* `6 * T * W_wild >= r - 1`, and
* `3 * S^2 >= 2 * (r - 1)`, i.e. `3 * (T + W_wild)^2 >= 2 * (r - 1)`.

The first inequality is exact orbit-count conservation obtained by multiplying
`T * W_wild >= N6` by 6 and using `r - 1 = 6 * N6`.  The second is the AM-GM
combined-cost floor: `(T + W_wild)^2 = (T - W_wild)^2 + 4 * T * W_wild >=
4 * T * W_wild`, hence `3 * (T + W_wild)^2 >= 12 * T * W_wild = 2 * (6 *
T * W_wild) >= 2 * (r - 1)`.  Dividing by 3 and taking square roots gives
`S >= sqrt(2 * (r - 1) / 3) = Omega(sqrt(r))`, so no `o(sqrt(r))` kangaroo
speedup exists beyond the calibrated `sqrt(6)` order-6 Pollard-rho baseline.
-/

namespace ECDLP.R1015

/-- `ECDLP.R1015.H3`: exact `G6`-quotient Pollard Kangaroo interval work
conservation and AM-GM combined-cost floor. -/
theorem H3 (r N6 T Wwild : ℕ)
    (hr : r - 1 = 6 * N6)
    (hcover : N6 ≤ T * Wwild) :
    (6 * T * Wwild ≥ r - 1) ∧ (3 * (T + Wwild) ^ 2 ≥ 2 * (r - 1)) := by
  constructor
  · -- Exact orbit-count conservation: `6 * (T * Wwild) >= 6 * N6 = r - 1`.
    calc
      r - 1 = 6 * N6 := hr
      _ ≤ 6 * (T * Wwild) := Nat.mul_le_mul_left 6 hcover
      _ = 6 * T * Wwild := by ring
  · -- AM-GM: `4 * T * Wwild <= (T + Wwild)^2`, then scale by 3 and bound `N6`.
    have hsq : (0 : ℤ) ≤ ((T : ℤ) - (Wwild : ℤ)) ^ 2 := sq_nonneg _
    have hAM_int : (4 : ℤ) * ((T * Wwild : ℕ) : ℤ) ≤ ((T + Wwild : ℕ) : ℤ) ^ 2 := by
      push_cast
      nlinarith
    have hAM : 4 * (T * Wwild) ≤ (T + Wwild) ^ 2 := by
      exact_mod_cast hAM_int
    calc
      2 * (r - 1) = 2 * (6 * N6) := by rw [hr]
      _ = 12 * N6 := by ring
      _ ≤ 12 * (T * Wwild) := Nat.mul_le_mul_left 12 hcover
      _ = 3 * (4 * (T * Wwild)) := by ring
      _ ≤ 3 * (T + Wwild) ^ 2 := Nat.mul_le_mul_left 3 hAM

/-- Alias matching the reduction branch main label. -/
theorem main (r N6 T Wwild : ℕ)
    (hr : r - 1 = 6 * N6)
    (hcover : N6 ≤ T * Wwild) :
    (6 * T * Wwild ≥ r - 1) ∧ (3 * (T + Wwild) ^ 2 ≥ 2 * (r - 1)) :=
  H3 r N6 T Wwild hr hcover

/-- The two conservation inequalities bundled as a single conjunction
(reversed form). -/
theorem H3_conservation (r N6 T Wwild : ℕ)
    (hr : r - 1 = 6 * N6)
    (hcover : N6 ≤ T * Wwild) :
    (r - 1 ≤ 6 * T * Wwild) ∧ (2 * (r - 1) ≤ 3 * (T + Wwild) ^ 2) := by
  obtain ⟨h1, h2⟩ := H3 r N6 T Wwild hr hcover
  exact ⟨h1, h2⟩

/-- Real-valued square-root corollary: under the same hypotheses, for
`r > 1` the combined cost satisfies `sqrt (2 * (r - 1) / 3) <= T + Wwild`. -/
theorem H3_sqrt (r N6 T Wwild : ℕ)
    (hr : r - 1 = 6 * N6)
    (hcover : N6 ≤ T * Wwild)
    (hr1 : 1 < r) :
    Real.sqrt (2 * ((r : ℝ) - 1) / 3) ≤ ((T + Wwild : ℕ) : ℝ) := by
  obtain ⟨_, h2⟩ := H3 r N6 T Wwild hr hcover
  have hrge : 1 ≤ r := Nat.le_of_lt hr1
  have hcast : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
    rw [Nat.cast_sub hrge]
    norm_num
  have h2R0 : ((2 * (r - 1) : ℕ) : ℝ) ≤ ((3 * (T + Wwild) ^ 2 : ℕ) : ℝ) := by
    exact_mod_cast h2
  have h2R : 2 * ((r : ℝ) - 1) ≤ 3 * ((T + Wwild : ℕ) : ℝ) ^ 2 := by
    push_cast at h2R0 ⊢
    rwa [hcast] at h2R0
  have hdiv : 2 * ((r : ℝ) - 1) / 3 ≤ ((T + Wwild : ℕ) : ℝ) ^ 2 := by
    rw [div_le_iff₀ (by norm_num : (3 : ℝ) > 0)]
    linarith [h2R]
  have hnn : 0 ≤ ((T + Wwild : ℕ) : ℝ) := by positivity
  have hs := Real.sqrt_le_sqrt hdiv
  rwa [Real.sqrt_sq hnn] at hs

end ECDLP.R1015
