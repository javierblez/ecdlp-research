import Mathlib.Tactic

/-!
# T-8091: AM-GM Optimality of Distinguished-Point Storage vs. Tail-Walk Overhead

Standalone Lean 4 formalization in namespace `ECDLP.R349` (zero `sorry`,
standard axioms only, no `native_decide`, `#` commands, or custom syntax):

1. `ECDLP.R349.H2`: whenever DP table size `S` and average tail length `D`
   satisfy `S * D = W` (over `ℤ`), `(S + D) ^ 2 ≥ 4 * W` with equality if and
   only if `S = D`.
2. `ECDLP.R349.am_gm_dp_real`: the same AM-GM bound and exact equality
   characterization over `ℝ` (for continuous expected values `S, D, W : ℝ`).
3. `ECDLP.R349.am_gm_weighted_dp`: weighted storage-vs-tail cost optimality
   `(α * S + β * D) ^ 2 ≥ 4 * α * β * W` with equality iff `α * S = β * D`.
4. `ECDLP.R349.dp_storage_tail_excess`: exact excess formula
   `(S + D) ^ 2 - 4 * W = (S - D) ^ 2`, quantifying the quadratic penalty of
   departing from the balanced optimum `S = D = √W`.
-/

namespace ECDLP.R349

/-- **`ECDLP.R349.H2`**: AM-GM optimality of distinguished-point storage `S` vs.
tail-walk length `D` over `ℤ`: whenever `S * D = W`, `(S + D) ^ 2 ≥ 4 * W`,
with equality if and only if `S = D`. -/
theorem H2 (S D W : ℤ) (h : S * D = W) :
    (S + D) ^ 2 ≥ 4 * W ∧ ((S + D) ^ 2 = 4 * W ↔ S = D) := by
  have hsq : (S + D) ^ 2 - 4 * W = (S - D) ^ 2 := by
    rw [← h]
    ring
  constructor
  · have hnn : 0 ≤ (S - D) ^ 2 := sq_nonneg (S - D)
    linarith
  · constructor
    · intro heq
      have h0 : (S - D) ^ 2 = 0 := by linarith
      have hsd : S - D = 0 := sq_eq_zero_iff.mp h0
      linarith
    · intro hsd
      subst hsd
      linarith

/-- **Continuous (`ℝ`) AM-GM optimality for expected DP storage `S` and expected
tail length `D`**: if `S * D = W`, then `(S + D) ^ 2 ≥ 4 * W` and
`(S + D) ^ 2 = 4 * W ↔ S = D`. -/
theorem am_gm_dp_real (S D W : ℝ) (h : S * D = W) :
    (S + D) ^ 2 ≥ 4 * W ∧ ((S + D) ^ 2 = 4 * W ↔ S = D) := by
  have hsq : (S + D) ^ 2 - 4 * W = (S - D) ^ 2 := by
    rw [← h]
    ring
  constructor
  · have hnn : 0 ≤ (S - D) ^ 2 := sq_nonneg (S - D)
    linarith
  · constructor
    · intro heq
      have h0 : (S - D) ^ 2 = 0 := by linarith
      have hsd : S - D = 0 := sq_eq_zero_iff.mp h0
      linarith
    · intro hsd
      subst hsd
      linarith

/-- **Weighted storage-vs-tail AM-GM optimality**: for cost weights `α, β : ℝ`
and `S * D = W`, `(α * S + β * D) ^ 2 ≥ 4 * α * β * W`, with equality iff
`α * S = β * D`. -/
theorem am_gm_weighted_dp (α β S D W : ℝ) (h : S * D = W) :
    (α * S + β * D) ^ 2 ≥ 4 * α * β * W ∧
      ((α * S + β * D) ^ 2 = 4 * α * β * W ↔ α * S = β * D) := by
  have hsq : (α * S + β * D) ^ 2 - 4 * α * β * W = (α * S - β * D) ^ 2 := by
    rw [← h]
    ring
  constructor
  · have hnn : 0 ≤ (α * S - β * D) ^ 2 := sq_nonneg (α * S - β * D)
    linarith
  · constructor
    · intro heq
      have h0 : (α * S - β * D) ^ 2 = 0 := by linarith
      have hsd : α * S - β * D = 0 := sq_eq_zero_iff.mp h0
      linarith
    · intro hsd
      have h0 : (α * S - β * D) ^ 2 = 0 := by rw [sub_eq_zero.mpr hsd]; ring
      linarith

/-- Exact quadratic excess identity `(S + D) ^ 2 - 4 * W = (S - D) ^ 2`. -/
theorem dp_storage_tail_excess (S D W : ℤ) (h : S * D = W) :
    (S + D) ^ 2 - 4 * W = (S - D) ^ 2 := by
  rw [← h]
  ring

end ECDLP.R349
