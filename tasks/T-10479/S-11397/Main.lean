import Mathlib
import Mathlib.Tactic

/-! ECDLP.R1104: Pohlig-Hellman Composite-Order Decomposition,
    Prime-Order Non-Splittability, and Cofactor-Stripping Separation Barrier.

    Step 3 (ECDLP.R1104.H3): Cofactor-stripping total-work conservation and
    the elementary upper bound for B-smooth full-order Pohlig-Hellman. -/

namespace ECDLP.R1104

/-- Cofactor-stripping separation (ECDLP.R1104.H3).

Let `#E(F_p) = h * r` with cofactor `h ≥ 1` and prime subgroup order `r ≥ 2`.
If the `r`-subgroup stage requires work `W_r` with `W_r^2 ≥ r`, and the
cofactor-stripping stage uses work `W_h`, then the combined work satisfies
`(W_h + W_r)^2 ≥ r`: cofactor stripping cannot beat the subgroup square-root
floor because the two stages add rather than multiply.

Conversely, for a `B`-smooth group order with `k` prime-power stages, each
bounded by per-stage work `B_w`, any full-order Pohlig-Hellman solver whose
total work `W_smooth` satisfies `W_smooth ≤ k * B_w` obeys the elementary
upper bound `W_smooth^2 ≤ k^2 * B_w^2` (so smooth-order curves are fast when
`k * B_w` is small, in contrast to the prime-subgroup lower bound). -/
theorem H3 (h r W_h W_r k B_w W_smooth : ℕ)
    (hh : 1 ≤ h)
    (hr : Nat.Prime r)
    (hWr : W_r * W_r ≥ r)
    (hWs : W_smooth ≤ k * B_w) :
    (W_h + W_r) * (W_h + W_r) ≥ r ∧
    W_smooth * W_smooth ≤ (k * B_w) * (k * B_w) := by
  -- First clause: W_h + W_r ≥ W_r, so squaring preserves the lower bound.
  have h1 : (W_h + W_r) * (W_h + W_r) ≥ r := by
    have h_add : W_r ≤ W_h + W_r := Nat.le_add_left W_r W_h
    have h_sq_le : W_r * W_r ≤ (W_h + W_r) * (W_h + W_r) := by
      exact Nat.mul_le_mul h_add h_add
    exact le_trans hWr h_sq_le
  -- Second clause: monotonicity of squaring on `ℕ` applied to W_smooth ≤ k*B_w.
  have h2 : W_smooth * W_smooth ≤ (k * B_w) * (k * B_w) := by
    exact Nat.mul_le_mul hWs hWs
  exact ⟨h1, h2⟩

end ECDLP.R1104

/-- Root-level compatibility alias for `ECDLP.R1104.H3`. -/
theorem ECDLP_R1104_H3 (h r W_h W_r k B_w W_smooth : ℕ)
    (hh : 1 ≤ h)
    (hr : Nat.Prime r)
    (hWr : W_r * W_r ≥ r)
    (hWs : W_smooth ≤ k * B_w) :
    (W_h + W_r) * (W_h + W_r) ≥ r ∧
    W_smooth * W_smooth ≤ (k * B_w) * (k * B_w) :=
  ECDLP.R1104.H3 h r W_h W_r k B_w W_smooth hh hr hWr hWs
