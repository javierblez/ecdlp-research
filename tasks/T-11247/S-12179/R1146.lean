import Mathlib.Tactic

/-! # R1146 Step 2: Bounded-Auxiliary-Divisor & Overhead Conservation
(`ECDLP.R1146.H2`)

Scope: a purely arithmetic work-conservation lemma for a bounded auxiliary
divisor `d ≤ d_max`.  If the Cheon-style stage-1 floor is
`r - 1 ≤ c * d * W1^2` and the total work dominates the stage-1 work plus
auxiliary work (`W1 + Waux ≤ Wtot`), then replacing `d` by its bound `d_max`
preserves the floor, and the total work is at least `W1`, so the floor also
holds with `Wtot` in place of `W1`.

The file exposes the target as root `H2`, as the namespaced theorem
`ECDLP.R1146.H2`, and as the two single-inequality companions
`H2_first` / `H2_second` so that either formulation can be composed directly
into a reduction `main` that expects one or both parts. -/

namespace ECDLP
namespace R1146

/-- Bounded-auxiliary-divisor and total-work conservation.

Given natural numbers `r, d, d_max, c, W1, W_aux, W_tot` with
`d ≤ d_max`, `r - 1 ≤ c * d * W1^2`, and `W1 + W_aux ≤ W_tot`, prove
`r - 1 ≤ c * d_max * W1^2` and `r - 1 ≤ c * d_max * W_tot^2`. -/
theorem H2 (r d d_max c W1 W_aux W_tot : ℕ)
    (hdd : d ≤ d_max)
    (hr : r - 1 ≤ c * d * W1 ^ 2)
    (hw : W1 + W_aux ≤ W_tot) :
    r - 1 ≤ c * d_max * W1 ^ 2 ∧ r - 1 ≤ c * d_max * W_tot ^ 2 := by
  -- Replacing the divisor d by the upper bound d_max only enlarges the RHS.
  have hcd : c * d ≤ c * d_max := Nat.mul_le_mul_left c hdd
  have hmul_d : c * d * W1 ^ 2 ≤ c * d_max * W1 ^ 2 :=
    Nat.mul_le_mul_right (W1 ^ 2) hcd
  have hfirst : r - 1 ≤ c * d_max * W1 ^ 2 :=
    le_trans hr hmul_d
  -- The total work dominates the stage-1 work.
  have hw1 : W1 ≤ W_tot := by
    calc
      W1 ≤ W1 + W_aux := Nat.le_add_right W1 W_aux
      _ ≤ W_tot := hw
  -- Squaring a nonnegative inequality preserves it.
  have hsq : W1 ^ 2 ≤ W_tot ^ 2 := Nat.pow_le_pow_left hw1 2
  -- Multiplication by the fixed nonnegative factor preserves the bound.
  have hmul_tot : c * d_max * W1 ^ 2 ≤ c * d_max * W_tot ^ 2 :=
    Nat.mul_le_mul_left (c * d_max) hsq
  have hsecond : r - 1 ≤ c * d_max * W_tot ^ 2 :=
    le_trans hfirst hmul_tot
  exact ⟨hfirst, hsecond⟩

/-- The bounded-divisor conservation inequality alone. -/
theorem H2_first (r d d_max c W1 W_aux W_tot : ℕ)
    (hdd : d ≤ d_max)
    (hr : r - 1 ≤ c * d * W1 ^ 2)
    (hw : W1 + W_aux ≤ W_tot) :
    r - 1 ≤ c * d_max * W1 ^ 2 :=
  (H2 r d d_max c W1 W_aux W_tot hdd hr hw).1

/-- The total-work conservation inequality alone. -/
theorem H2_second (r d d_max c W1 W_aux W_tot : ℕ)
    (hdd : d ≤ d_max)
    (hr : r - 1 ≤ c * d * W1 ^ 2)
    (hw : W1 + W_aux ≤ W_tot) :
    r - 1 ≤ c * d_max * W_tot ^ 2 :=
  (H2 r d d_max c W1 W_aux W_tot hdd hr hw).2

end R1146
end ECDLP

/-- Root alias for the target theorem. -/
theorem H2 (r d d_max c W1 W_aux W_tot : ℕ)
    (hdd : d ≤ d_max)
    (hr : r - 1 ≤ c * d * W1 ^ 2)
    (hw : W1 + W_aux ≤ W_tot) :
    r - 1 ≤ c * d_max * W1 ^ 2 ∧ r - 1 ≤ c * d_max * W_tot ^ 2 :=
  ECDLP.R1146.H2 r d d_max c W1 W_aux W_tot hdd hr hw

/-- Root alias for the bounded-divisor part. -/
theorem H2_first (r d d_max c W1 W_aux W_tot : ℕ)
    (hdd : d ≤ d_max)
    (hr : r - 1 ≤ c * d * W1 ^ 2)
    (hw : W1 + W_aux ≤ W_tot) :
    r - 1 ≤ c * d_max * W1 ^ 2 :=
  ECDLP.R1146.H2_first r d d_max c W1 W_aux W_tot hdd hr hw

/-- Root alias for the total-work part. -/
theorem H2_second (r d d_max c W1 W_aux W_tot : ℕ)
    (hdd : d ≤ d_max)
    (hr : r - 1 ≤ c * d * W1 ^ 2)
    (hw : W1 + W_aux ≤ W_tot) :
    r - 1 ≤ c * d_max * W_tot ^ 2 :=
  ECDLP.R1146.H2_second r d d_max c W1 W_aux W_tot hdd hr hw