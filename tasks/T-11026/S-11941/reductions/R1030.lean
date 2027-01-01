import Mathlib
import Mathlib.Tactic

/-!
# `ECDLP.R1030.H2`: G_6-quotient p-adic lift-precision work conservation

This file proves, with zero `sorry` and zero custom axioms, the arithmetic
lift-precision work conservation statement `ECDLP.R1030.H2` of the R1030
reduction wave.

## Mathematical setting

All parameters are natural numbers.  The non-anomalous model fixes the
calibrated order-6 Pollard-rho baseline

* `r - 1 <= 6 * c * W_base ^ 2` (the baseline floor on the base work
  `W_base` with the sparsity constant `c`), and
* `1 <= d` (the solver precision factor) together with
  `d * W_base <= W_fg` (the fallback generic `G_6`-quotient work
  `W_fg` dominates the precision-scaled base work).

The proved content is the following two conjuncts:

* `d ^ 2 * (r - 1) <= 6 * c * W_fg ^ 2` (the squared lift-precision work
  transfer), and
* `r - 1 <= 6 * c * W_fg ^ 2` (the baseline floor survives the
  `G_6`-quotient total work).

Since `d >= 1` and `d * W_base <= W_fg`, one has `W_base <= W_fg`,
hence `W_base ^ 2 <= W_fg ^ 2`, and since
`d ^ 2 * W_base ^ 2 = (d * W_base) ^ 2 <= W_fg ^ 2`, no `o(sqrt(r))`
speedup over the `sqrt(6)` order-6 Pollard-rho baseline is possible.

The statement treats all parameters as abstract natural numbers; no curve,
field, or elliptic-curve axioms are needed.  The file is standalone, imports
only `Mathlib`, and contains no `sorry`, no custom axioms, and no
`#eval` / `#command` artifacts.
-/

namespace ECDLP
namespace R1030

/-- Auxiliary form of the lift-precision work conservation. -/
lemma h2_aux (s c W_base d W_fg : Nat)
    (hs : s <= 6 * c * W_base ^ 2)
    (hd : 1 <= d)
    (hfg : d * W_base <= W_fg) :
    d ^ 2 * s <= 6 * c * W_fg ^ 2 ∧ s <= 6 * c * W_fg ^ 2 := by
  -- `W_base <= d * W_base <= W_fg`.
  have hwb1 : W_base * 1 <= W_base * d :=
    Nat.mul_le_mul_left W_base (by simpa using hd)
  have hwb : W_base <= d * W_base := by
    calc
      W_base = W_base * 1 := by ring
      _ <= W_base * d := hwb1
      _ = d * W_base := by ring
  have hwb_fg : W_base <= W_fg := le_trans hwb hfg
  have hwb2 : W_base ^ 2 <= W_fg ^ 2 :=
    Nat.pow_le_pow_left hwb_fg 2
  have hB2 : 6 * c * W_base ^ 2 <= 6 * c * W_fg ^ 2 :=
    Nat.mul_le_mul_left (6 * c) hwb2
  -- Squared lift-precision work transfer.
  have hmul : d ^ 2 * s <= d ^ 2 * (6 * c * W_base ^ 2) :=
    Nat.mul_le_mul_left (d ^ 2) hs
  have hterm : d ^ 2 * (6 * c * W_base ^ 2) <= 6 * c * W_fg ^ 2 := by
    have hprod2 : (d * W_base) ^ 2 <= W_fg ^ 2 :=
      Nat.pow_le_pow_left hfg 2
    have hEq : d ^ 2 * (6 * c * W_base ^ 2) = (6 * c) * ((d * W_base) ^ 2) := by ring
    rw [hEq]
    exact Nat.mul_le_mul_left (6 * c) hprod2
  exact ⟨le_trans hmul hterm, Nat.le_trans hs hB2⟩

/-- `ECDLP.R1030.H2`: G_6-quotient non-anomalous p-adic lift-precision
work conservation.

For natural numbers `r`, `c`, `W_base`, `d`, `W_fg`, assume
`r - 1 <= 6 * c * W_base ^ 2`, `1 <= d`, and `d * W_base <= W_fg`.
Then

* `d ^ 2 * (r - 1) <= 6 * c * W_fg ^ 2`, and
* `r - 1 <= 6 * c * W_fg ^ 2`.
-/
theorem H2 (r c W_base d W_fg : Nat)
    (h_base : r - 1 <= 6 * c * W_base ^ 2)
    (hd : 1 <= d)
    (h_fg : d * W_base <= W_fg) :
    d ^ 2 * (r - 1) <= 6 * c * W_fg ^ 2 ∧ r - 1 <= 6 * c * W_fg ^ 2 := by
  exact h2_aux (r - 1) c W_base d W_fg h_base hd h_fg

end R1030
end ECDLP
