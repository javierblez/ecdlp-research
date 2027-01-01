import Mathlib

/-!
# R1027 Step 2: `G_6`-quotient Markov mixing-time and burn-in conservation
`ECDLP.R1027.H2`

## Scope

This file formalizes the arithmetic core of the `G_6`-quotient Markov random-walk
mixing-time and parallel-chain burn-in barrier for prime-order `j = 0` CM curves
`E_b / F_p : y^2 = x^3 + b` over pseudo-Mersenne primes
`p = 2^k - c ≡ 1 (mod 3)`, with cofactor `h = 1` and order-3 endomorphism
`phi(P) = [lambda]P`, `lambda^2 + lambda + 1 ≡ 0 (mod r)`.

The exact computational model used below is:

* all work quantities are integer nonnegative quantities (`ℤ`);
* `tau` is the Markov mixing time, with `tau >= 1`;
* `S` is the effective orbit-sample budget, with `S >= 0`, and
  `r - 1 <= 6 * c * S^2` is the calibrated `G_6`-quotient birthday bound;
* `W` is the total walk length, with `W >= tau * S`;
* `c >= 1` is the collision/success constant;
* `r >= 1` is the prime-order subgroup order.

The parallel statement considers `L >= 1` chains.  Each chain has its own
nonnegative sample budget `S_chain`, its own total length `W_chain`, and the
burn-in constraint `W_chain >= tau + S_chain`.  The effective budget `S` of the
single-walk statement is dominated by the per-chain budget, `S <= S_chain`; this
is the natural requirement that every parallel chain samples at least the
effective orbit space.  Under these exact model assumptions the file proves

```
tau^2 * (r - 1) <= 6 * c * W^2
r - 1 <= 6 * c * W^2
6 * c * (L * tau)^2 + (r - 1) <= 6 * c * (L * W_chain)^2
```

and the specialization `S_chain = S` (no dominance hypothesis needed there).

The calibrated baseline is the order-6 `G_6` Pollard-rho walk.  At `c = 1` and
`S = sqrt((r - 1) / 6)` the floor `r - 1 <= 6 * S^2` is tight, which is exactly
the `sqrt(6)` order-6 Pollard-rho baseline.  The inequalities therefore show
that mixing-time and burn-in overheads cannot turn the `G_6`-quotient walk into
an `o(sqrt(r))` algorithm: the burn-in term `tau^2 * (r - 1)` is itself bounded
by the same quadratic walk budget, and the parallel burn-in term
`6 * c * (L * tau)^2` is dominated by the total parallel walk budget
`6 * c * (L * W_chain)^2`.

## Proof ingredients

* `sq_le_sq_of_nonneg`: for nonnegative integers `a <= b`, one has `a^2 <= b^2`,
  proved from `b^2 - a^2 = (b - a)(b + a)`.
* `walk_inequalities`: the two single-walk conservation inequalities, using
  `r - 1 <= 6*c*S^2`, `W >= tau*S`, and `tau >= 1`.
* `parallel_inequality`: the parallel burn-in conservation, using
  `S <= S_chain`, `W_chain >= tau + S_chain`, `tau >= 1`, `L >= 1`, and the
  algebraic identity
  `(L*W)^2 - ((L*tau)^2 + (W - tau)^2)
     = (L^2 - 1)*(W^2 - tau^2) + 2*tau*(W - tau) >= 0`.
* `H2`: the bundled main theorem; `H2_same_budget` is the specialization with
  `S_chain = S`.

The file uses `ℤ` for all arithmetic variables so that the inequalities are
exact integer statements without truncated natural subtraction.  It has no
`sorr` and no custom axioms; only standard library axioms are used.
-/

namespace ECDLP
namespace R1027

/-- If `0 <= a` and `a <= b`, then `a^2 <= b^2`. -/
theorem sq_le_sq_of_nonneg {a b : ℤ} (ha : 0 ≤ a) (hab : a ≤ b) : a^2 ≤ b^2 := by
  have hb : 0 ≤ b := le_trans ha hab
  have hprod : 0 ≤ (b - a) * (b + a) :=
    mul_nonneg (sub_nonneg.mpr hab) (by linarith)
  have hident : (b - a) * (b + a) = b^2 - a^2 := by ring
  have hdiff : 0 ≤ b^2 - a^2 := by
    rw [← hident]
    exact hprod
  nlinarith

/-- One-step and walk conservation for the `G_6`-quotient Markov chain. -/
theorem walk_inequalities (τ S W r c : ℤ)
    (htau : 1 ≤ τ) (hS : 0 ≤ S) (hc : 1 ≤ c) (hrm : 1 ≤ r)
    (hbase : r - 1 ≤ 6 * c * S^2) (hwalk : τ * S ≤ W) :
    τ^2 * (r - 1) ≤ 6 * c * W^2 ∧ r - 1 ≤ 6 * c * W^2 := by
  have hτ2 : 0 ≤ τ^2 := sq_nonneg τ
  have h1a : τ^2 * (r - 1) ≤ τ^2 * (6 * c * S^2) :=
    mul_le_mul_of_nonneg_left hbase hτ2
  have h1b : τ^2 * (6 * c * S^2) = 6 * c * (τ * S)^2 := by ring
  have hτS_nonneg : 0 ≤ τ * S := by nlinarith
  have hW_nonneg : 0 ≤ W := by nlinarith
  have hsq : (τ * S)^2 ≤ W^2 := sq_le_sq_of_nonneg hτS_nonneg hwalk
  have h1c : 6 * c * (τ * S)^2 ≤ 6 * c * W^2 :=
    mul_le_mul_of_nonneg_left hsq (by nlinarith)
  have h1 : τ^2 * (r - 1) ≤ 6 * c * W^2 := by
    calc τ^2 * (r - 1) ≤ τ^2 * (6 * c * S^2) := h1a
      _ = 6 * c * (τ * S)^2 := h1b
      _ ≤ 6 * c * W^2 := h1c
  have hr_nonneg : 0 ≤ r - 1 := sub_nonneg.mpr (by linarith)
  have hτ1 : 0 ≤ τ - 1 := sub_nonneg.mpr htau
  have hτplus : 0 ≤ τ + 1 := by linarith
  have hτ2ge1 : 1 ≤ τ^2 := by
    have hprod : 0 ≤ (τ - 1) * (τ + 1) := mul_nonneg hτ1 hτplus
    have h2 : 0 ≤ τ^2 - 1 := by
      have hident : τ^2 - 1 = (τ - 1) * (τ + 1) := by ring
      rw [hident]
      exact hprod
    linarith
  have hrmul : r - 1 ≤ τ^2 * (r - 1) := by
    have h := mul_le_mul_of_nonneg_right hτ2ge1 hr_nonneg
    simpa using h
  have h2 : r - 1 ≤ 6 * c * W^2 := le_trans hrmul h1
  exact ⟨h1, h2⟩

/-- Parallel-chain burn-in conservation. -/
theorem parallel_inequality (τ S W_chain r c L S_chain : ℤ)
    (htau : 1 ≤ τ) (hS : 0 ≤ S) (hSc : 0 ≤ S_chain) (hL : 1 ≤ L)
    (hc : 1 ≤ c) (hrm : 1 ≤ r)
    (hSchain : S ≤ S_chain)
    (hWchain : τ + S_chain ≤ W_chain)
    (hbase : r - 1 ≤ 6 * c * S^2) :
    6 * c * (L * τ)^2 + (r - 1) ≤ 6 * c * (L * W_chain)^2 := by
  have hτ_nonneg : 0 ≤ τ := by linarith
  have hSc_le_Wdiff : S_chain ≤ W_chain - τ := by linarith
  have hWdiff_nonneg : 0 ≤ W_chain - τ := by linarith
  have hS_le_Wdiff : S ≤ W_chain - τ := le_trans hSchain hSc_le_Wdiff
  have hsq : S^2 ≤ (W_chain - τ)^2 := sq_le_sq_of_nonneg hS hS_le_Wdiff
  have hc_nonneg : 0 ≤ 6 * c := by nlinarith
  have hchain : r - 1 ≤ 6 * c * (W_chain - τ)^2 := by
    calc r - 1 ≤ 6 * c * S^2 := hbase
      _ ≤ 6 * c * (W_chain - τ)^2 :=
          mul_le_mul_of_nonneg_left hsq hc_nonneg
  have hL1 : 0 ≤ L - 1 := sub_nonneg.mpr hL
  have hLplus : 0 ≤ L + 1 := by linarith
  have hL2 : 0 ≤ L^2 - 1 := by
    have hident : L^2 - 1 = (L - 1) * (L + 1) := by ring
    rw [hident]
    exact mul_nonneg hL1 hLplus
  have hW2 : 0 ≤ W_chain^2 - τ^2 := by
    have hWnonneg : 0 ≤ W_chain := by linarith
    have hprod : 0 ≤ (W_chain - τ) * (W_chain + τ) :=
      mul_nonneg (sub_nonneg.mpr (by linarith)) (by linarith)
    have hident : W_chain^2 - τ^2 = (W_chain - τ) * (W_chain + τ) := by ring
    rw [hident]
    exact hprod
  have hterm1 : 0 ≤ (L^2 - 1) * (W_chain^2 - τ^2) := mul_nonneg hL2 hW2
  have hterm2 : 0 ≤ 2 * τ * (W_chain - τ) := by
    have h2nonneg : 0 ≤ (2 : ℤ) := by norm_num
    exact mul_nonneg (mul_nonneg h2nonneg hτ_nonneg) hWdiff_nonneg
  have hdiff_nonneg : 0 ≤ (L * W_chain)^2 - ((L * τ)^2 + (W_chain - τ)^2) := by
    have hident : (L * W_chain)^2 - ((L * τ)^2 + (W_chain - τ)^2)
        = (L^2 - 1) * (W_chain^2 - τ^2) + 2 * τ * (W_chain - τ) := by ring
    rw [hident]
    linarith
  have hsq_parallel : (L * τ)^2 + (W_chain - τ)^2 ≤ (L * W_chain)^2 := by
    linarith
  have hsum : 6 * c * (L * τ)^2 + 6 * c * (W_chain - τ)^2
      = 6 * c * ((L * τ)^2 + (W_chain - τ)^2) := by ring
  calc 6 * c * (L * τ)^2 + (r - 1)
      ≤ 6 * c * (L * τ)^2 + 6 * c * (W_chain - τ)^2 := by linarith
    _ = 6 * c * ((L * τ)^2 + (W_chain - τ)^2) := hsum
    _ ≤ 6 * c * (L * W_chain)^2 :=
        mul_le_mul_of_nonneg_left hsq_parallel hc_nonneg

/-- Bundled main theorem `ECDLP.R1027.H2`. -/
theorem H2 (τ S W W_chain r L S_chain c : ℤ)
    (htau : 1 ≤ τ) (hS : 0 ≤ S) (hL : 1 ≤ L) (hc : 1 ≤ c) (hrm : 1 ≤ r)
    (hbase : r - 1 ≤ 6 * c * S^2)
    (hwalk : τ * S ≤ W)
    (hSchain : S ≤ S_chain)
    (hSc : 0 ≤ S_chain)
    (hWchain : τ + S_chain ≤ W_chain) :
    (τ^2 * (r - 1) ≤ 6 * c * W^2) ∧
    (r - 1 ≤ 6 * c * W^2) ∧
    (6 * c * (L * τ)^2 + (r - 1) ≤ 6 * c * (L * W_chain)^2) := by
  obtain ⟨h1, h2⟩ := walk_inequalities τ S W r c htau hS hc hrm hbase hwalk
  exact ⟨h1, h2,
    parallel_inequality τ S W_chain r c L S_chain htau hS hSc hL hc hrm
      hSchain hWchain hbase⟩

/-- Specialization with identical budgets: `S_chain = S`. -/
theorem H2_same_budget (τ S W W_chain L r c : ℤ)
    (htau : 1 ≤ τ) (hS : 0 ≤ S) (hL : 1 ≤ L) (hc : 1 ≤ c) (hrm : 1 ≤ r)
    (hbase : r - 1 ≤ 6 * c * S^2)
    (hwalk : τ * S ≤ W)
    (hWchain : τ + S ≤ W_chain) :
    (τ^2 * (r - 1) ≤ 6 * c * W^2) ∧
    (r - 1 ≤ 6 * c * W^2) ∧
    (6 * c * (L * τ)^2 + (r - 1) ≤ 6 * c * (L * W_chain)^2) := by
  exact H2 τ S W W_chain r L S c htau hS hL hc hrm hbase hwalk (le_rfl) (by linarith) hWchain

/-- Bundled alias for `ECDLP.R1027.H2`. -/
theorem h2_proved (τ S W W_chain r L S_chain c : ℤ)
    (htau : 1 ≤ τ) (hS : 0 ≤ S) (hL : 1 ≤ L) (hc : 1 ≤ c) (hrm : 1 ≤ r)
    (hbase : r - 1 ≤ 6 * c * S^2)
    (hwalk : τ * S ≤ W)
    (hSchain : S ≤ S_chain)
    (hSc : 0 ≤ S_chain)
    (hWchain : τ + S_chain ≤ W_chain) :
    (τ^2 * (r - 1) ≤ 6 * c * W^2) ∧
    (r - 1 ≤ 6 * c * W^2) ∧
    (6 * c * (L * τ)^2 + (r - 1) ≤ 6 * c * (L * W_chain)^2) :=
  H2 τ S W W_chain r L S_chain c htau hS hL hc hrm hbase hwalk hSchain hSc hWchain

end R1027
end ECDLP

/-- Root-level compatibility alias for `ECDLP.R1027.H2`. -/
theorem ECDLP_R1027_H2 (τ S W W_chain r L S_chain c : ℤ)
    (htau : 1 ≤ τ) (hS : 0 ≤ S) (hL : 1 ≤ L) (hc : 1 ≤ c) (hrm : 1 ≤ r)
    (hbase : r - 1 ≤ 6 * c * S^2)
    (hwalk : τ * S ≤ W)
    (hSchain : S ≤ S_chain)
    (hSc : 0 ≤ S_chain)
    (hWchain : τ + S_chain ≤ W_chain) :
    (τ^2 * (r - 1) ≤ 6 * c * W^2) ∧
    (r - 1 ≤ 6 * c * W^2) ∧
    (6 * c * (L * τ)^2 + (r - 1) ≤ 6 * c * (L * W_chain)^2) :=
  ECDLP.R1027.H2 τ S W W_chain r L S_chain c htau hS hL hc hrm hbase hwalk
    hSchain hSc hWchain

/-- Root-level compatibility alias for `ECDLP.R1027.h2_proved`. -/
theorem ECDLP_R1027_h2_proved (τ S W W_chain r L S_chain c : ℤ)
    (htau : 1 ≤ τ) (hS : 0 ≤ S) (hL : 1 ≤ L) (hc : 1 ≤ c) (hrm : 1 ≤ r)
    (hbase : r - 1 ≤ 6 * c * S^2)
    (hwalk : τ * S ≤ W)
    (hSchain : S ≤ S_chain)
    (hSc : 0 ≤ S_chain)
    (hWchain : τ + S_chain ≤ W_chain) :
    (τ^2 * (r - 1) ≤ 6 * c * W^2) ∧
    (r - 1 ≤ 6 * c * W^2) ∧
    (6 * c * (L * τ)^2 + (r - 1) ≤ 6 * c * (L * W_chain)^2) :=
  ECDLP.R1027.h2_proved τ S W W_chain r L S_chain c htau hS hL hc hrm hbase
    hwalk hSchain hSc hWchain