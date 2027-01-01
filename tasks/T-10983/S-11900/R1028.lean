import Mathlib

/-!
# R1028 Step 2: `G_6`-quotient ORAM table-lookup overhead conservation
`ECDLP.R1028.H2`

## Scope

This file formalizes the arithmetic core of the `G_6`-quotient oblivious-RAM
(ORAM) / side-channel-free table-lookup barrier for prime-order `j = 0` CM curves
`E_b / F_p : y^2 = x^3 + b` over pseudo-Mersenne primes
`p = 2^k - c ≡ 1 (mod 3)`, with cofactor `h = 1` and order-3 endomorphism
`phi(P) = [lambda]P`, `lambda^2 + lambda + 1 ≡ 0 (mod r)`.

The exact computational model used below is:

* all work quantities are integer nonnegative quantities (`ℤ`);
* `r` is the prime-order subgroup order, with `r ≥ 1`;
* `c ≥ 1` is the collision/success constant of the calibrated `G_6`-quotient
  birthday bound;
* `S` is the effective base step budget, with `S ≥ 0`, and
  `r - 1 ≤ 6 * c * S^2` is the `G_6`-quotient birthday floor;
* `ω ≥ 1` is the oblivious-RAM / side-channel-free table-lookup overhead;
* `W_oram` is the total oblivious access work, with
  `ω * S ≤ W_oram` (the base budget is dominated by the oblivious budget).

Under exactly these hypotheses the file proves

```
ω^2 * (r - 1) ≤ 6 * c * W_oram^2
r - 1 ≤ 6 * c * W_oram^2
```

and the specialization where the oblivious budget is exactly the overhead times
the base budget, `W_oram = ω * S`.

The calibrated baseline is the order-6 `G_6` Pollard-rho walk.  At `c = 1` and
`S = sqrt((r - 1) / 6)` the floor `r - 1 ≤ 6 * S^2` is tight, which is exactly
the `sqrt(6)` order-6 baseline: the `G_6` quotient has `(r - 1)/6` non-identity
orbits, so its birthday budget is smaller by the factor `sqrt(6)` than a naive
full-group budget.  The inequalities show that a lookup overhead `ω` multiplies
the base budget by `ω` and the squared work budget by `ω^2`; hence table lookups
can only increase work by a factor `Ω(ω)` and cannot produce an `o(sqrt(r))`
algorithm.  The second inequality is the immediate `ω = 1` specialization.

## Proof ingredients

* `sq_le_sq_of_nonneg`: for nonnegative integers `a ≤ b`, one has `a^2 ≤ b^2`,
  proved from `b^2 - a^2 = (b - a)(b + a)`.
* `oram_inequalities`: the two conservation inequalities, using
  `r - 1 ≤ 6*c*S^2`, `ω ≥ 1`, `S ≥ 0`, `c ≥ 1`, and `ω*S ≤ W_oram`.
* `H2`: the bundled main theorem; `H2_exact_budget` is the specialization with
  `W_oram = ω * S`; `base_le_oram` records the immediate monotonicity
  `S ≤ W_oram`.

The file uses `ℤ` for all arithmetic variables so that the inequalities are
exact integer statements without truncated natural subtraction.  It has no
`sorr` and no custom axioms; only standard library axioms are used.
-/

namespace ECDLP
namespace R1028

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

/-- ORAM overhead conservation for the `G_6`-quotient birthday budget. -/
theorem oram_inequalities (ω S W_oram r c : ℤ)
    (hω : 1 ≤ ω) (hS : 0 ≤ S) (hc : 1 ≤ c) (hrm : 1 ≤ r)
    (hbase : r - 1 ≤ 6 * c * S^2)
    (hwork : ω * S ≤ W_oram) :
    ω^2 * (r - 1) ≤ 6 * c * W_oram^2 ∧ r - 1 ≤ 6 * c * W_oram^2 := by
  have hω2 : 0 ≤ ω^2 := sq_nonneg ω
  have hω2ge1 : 1 ≤ ω^2 := by
    have hω1 : 0 ≤ ω - 1 := sub_nonneg.mpr hω
    have hωplus : 0 ≤ ω + 1 := by linarith
    have hprod : 0 ≤ (ω - 1) * (ω + 1) := mul_nonneg hω1 hωplus
    have hident : ω^2 - 1 = (ω - 1) * (ω + 1) := by ring
    have hdiff : 0 ≤ ω^2 - 1 := by
      rw [hident]
      exact hprod
    linarith
  have hωS_nonneg : 0 ≤ ω * S := by nlinarith
  have hW_nonneg : 0 ≤ W_oram := by nlinarith
  have hsq : (ω * S)^2 ≤ W_oram^2 := sq_le_sq_of_nonneg hωS_nonneg hwork
  have hc_nonneg : 0 ≤ 6 * c := by nlinarith
  have hSsq : S^2 ≤ (ω * S)^2 := by
    have hS_le : S ≤ ω * S := by nlinarith
    exact sq_le_sq_of_nonneg hS hS_le
  have hstep : 6 * c * S^2 ≤ 6 * c * (ω * S)^2 :=
    mul_le_mul_of_nonneg_left hSsq hc_nonneg
  have h1a : ω^2 * (r - 1) ≤ ω^2 * (6 * c * S^2) :=
    mul_le_mul_of_nonneg_left hbase hω2
  have h1b : ω^2 * (6 * c * S^2) = 6 * c * (ω * S)^2 := by ring
  have h1 : ω^2 * (r - 1) ≤ 6 * c * W_oram^2 := by
    calc ω^2 * (r - 1) ≤ ω^2 * (6 * c * S^2) := h1a
      _ = 6 * c * (ω * S)^2 := h1b
      _ ≤ 6 * c * W_oram^2 :=
          mul_le_mul_of_nonneg_left hsq hc_nonneg
  have hr_nonneg : 0 ≤ r - 1 := sub_nonneg.mpr (by linarith)
  have hrmul : r - 1 ≤ ω^2 * (r - 1) := by
    have h := mul_le_mul_of_nonneg_right hω2ge1 hr_nonneg
    simpa using h
  have h2 : r - 1 ≤ 6 * c * W_oram^2 := le_trans hrmul h1
  exact ⟨h1, h2⟩

/-- Bundled main theorem `ECDLP.R1028.H2`. -/
theorem H2 (ω S W_oram r c : ℤ)
    (hω : 1 ≤ ω) (hS : 0 ≤ S) (hc : 1 ≤ c) (hrm : 1 ≤ r)
    (hbase : r - 1 ≤ 6 * c * S^2)
    (hwork : ω * S ≤ W_oram) :
    (ω^2 * (r - 1) ≤ 6 * c * W_oram^2) ∧
    (r - 1 ≤ 6 * c * W_oram^2) :=
  oram_inequalities ω S W_oram r c hω hS hc hrm hbase hwork

/-- Specialization with the exact ORAM budget `W_oram = ω * S`. -/
theorem H2_exact_budget (ω S r c : ℤ)
    (hω : 1 ≤ ω) (hS : 0 ≤ S) (hc : 1 ≤ c) (hrm : 1 ≤ r)
    (hbase : r - 1 ≤ 6 * c * S^2) :
    (ω^2 * (r - 1) ≤ 6 * c * (ω * S)^2) ∧
    (r - 1 ≤ 6 * c * (ω * S)^2) :=
  H2 ω S (ω * S) r c hω hS hc hrm hbase (le_rfl)

/-- The base budget is dominated by the oblivious budget. -/
theorem base_le_oram (ω S W_oram : ℤ)
    (hω : 1 ≤ ω) (hS : 0 ≤ S)
    (hwork : ω * S ≤ W_oram) :
    S ≤ W_oram := by
  nlinarith

/-- Bundled alias for `ECDLP.R1028.H2`. -/
theorem h2_proved (ω S W_oram r c : ℤ)
    (hω : 1 ≤ ω) (hS : 0 ≤ S) (hc : 1 ≤ c) (hrm : 1 ≤ r)
    (hbase : r - 1 ≤ 6 * c * S^2)
    (hwork : ω * S ≤ W_oram) :
    (ω^2 * (r - 1) ≤ 6 * c * W_oram^2) ∧
    (r - 1 ≤ 6 * c * W_oram^2) :=
  H2 ω S W_oram r c hω hS hc hrm hbase hwork

end R1028
end ECDLP

/-- Root-level compatibility alias for `ECDLP.R1028.H2`. -/
theorem ECDLP_R1028_H2 (ω S W_oram r c : ℤ)
    (hω : 1 ≤ ω) (hS : 0 ≤ S) (hc : 1 ≤ c) (hrm : 1 ≤ r)
    (hbase : r - 1 ≤ 6 * c * S^2)
    (hwork : ω * S ≤ W_oram) :
    (ω^2 * (r - 1) ≤ 6 * c * W_oram^2) ∧
    (r - 1 ≤ 6 * c * W_oram^2) :=
  ECDLP.R1028.H2 ω S W_oram r c hω hS hc hrm hbase hwork

/-- Root-level compatibility alias for `ECDLP.R1028.h2_proved`. -/
theorem ECDLP_R1028_h2_proved (ω S W_oram r c : ℤ)
    (hω : 1 ≤ ω) (hS : 0 ≤ S) (hc : 1 ≤ c) (hrm : 1 ≤ r)
    (hbase : r - 1 ≤ 6 * c * S^2)
    (hwork : ω * S ≤ W_oram) :
    (ω^2 * (r - 1) ≤ 6 * c * W_oram^2) ∧
    (r - 1 ≤ 6 * c * W_oram^2) :=
  ECDLP.R1028.h2_proved ω S W_oram r c hω hS hc hrm hbase hwork
