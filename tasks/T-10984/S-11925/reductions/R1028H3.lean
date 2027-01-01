import Mathlib

/-!
# R1028 Step 3: `G_6`-quotient Jacobian mixed-addition field-multiplication
work conservation (`ECDLP.R1028.H3`)

## Scope

This standalone file formalizes the arithmetic core of the
`G_6`-quotient Jacobian mixed-addition field-multiplication work
conservation for the prime-order `j = 0` CM curve family
`E_b / F_p : y^2 = x^3 + b` with cofactor `h = 1`.

The exact computational model used below is:

* all work quantities are integer nonnegative quantities (`ℤ`);
* `c ≥ 1` is the collision/success constant of the calibrated
  `G_6`-quotient birthday bound;
* a Jacobian-affine mixed addition costs `8*M + 3*S` field
  multiplications with `M ≥ 1` and `S ≥ 0`, hence
  `M_mix ≥ 8` field multiplications per mixed addition;
* `r ≥ 1` is the prime-order subgroup order, with the base step budget
  satisfying `r - 1 ≤ 6 * c * W_step^2`;
* `W_step ≥ 0` is the base step budget;
* `W_mul ≥ 0` is the total field-multiplication work, with
  `M_mix * W_step ≤ W_mul`.

Under exactly these hypotheses the file proves

```
M_mix^2 * (r - 1) ≤ 6 * c * W_mul^2
64 * (r - 1) ≤ 6 * c * W_mul^2
r - 1 ≤ 6 * c * W_mul^2
```

which confirms that the mixed-addition field-multiplication work cannot
beat the calibrated `sqrt(6)` order-6 `G_6` Pollard-rho baseline.

The file uses `ℤ` for all arithmetic variables so that the inequalities
are exact integer statements without truncated natural subtraction.  It
has no `sorry` and no custom axioms; only standard library axioms are used.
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

/-- A mixed addition costs `8*M + 3*S` field multiplications with
    `M ≥ 1` and `S ≥ 0`, hence at least 8 field multiplications. -/
theorem mix_ge_eight (M S : ℤ) (hM : 1 ≤ M) (hS : 0 ≤ S) : 8 ≤ 8 * M + 3 * S := by
  nlinarith

/-- Mixed-addition field-multiplication work conservation
    `ECDLP.R1028.H3`. -/
theorem h3_inequalities (c M_mix r W_step W_mul : ℤ)
    (hc : 1 ≤ c) (hM : 8 ≤ M_mix) (hS : 0 ≤ W_step) (hW : 0 ≤ W_mul)
    (hrm : 1 ≤ r)
    (hbase : r - 1 ≤ 6 * c * W_step^2)
    (hwork : M_mix * W_step ≤ W_mul) :
    (M_mix^2 * (r - 1) ≤ 6 * c * W_mul^2) ∧
    (64 * (r - 1) ≤ 6 * c * W_mul^2) ∧
    (r - 1 ≤ 6 * c * W_mul^2) := by
  have hM1 : 1 ≤ M_mix := by nlinarith
  have hr_nonneg : 0 ≤ r - 1 := sub_nonneg.mpr (by linarith)
  have hM2_ge_64 : 64 ≤ M_mix^2 := by
    have h1 : 0 ≤ M_mix - 8 := sub_nonneg.mpr hM
    have h2 : 0 ≤ M_mix + 8 := by nlinarith [hM]
    have hprod : 0 ≤ (M_mix - 8) * (M_mix + 8) := mul_nonneg h1 h2
    have hident : M_mix^2 - 64 = (M_mix - 8) * (M_mix + 8) := by ring
    have hdiff : 0 ≤ M_mix^2 - 64 := by
      rw [hident]
      exact hprod
    linarith
  have hWstep_le_ms : W_step ≤ M_mix * W_step := by
    have htmp : 0 ≤ W_step * (M_mix - 1) := mul_nonneg hS (sub_nonneg.mpr (by nlinarith))
    nlinarith
  have hW_le_Wmul : W_step ≤ W_mul := le_trans hWstep_le_ms hwork
  have hstep_sq_le : W_step^2 ≤ W_mul^2 := sq_le_sq_of_nonneg hS hW_le_Wmul
  have h6c_nonneg : 0 ≤ 6 * c := by nlinarith [hc]
  have hC3 : r - 1 ≤ 6 * c * W_mul^2 := by
    have h := mul_le_mul_of_nonneg_left hstep_sq_le h6c_nonneg
    exact le_trans hbase h
  have hM1_nonneg : 0 ≤ M_mix := by nlinarith
  have hms_nonneg : 0 ≤ M_mix * W_step := mul_nonneg hM1_nonneg hS
  have hsq_work : (M_mix * W_step)^2 ≤ W_mul^2 := sq_le_sq_of_nonneg hms_nonneg hwork
  have hC1 : M_mix^2 * (r - 1) ≤ 6 * c * W_mul^2 := by
    have h1a : M_mix^2 * (r - 1) ≤ M_mix^2 * (6 * c * W_step^2) :=
      mul_le_mul_of_nonneg_left hbase (sq_nonneg M_mix)
    have h1b : M_mix^2 * (6 * c * W_step^2) = 6 * c * (M_mix * W_step)^2 := by ring
    have h1c : 6 * c * (M_mix * W_step)^2 ≤ 6 * c * W_mul^2 :=
      mul_le_mul_of_nonneg_left hsq_work h6c_nonneg
    calc
      M_mix^2 * (r - 1) ≤ M_mix^2 * (6 * c * W_step^2) := h1a
      _ = 6 * c * (M_mix * W_step)^2 := h1b
      _ ≤ 6 * c * W_mul^2 := h1c
  have h2a : 64 * (r - 1) ≤ M_mix^2 * (r - 1) :=
    mul_le_mul_of_nonneg_right hM2_ge_64 hr_nonneg
  have hC2 : 64 * (r - 1) ≤ 6 * c * W_mul^2 := le_trans h2a hC1
  exact ⟨hC1, hC2, hC3⟩

/-- Bundled main theorem `ECDLP.R1028.H3`. -/
theorem H3 (c M_mix r W_step W_mul : ℤ)
    (hc : 1 ≤ c) (hM : 8 ≤ M_mix) (hS : 0 ≤ W_step) (hW : 0 ≤ W_mul)
    (hrm : 1 ≤ r)
    (hbase : r - 1 ≤ 6 * c * W_step^2)
    (hwork : M_mix * W_step ≤ W_mul) :
    (M_mix^2 * (r - 1) ≤ 6 * c * W_mul^2) ∧
    (64 * (r - 1) ≤ 6 * c * W_mul^2) ∧
    (r - 1 ≤ 6 * c * W_mul^2) :=
  h3_inequalities c M_mix r W_step W_mul hc hM hS hW hrm hbase hwork

/-- Alias for the bundled main theorem. -/
theorem h3_proved (c M_mix r W_step W_mul : ℤ)
    (hc : 1 ≤ c) (hM : 8 ≤ M_mix) (hS : 0 ≤ W_step) (hW : 0 ≤ W_mul)
    (hrm : 1 ≤ r)
    (hbase : r - 1 ≤ 6 * c * W_step^2)
    (hwork : M_mix * W_step ≤ W_mul) :
    (M_mix^2 * (r - 1) ≤ 6 * c * W_mul^2) ∧
    (64 * (r - 1) ≤ 6 * c * W_mul^2) ∧
    (r - 1 ≤ 6 * c * W_mul^2) :=
  H3 c M_mix r W_step W_mul hc hM hS hW hrm hbase hwork

end R1028
end ECDLP

/-- Root-level compatibility alias for `ECDLP.R1028.H3`. -/
theorem ECDLP_R1028_H3 (c M_mix r W_step W_mul : ℤ)
    (hc : 1 ≤ c) (hM : 8 ≤ M_mix) (hS : 0 ≤ W_step) (hW : 0 ≤ W_mul)
    (hrm : 1 ≤ r)
    (hbase : r - 1 ≤ 6 * c * W_step^2)
    (hwork : M_mix * W_step ≤ W_mul) :
    (M_mix^2 * (r - 1) ≤ 6 * c * W_mul^2) ∧
    (64 * (r - 1) ≤ 6 * c * W_mul^2) ∧
    (r - 1 ≤ 6 * c * W_mul^2) :=
  ECDLP.R1028.H3 c M_mix r W_step W_mul hc hM hS hW hrm hbase hwork

/-- Root-level compatibility alias for `ECDLP.R1028.h3_proved`. -/
theorem ECDLP_R1028_h3_proved (c M_mix r W_step W_mul : ℤ)
    (hc : 1 ≤ c) (hM : 8 ≤ M_mix) (hS : 0 ≤ W_step) (hW : 0 ≤ W_mul)
    (hrm : 1 ≤ r)
    (hbase : r - 1 ≤ 6 * c * W_step^2)
    (hwork : M_mix * W_step ≤ W_mul) :
    (M_mix^2 * (r - 1) ≤ 6 * c * W_mul^2) ∧
    (64 * (r - 1) ≤ 6 * c * W_mul^2) ∧
    (r - 1 ≤ 6 * c * W_mul^2) :=
  ECDLP.R1028.h3_proved c M_mix r W_step W_mul hc hM hS hW hrm hbase hwork
