import Mathlib
import Mathlib.Tactic

/-!
# `ECDLP.R1029.H1`: `G_6`-quotient Maurer CDH-to-ECDLP query conservation

This standalone file proves, with zero `sorry` and zero custom axioms, the
arithmetic query- and smooth-factor-conservation statement
`ECDLP.R1029.H1`.

## Setting

For prime-order `j = 0` CM curves `E_b / F_p : y^2 = x^3 + b` with
automorphism group `G_6 = <-1, phi>`, Maurer's CDH-to-ECDLP reduction embeds
`n = log_P(Q) mod r` as the `x`-coordinate of a point on a `B`-smooth auxiliary
curve and executes group arithmetic in implicit representation using a CDH
oracle.  We model the cost accounting abstractly over `ℕ`:

* `c_op >= 1` oracle calls per operation and `b >= 1` steps, with
  `c_op * b <= Q_CDH` total oracle operations;
* an oracle cost `C_CDH >= 1` per call, so `Q_CDH * C_CDH <= W_ora`;
* a `B`-smooth sub-DLP floor `B <= W_sub ^ 2`;
* total work `W_ora + W_sub <= W_tot`;
* `r` is the prime subgroup order, `c` the calibrated `G_6` birthday constant.

The three proved conjuncts are:

1. `c_op * b * C_CDH + W_sub <= W_tot`;
2. `(c_op * b * C_CDH) ^ 2 + B <= W_tot ^ 2`;
3. under the `G_6`-accelerated generic CDH floor
   `r - 1 <= 6 * c * C_CDH ^ 2`, both
   `(c_op * b) ^ 2 * (r - 1) + 6 * c * B <= 6 * c * W_tot ^ 2` and
   `r - 1 <= 6 * c * W_tot ^ 2`.

Only standard Lean/Mathlib axioms are used; the file contains no `sorry`,
no custom axioms, and no `#` commands.
-/

namespace ECDLP
namespace R1029

/-- `G_6`-quotient Maurer CDH-to-ECDLP query and smooth-factor conservation.

For natural numbers `c_op`, `b`, `Q_CDH`, `C_CDH`, `W_ora`, `W_sub`, `W_tot`,
`B`, `r`, and `c`, assume `1 <= c_op`, `1 <= b`, `c_op * b <= Q_CDH`,
`1 <= C_CDH`, `Q_CDH * C_CDH <= W_ora`, `B <= W_sub * W_sub`, and
`W_ora + W_sub <= W_tot`.  Then

* `c_op * b * C_CDH + W_sub <= W_tot`;
* `(c_op * b * C_CDH) ^ 2 + B <= W_tot ^ 2`;
* if `r - 1 <= 6 * c * C_CDH ^ 2`, then
  `(c_op * b) ^ 2 * (r - 1) + 6 * c * B <= 6 * c * W_tot ^ 2` and
  `r - 1 <= 6 * c * W_tot ^ 2`. -/
theorem H1 (c_op b Q_CDH C_CDH W_ora W_sub W_tot B r c : ℕ)
    (h_cop : 1 ≤ c_op)
    (h_b : 1 ≤ b)
    (h_copb : c_op * b ≤ Q_CDH)
    (h_cdh : 1 ≤ C_CDH)
    (h_qcdh : Q_CDH * C_CDH ≤ W_ora)
    (h_B : B ≤ W_sub * W_sub)
    (h_tot : W_ora + W_sub ≤ W_tot) :
    c_op * b * C_CDH + W_sub ≤ W_tot ∧
    (c_op * b * C_CDH) ^ 2 + B ≤ W_tot ^ 2 ∧
    (r - 1 ≤ 6 * c * C_CDH ^ 2 →
      (c_op * b) ^ 2 * (r - 1) + 6 * c * B ≤ 6 * c * W_tot ^ 2 ∧
      r - 1 ≤ 6 * c * W_tot ^ 2) := by
  -- `c_op * b >= 1` follows from `c_op >= 1` and `b >= 1`.
  have hcb1 : 1 ≤ c_op * b := Nat.mul_le_mul h_cop h_b
  -- Oracle-work conservation: total implicit operations times the per-call
  -- oracle cost are bounded by the oracle budget `W_ora`.
  have h1 : c_op * b * C_CDH ≤ Q_CDH * C_CDH :=
    Nat.mul_le_mul_right C_CDH h_copb
  have ht : c_op * b * C_CDH ≤ W_ora := le_trans h1 h_qcdh
  have hwa : W_ora ≤ W_ora + W_sub := Nat.le_add_right W_ora W_sub
  have htw : c_op * b * C_CDH ≤ W_tot := le_trans ht (le_trans hwa h_tot)
  -- (i) Add the sub-DLP budget and apply total-work conservation.
  have h2 : c_op * b * C_CDH + W_sub ≤ W_ora + W_sub :=
    Nat.add_le_add_right ht W_sub
  have h3 : c_op * b * C_CDH + W_sub ≤ W_tot := le_trans h2 h_tot
  -- (ii) Square the oracle-work bound and add the smoothness floor.
  have ht2 : (c_op * b * C_CDH) ^ 2 ≤ W_ora ^ 2 :=
    Nat.pow_le_pow_left ht 2
  have hB2 : B ≤ W_sub ^ 2 := by simpa [pow_two] using h_B
  have hsum : (c_op * b * C_CDH) ^ 2 + B ≤ W_ora ^ 2 + W_sub ^ 2 :=
    Nat.add_le_add ht2 hB2
  have hfinal : W_ora ^ 2 + W_sub ^ 2 ≤ W_tot ^ 2 := by
    have htoz : (W_ora : ℤ) + (W_sub : ℤ) ≤ (W_tot : ℤ) := by
      exact_mod_cast h_tot
    have hz : (W_ora : ℤ) ^ 2 + (W_sub : ℤ) ^ 2 ≤ (W_tot : ℤ) ^ 2 := by
      nlinarith [sq_nonneg (W_ora : ℤ), sq_nonneg (W_sub : ℤ)]
    exact_mod_cast hz
  have h4 : (c_op * b * C_CDH) ^ 2 + B ≤ W_tot ^ 2 :=
    le_trans hsum hfinal
  -- (iii) Under the `G_6` CDH floor `r - 1 <= 6 * c * C_CDH ^ 2`, transfer
  -- the oracle and smoothness budgets into the squared total work bound.
  refine ⟨h3, h4, ?_⟩
  intro hfloor
  -- `C_CDH <= c_op * b * C_CDH <= W_tot`, hence `C_CDH^2 <= W_tot^2`.
  have hC_le : C_CDH ≤ c_op * b * C_CDH := by
    calc
      C_CDH = C_CDH * 1 := by rw [mul_one]
      _ ≤ C_CDH * (c_op * b) := Nat.mul_le_mul_left C_CDH hcb1
      _ = c_op * b * C_CDH := by ring
  have hC_tot : C_CDH ≤ W_tot := le_trans hC_le htw
  have hC_sq : C_CDH ^ 2 ≤ W_tot ^ 2 := Nat.pow_le_pow_left hC_tot 2
  have h6c_mono : 6 * c * C_CDH ^ 2 ≤ 6 * c * W_tot ^ 2 :=
    Nat.mul_le_mul_left (6 * c) hC_sq
  have hr_tot : r - 1 ≤ 6 * c * W_tot ^ 2 := le_trans hfloor h6c_mono
  -- First term: `(c_op * b)^2 (r - 1) <= 6 c (c_op * b C_CDH)^2 <= 6 c W_ora^2`.
  have hA : (c_op * b) ^ 2 * (r - 1) ≤
      (c_op * b) ^ 2 * (6 * c * C_CDH ^ 2) :=
    Nat.mul_le_mul_left ((c_op * b) ^ 2) hfloor
  have hAeq : (c_op * b) ^ 2 * (6 * c * C_CDH ^ 2) =
      6 * c * (c_op * b * C_CDH) ^ 2 := by ring
  have hA2 : (c_op * b) ^ 2 * (r - 1) ≤
      6 * c * (c_op * b * C_CDH) ^ 2 := by
    calc
      (c_op * b) ^ 2 * (r - 1)
          ≤ (c_op * b) ^ 2 * (6 * c * C_CDH ^ 2) := hA
      _ = 6 * c * (c_op * b * C_CDH) ^ 2 := hAeq
  have hBpart : 6 * c * B ≤ 6 * c * W_sub ^ 2 :=
    Nat.mul_le_mul_left (6 * c) hB2
  have hsum' : (c_op * b) ^ 2 * (r - 1) + 6 * c * B ≤
      6 * c * ((c_op * b * C_CDH) ^ 2 + W_sub ^ 2) := by
    calc
      (c_op * b) ^ 2 * (r - 1) + 6 * c * B
          ≤ 6 * c * (c_op * b * C_CDH) ^ 2 + 6 * c * W_sub ^ 2 :=
            Nat.add_le_add hA2 hBpart
      _ = 6 * c * ((c_op * b * C_CDH) ^ 2 + W_sub ^ 2) := by ring
  have hinner : (c_op * b * C_CDH) ^ 2 + W_sub ^ 2 ≤ W_tot ^ 2 := by
    have hs : (c_op * b * C_CDH) ^ 2 ≤ W_ora ^ 2 :=
      Nat.pow_le_pow_left ht 2
    have h5 : (c_op * b * C_CDH) ^ 2 + W_sub ^ 2 ≤
        W_ora ^ 2 + W_sub ^ 2 := Nat.add_le_add_right hs (W_sub ^ 2)
    have h6 : W_ora ^ 2 + W_sub ^ 2 ≤ W_tot ^ 2 := by
      have htoz : (W_ora : ℤ) + (W_sub : ℤ) ≤ (W_tot : ℤ) := by
        exact_mod_cast h_tot
      have hz : (W_ora : ℤ) ^ 2 + (W_sub : ℤ) ^ 2 ≤ (W_tot : ℤ) ^ 2 := by
        nlinarith [sq_nonneg (W_ora : ℤ), sq_nonneg (W_sub : ℤ)]
      exact_mod_cast hz
    exact le_trans h5 h6
  have hfin : 6 * c * ((c_op * b * C_CDH) ^ 2 + W_sub ^ 2) ≤
      6 * c * W_tot ^ 2 := Nat.mul_le_mul_left (6 * c) hinner
  exact ⟨le_trans hsum' hfin, hr_tot⟩

/-- Compatibility alias for the bundled theorem `ECDLP.R1029.H1`. -/
theorem H1_proof (c_op b Q_CDH C_CDH W_ora W_sub W_tot B r c : ℕ)
    (h_cop : 1 ≤ c_op)
    (h_b : 1 ≤ b)
    (h_copb : c_op * b ≤ Q_CDH)
    (h_cdh : 1 ≤ C_CDH)
    (h_qcdh : Q_CDH * C_CDH ≤ W_ora)
    (h_B : B ≤ W_sub * W_sub)
    (h_tot : W_ora + W_sub ≤ W_tot) :
    c_op * b * C_CDH + W_sub ≤ W_tot ∧
    (c_op * b * C_CDH) ^ 2 + B ≤ W_tot ^ 2 ∧
    (r - 1 ≤ 6 * c * C_CDH ^ 2 →
      (c_op * b) ^ 2 * (r - 1) + 6 * c * B ≤ 6 * c * W_tot ^ 2 ∧
      r - 1 ≤ 6 * c * W_tot ^ 2) :=
  H1 c_op b Q_CDH C_CDH W_ora W_sub W_tot B r c
    h_cop h_b h_copb h_cdh h_qcdh h_B h_tot

/-- Version of `ECDLP.R1029.H1` with the `G_6` CDH floor as a separate
hypothesis, yielding the two (iii) conclusions directly. -/
theorem H1_floor (c_op b Q_CDH C_CDH W_ora W_sub W_tot B r c : ℕ)
    (h_cop : 1 ≤ c_op)
    (h_b : 1 ≤ b)
    (h_copb : c_op * b ≤ Q_CDH)
    (h_cdh : 1 ≤ C_CDH)
    (h_qcdh : Q_CDH * C_CDH ≤ W_ora)
    (h_B : B ≤ W_sub * W_sub)
    (h_tot : W_ora + W_sub ≤ W_tot)
    (h_floor : r - 1 ≤ 6 * c * C_CDH ^ 2) :
    c_op * b * C_CDH + W_sub ≤ W_tot ∧
    (c_op * b * C_CDH) ^ 2 + B ≤ W_tot ^ 2 ∧
    (c_op * b) ^ 2 * (r - 1) + 6 * c * B ≤ 6 * c * W_tot ^ 2 ∧
    r - 1 ≤ 6 * c * W_tot ^ 2 := by
  have h := H1 c_op b Q_CDH C_CDH W_ora W_sub W_tot B r c
    h_cop h_b h_copb h_cdh h_qcdh h_B h_tot
  exact ⟨h.1, h.2.1, h.2.2 h_floor⟩

end R1029
end ECDLP

/-- Root-level compatibility alias for `ECDLP.R1029.H1`. -/
theorem ECDLP_R1029_H1 (c_op b Q_CDH C_CDH W_ora W_sub W_tot B r c : ℕ)
    (h_cop : 1 ≤ c_op)
    (h_b : 1 ≤ b)
    (h_copb : c_op * b ≤ Q_CDH)
    (h_cdh : 1 ≤ C_CDH)
    (h_qcdh : Q_CDH * C_CDH ≤ W_ora)
    (h_B : B ≤ W_sub * W_sub)
    (h_tot : W_ora + W_sub ≤ W_tot) :
    c_op * b * C_CDH + W_sub ≤ W_tot ∧
    (c_op * b * C_CDH) ^ 2 + B ≤ W_tot ^ 2 ∧
    (r - 1 ≤ 6 * c * C_CDH ^ 2 →
      (c_op * b) ^ 2 * (r - 1) + 6 * c * B ≤ 6 * c * W_tot ^ 2 ∧
      r - 1 ≤ 6 * c * W_tot ^ 2) :=
  ECDLP.R1029.H1 c_op b Q_CDH C_CDH W_ora W_sub W_tot B r c
    h_cop h_b h_copb h_cdh h_qcdh h_B h_tot
