import Mathlib
import Mathlib.Tactic

/-!
# `ECDLP.R1129.H1`: Maurer Implicit-Representation CDH-to-ECDLP Query Conservation

This file proves, with zero `sorry` and zero custom axioms, the arithmetic
query-conservation statement `ECDLP.R1129.H1`.

## Mathematical setting

Maurer's reduction embeds the unknown scalar `n = log_P(Q) mod r` as the
`x`-coordinate of a point on a `B`-smooth auxiliary curve and performs the
group arithmetic in implicit representation using a CDH oracle.  We model the
cost accounting abstractly:

* `c_op >= 1` oracle calls per operation and `b >= 1` steps, with
  `c_op * b <= Q_CDH` total oracle operations;
* an oracle cost `C_CDH >= 1` per oracle call, so that
  `Q_CDH * C_CDH <= W_ora` is the oracle-work budget;
* a sub-DLP smoothness floor `B <= W_sub ^ 2` with `B` the smooth-factor
  work bound;
* total work `W_tot` with `W_ora + W_sub <= W_tot`.

The proved content is the following three implications over `ℕ`:

1. **Oracle-work conservation.**  `c_op * b * C_CDH + W_sub <= W_tot`.
   Since `C_CDH >= 1`, one has `c_op * b * C_CDH <= Q_CDH * C_CDH <= W_ora`,
   hence the full query-plus-sub-DLP workload is bounded by `W_tot`.

2. **Squared-work conservation.**  `(c_op * b * C_CDH) ^ 2 + B <= W_tot ^ 2`.
   The oracle-work term is bounded by `W_ora`, the smoothness term by
   `W_sub ^ 2`, and `W_ora ^ 2 + W_sub ^ 2 <= (W_ora + W_sub) ^ 2 <= W_tot ^ 2`.

3. **Explicit-key collapse.**  If `r <= C_CDH ^ 2`, then
   `(c_op * b) ^ 2 * r + B <= W_tot ^ 2` and `r <= W_tot ^ 2`.
   Indeed `r <= C_CDH ^ 2` gives
   `(c_op * b) ^ 2 * r <= (c_op * b) ^ 2 * C_CDH ^ 2 = (c_op * b * C_CDH) ^ 2`,
   and `r <= C_CDH ^ 2 <= (c_op * b * C_CDH) ^ 2 <= W_tot ^ 2`.

The statement treats `c_op`, `b`, `Q_CDH`, `C_CDH`, `W_ora`, `W_sub`, `W_tot`,
`B`, and `r` as abstract natural numbers; no curve or field axioms are needed.
The file is standalone, imports only `Mathlib`, and contains no `sorry`, no
custom axioms, and no `#eval` / `#command` artifacts.
-/

namespace ECDLP
namespace R1129

/-- Maurer implicit-representation CDH-to-ECDLP query and smooth-factor
conservation.

For natural numbers `c_op`, `b`, `Q_CDH`, `C_CDH`, `W_ora`, `W_sub`, `W_tot`,
`B`, and `r`, assume `1 <= c_op`, `1 <= b`, `c_op * b <= Q_CDH`,
`1 <= C_CDH`, `Q_CDH * C_CDH <= W_ora`, `B <= W_sub * W_sub`, and
`W_ora + W_sub <= W_tot`.  Then

* `c_op * b * C_CDH + W_sub <= W_tot`;
* `(c_op * b * C_CDH) ^ 2 + B <= W_tot ^ 2`;
* if `r <= C_CDH ^ 2`, then `(c_op * b) ^ 2 * r + B <= W_tot ^ 2` and
  `r <= W_tot ^ 2`. -/
theorem H1 (c_op b Q_CDH C_CDH W_ora W_sub W_tot B r : ℕ)
    (h_cop : 1 ≤ c_op)
    (h_b : 1 ≤ b)
    (h_copb : c_op * b ≤ Q_CDH)
    (h_cdh : 1 ≤ C_CDH)
    (h_qcdh : Q_CDH * C_CDH ≤ W_ora)
    (h_B : B ≤ W_sub * W_sub)
    (h_tot : W_ora + W_sub ≤ W_tot) :
    c_op * b * C_CDH + W_sub ≤ W_tot ∧
    (c_op * b * C_CDH) ^ 2 + B ≤ W_tot ^ 2 ∧
    (r ≤ C_CDH ^ 2 →
      (c_op * b) ^ 2 * r + B ≤ W_tot ^ 2 ∧ r ≤ W_tot ^ 2) := by
  -- `c_op * b >= 1` follows from `c_op >= 1` and `b >= 1`.
  have hcb1 : 1 ≤ c_op * b := Nat.mul_le_mul h_cop h_b
  -- Oracle-work conservation: the implicit-operation count times the per-call
  -- oracle cost is bounded by `W_ora`, since `C_CDH >= 1`.
  have h1 : c_op * b * C_CDH ≤ Q_CDH * C_CDH :=
    Nat.mul_le_mul_right C_CDH h_copb
  have ht : c_op * b * C_CDH ≤ W_ora := le_trans h1 h_qcdh
  -- (i) Add the sub-DLP budget to both sides and use the total-work bound.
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
    have htoz : (W_ora : ℤ) + (W_sub : ℤ) ≤ (W_tot : ℤ) :=
      by exact_mod_cast h_tot
    have hz : (W_ora : ℤ) ^ 2 + (W_sub : ℤ) ^ 2 ≤ (W_tot : ℤ) ^ 2 := by
      nlinarith [sq_nonneg (W_ora : ℤ), sq_nonneg (W_sub : ℤ)]
    exact_mod_cast hz
  have h4 : (c_op * b * C_CDH) ^ 2 + B ≤ W_tot ^ 2 :=
    le_trans hsum hfinal
  -- (iii) Under `r <= C_CDH ^ 2`, compare the explicit key work with (ii).
  refine ⟨h3, h4, ?_⟩
  intro hr
  have hprod : (c_op * b) ^ 2 * r ≤ (c_op * b) ^ 2 * C_CDH ^ 2 :=
    Nat.mul_le_mul_left _ hr
  have heq : (c_op * b) ^ 2 * C_CDH ^ 2 = (c_op * b * C_CDH) ^ 2 := by
    ring
  have htr : (c_op * b) ^ 2 * r ≤ (c_op * b * C_CDH) ^ 2 := by
    simpa [heq] using hprod
  have hcl : (c_op * b) ^ 2 * r + B ≤ (c_op * b * C_CDH) ^ 2 + B :=
    Nat.add_le_add_right htr B
  have hcl_tot : (c_op * b) ^ 2 * r + B ≤ W_tot ^ 2 := le_trans hcl h4
  -- The key `r` itself is bounded because `c_op * b >= 1`.
  have hC_le_t : C_CDH ≤ c_op * b * C_CDH := by
    have hmul0 := Nat.mul_le_mul_left C_CDH hcb1
    have hmul : C_CDH ≤ C_CDH * (c_op * b) := by
      simpa [mul_one] using hmul0
    simpa [mul_assoc, mul_comm, mul_left_comm] using hmul
  have hCr2 : C_CDH ^ 2 ≤ (c_op * b * C_CDH) ^ 2 :=
    Nat.pow_le_pow_left hC_le_t 2
  have hr2 : r ≤ (c_op * b * C_CDH) ^ 2 := le_trans hr hCr2
  have ht2le : (c_op * b * C_CDH) ^ 2 ≤ (c_op * b * C_CDH) ^ 2 + B :=
    Nat.le_add_right ((c_op * b * C_CDH) ^ 2) B
  have hr_tot : r ≤ W_tot ^ 2 := le_trans hr2 (le_trans ht2le h4)
  exact ⟨hcl_tot, hr_tot⟩

end R1129
end ECDLP
