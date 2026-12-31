import Mathlib

/-!
# ECDLP.R1117.H3: High-Genus Divisor-Arithmetic Cancellation

For a genus-`g` (`g >= 1`) cover Jacobian, the Cantor/Mumford divisor-arithmetic
cost satisfies `C_g >= g` field operations per step, and the arithmetic work
dominates the per-step operation work via `W_arith >= C_g * W_ops`.

(a) the generic step floor `W_ops^2 >= r` implies
`W_arith^2 >= g^2 * r >= r`, and
(b) even a hypothetical genus-`g` step reduction `g * W_ops^2 >= r`
cancels completely to `W_arith^2 >= g * r >= r`.
-/

namespace ECDLP
namespace R1117

/-- Two-variable AM-GM inequality in natural numbers:
`4 * a * b <= (a + b)^2` for all `a, b : Nat`. -/
theorem amgm_sq (a b : Nat) : 4 * a * b <= (a + b) ^ 2 := by
  have h : (0 : Int) <= ((a : Int) - (b : Int)) ^ 2 := sq_nonneg _
  have hcast : ((4 * a * b : Nat) : Int) <= (((a + b) ^ 2 : Nat) : Int) := by
    push_cast
    nlinarith
  exact_mod_cast hcast

/-- Cost transfer: from `g <= C_g` and `C_g * W_ops <= W_arith`,
`g * W_ops <= W_arith`. -/
theorem step_cost (g C_g W_ops W_arith : Nat) (h_gc : g <= C_g) (h_wa : C_g * W_ops <= W_arith) : g * W_ops <= W_arith := by
  have h1 : g * W_ops <= C_g * W_ops := Nat.mul_le_mul_right W_ops h_gc
  exact le_trans h1 h_wa

/-- Squared-cost monotonicity: `g^2 * W_ops^2 <= (g * W_ops)^2`. -/
theorem sq_ge_g2_wops2 (g W_ops : Nat) : g ^ 2 * W_ops ^ 2 <= (g * W_ops) ^ 2 := by
  calc
    g ^ 2 * W_ops ^ 2 = (g * W_ops) ^ 2 := by ring
    _ <= (g * W_ops) ^ 2 := le_rfl

/-- (a) Generic step floor: from `r <= W_ops^2`, the total arithmetic
work satisfies `g^2 * r <= W_arith^2`. -/
theorem H3_step_floor (W_ops W_arith C_g g r : Nat)
    (h_cg : g <= C_g) (h_wa : C_g * W_ops <= W_arith)
    (h_wops : r <= W_ops ^ 2) : g ^ 2 * r <= W_arith ^ 2 := by
  have hcost : g * W_ops <= W_arith := step_cost g C_g W_ops W_arith h_cg h_wa
  have hsq : (g * W_ops) ^ 2 <= W_arith ^ 2 := Nat.pow_le_pow_left hcost 2
  have hmul : g ^ 2 * r <= g ^ 2 * W_ops ^ 2 := Nat.mul_le_mul_left (g ^ 2) h_wops
  calc
    g ^ 2 * r <= g ^ 2 * W_ops ^ 2 := hmul
    _ <= (g * W_ops) ^ 2 := sq_ge_g2_wops2 g W_ops
    _ <= W_arith ^ 2 := hsq

/-- (b) Hypothetical genus-g step reduction: from
`r <= g * W_ops^2`, the total arithmetic work satisfies
`g * r <= W_arith^2`. -/
theorem H3_step_reduction (W_ops W_arith C_g g r : Nat)
    (h_cg : g <= C_g) (h_wa : C_g * W_ops <= W_arith)
    (h_red : r <= g * W_ops ^ 2) : g * r <= W_arith ^ 2 := by
  have hcost : g * W_ops <= W_arith := step_cost g C_g W_ops W_arith h_cg h_wa
  have hA : g * r <= g ^ 2 * W_ops ^ 2 := by
    calc
      g * r <= g * (g * W_ops ^ 2) := Nat.mul_le_mul_left g h_red
      _ = g ^ 2 * W_ops ^ 2 := by ring
  have hB : g ^ 2 * W_ops ^ 2 <= (g * W_ops) ^ 2 := sq_ge_g2_wops2 g W_ops
  have hC : (g * W_ops) ^ 2 <= W_arith ^ 2 := Nat.pow_le_pow_left hcost 2
  exact le_trans (le_trans hA hB) hC

/-- Target theorem `ECDLP.R1117.H3`: under the divisor-arithmetic cost
premises, (a) the generic step floor implies `W_arith^2 >= g^2 * r >= r`
and (b) the hypothetical genus-g step reduction cancels completely to
`W_arith^2 >= g * r >= r`. -/
theorem H3 (W_ops W_arith C_g g r : Nat)
    (h_g : 1 <= g) (h_cg : g <= C_g) (h_wa : C_g * W_ops <= W_arith)
    (h_wops : r <= W_ops ^ 2) :
    g ^ 2 * r <= W_arith ^ 2 ∧ g * r <= W_arith ^ 2 := by
  constructor
  · exact H3_step_floor W_ops W_arith C_g g r h_cg h_wa h_wops
  · have hred : r <= g * W_ops ^ 2 := by
      have hle : W_ops ^ 2 <= g * W_ops ^ 2 := by simpa using Nat.mul_le_mul_right (W_ops ^ 2) h_g
      exact le_trans h_wops hle
    exact H3_step_reduction W_ops W_arith C_g g r h_cg h_wa hred

/-- Main theorem `ECDLP.R1117.main`: the same cancellation premises
collapse both the generic step floor and the hypothetical genus-g step
reduction back to the prime-field `r` floors. -/
theorem main (W_ops W_arith C_g g r : Nat)
    (h_g : 1 <= g) (h_cg : g <= C_g) (h_wa : C_g * W_ops <= W_arith)
    (h_wops : r <= W_ops ^ 2) :
    r <= g ^ 2 * r ∧ g ^ 2 * r <= W_arith ^ 2 ∧ r <= g * r ∧ g * r <= W_arith ^ 2 := by
  obtain ⟨h1, h2⟩ := H3 W_ops W_arith C_g g r h_g h_cg h_wa h_wops
  have hg2ge1 : 1 <= g ^ 2 := Nat.pow_le_pow_left h_g 2
  have hr_ge_g2r : r <= g ^ 2 * r := by simpa using Nat.mul_le_mul_right r hg2ge1
  have hr_ge_gr : r <= g * r := by simpa using Nat.mul_le_mul_right r h_g
  exact ⟨hr_ge_g2r, h1, hr_ge_gr, h2⟩

end R1117
end ECDLP

/-- Root-level compatibility alias with the reduction-file naming convention. -/
theorem ECDLP_R1117_H3 (W_ops W_arith C_g g r : Nat)
    (h_g : 1 <= g) (h_cg : g <= C_g) (h_wa : C_g * W_ops <= W_arith)
    (h_wops : r <= W_ops ^ 2) :
    g ^ 2 * r <= W_arith ^ 2 ∧ g * r <= W_arith ^ 2 :=
  ECDLP.R1117.H3 W_ops W_arith C_g g r h_g h_cg h_wa h_wops

theorem ECDLP_R1117_main (W_ops W_arith C_g g r : Nat)
    (h_g : 1 <= g) (h_cg : g <= C_g) (h_wa : C_g * W_ops <= W_arith)
    (h_wops : r <= W_ops ^ 2) :
    r <= g ^ 2 * r ∧ g ^ 2 * r <= W_arith ^ 2 ∧ r <= g * r ∧ g * r <= W_arith ^ 2 :=
  ECDLP.R1117.main W_ops W_arith C_g g r h_g h_cg h_wa h_wops
