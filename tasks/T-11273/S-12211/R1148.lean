import Mathlib.Tactic

/-!
# R1148 Step 3: Constant-Success Collapse (`ECDLP.R1148.H3`)

For natural numbers `r, c, W_tot` with constant success/cost factor `c ≤ 2`
and generic work bound `r ≤ c * W_tot^2`, `H3` proves the constant-factor
collapse

* `r ≤ 2 * W_tot^2`, and
* if `c = 1`, then `r ≤ W_tot^2`.

This packages the `ECDLP.R1148` `k`-tree / generic-collision work model at a
fixed constant success factor (`c ≤ 2`), separating the proved monotone
algebra from heuristic measurements.  No unconditional sub-square-root or
ECDLP security claim beyond this arithmetic implication is made.

Evidence label: **proved** algebraic collapse (Lean 4, zero `sorry`, standard
axioms only).
-/

namespace ECDLP
namespace R1148

/-- `ECDLP.R1148.H3`: constant-success `c ≤ 2` collapse for the generic
work floor `r ≤ c W_tot^2`. -/
theorem H3 (r c W_tot : Nat)
    (hc : c ≤ 2)
    (hFloor : r ≤ c * W_tot ^ 2) :
    r ≤ 2 * W_tot ^ 2 ∧ (c = 1 → r ≤ W_tot ^ 2) := by
  have hMul : c * W_tot ^ 2 ≤ 2 * W_tot ^ 2 :=
    Nat.mul_le_mul_right (W_tot ^ 2) hc
  have hTwo : r ≤ 2 * W_tot ^ 2 := le_trans hFloor hMul
  have hOne : c = 1 → r ≤ W_tot ^ 2 := by
    intro hc1
    subst hc1
    simpa using hFloor
  exact ⟨hTwo, hOne⟩

/-- Alias `main` for `ECDLP.R1148.H3`. -/
theorem main (r c W_tot : Nat)
    (hc : c ≤ 2)
    (hFloor : r ≤ c * W_tot ^ 2) :
    r ≤ 2 * W_tot ^ 2 ∧ (c = 1 → r ≤ W_tot ^ 2) :=
  H3 r c W_tot hc hFloor

end R1148
end ECDLP
