import Mathlib.Tactic

/-!
# R1150 Step 3: Constant-Success Collapse (`ECDLP.R1150.H3`)

For general prime-field elliptic curves
`E/F_p : y^2 = x^3 + a x + b` (`p > 3`, `4a^3 + 27b^2 ≠ 0 mod p`) with
prime-order subgroup `<P>` of order `r`, `H3` collapses the `q`-OMDL
overhead-absorbed bound at constant success factor `c ≤ c0`:

if `c ≤ c0` and `r + c (q C_q)^2 ≤ c W_tot^2`, then

* `r ≤ c0 W_tot^2`;
* `c0 = 2 → r ≤ 2 W_tot^2`;
* `c = 1 → r ≤ W_tot^2`.

This is a pure algebraic/monotone consequence of the supplied
oracle-overhead work bound; no unconditional ECDLP lower-bound or security
claim is made.

Evidence status: **proved** algebraic collapse (Lean 4, zero `sorry`,
standard axioms only).
-/

namespace ECDLP
namespace R1150

/-- `ECDLP.R1150.H3`: constant-success `c ≤ c0` and `c0 = 2` / `c = 1`
collapse for `q`-OMDL work conservation. -/
theorem H3 (r c c0 q C_q W_tot : Nat)
    (hc : c ≤ c0)
    (hFloor : r + c * (q * C_q) ^ 2 ≤ c * W_tot ^ 2) :
    r ≤ c0 * W_tot ^ 2 ∧
      (c0 = 2 → r ≤ 2 * W_tot ^ 2) ∧
      (c = 1 → r ≤ W_tot ^ 2) := by
  have hBase : r ≤ c * W_tot ^ 2 :=
    le_trans (Nat.le_add_right r (c * (q * C_q) ^ 2)) hFloor
  have hC0 : r ≤ c0 * W_tot ^ 2 :=
    le_trans hBase (Nat.mul_le_mul_right (W_tot ^ 2) hc)
  have hTwo : c0 = 2 → r ≤ 2 * W_tot ^ 2 := by
    intro hc0
    rw [hc0] at hC0
    simpa using hC0
  have hOne : c = 1 → r ≤ W_tot ^ 2 := by
    intro hc1
    rw [hc1] at hBase
    simpa using hBase
  exact ⟨hC0, hTwo, hOne⟩

/-- Alias `main` for `ECDLP.R1150.H3`. -/
theorem main (r c c0 q C_q W_tot : Nat)
    (hc : c ≤ c0)
    (hFloor : r + c * (q * C_q) ^ 2 ≤ c * W_tot ^ 2) :
    r ≤ c0 * W_tot ^ 2 ∧
      (c0 = 2 → r ≤ 2 * W_tot ^ 2) ∧
      (c = 1 → r ≤ W_tot ^ 2) :=
  H3 r c c0 q C_q W_tot hc hFloor

end R1150
end ECDLP
