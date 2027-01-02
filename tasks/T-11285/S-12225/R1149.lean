import Mathlib.Tactic

/-!
# R1149 Step 3: Prime-Order Collapse (`ECDLP.R1149.H3`)

For general prime-field elliptic curves
`E/F_p : y^2 = x^3 + a x + b` (`p > 3`, `4a^3 + 27b^2 ≠ 0 mod p`) of full
order `N = h * r` with prime subgroup order `r`, `H3` records the
constant-success-factor collapse of the Pohlig-Hellman work bounds:
if `c ≤ 2`, `h ≤ h0`, `r ≤ c * W_ph^2`, and `N ≤ c * h * W_ph^2`, then

* `r ≤ 2 * W_ph^2`;
* `N ≤ 2 * h0 * W_ph^2`;
* and when `c = 1`, `r ≤ W_ph^2`.

This is a pure algebraic/monotone consequence of the supplied bounds; no
unconditional ECDLP lower bound or security claim is made.

Evidence status: **proved** algebraic collapse (Lean 4, zero `sorry`,
standard axioms only).
-/

namespace ECDLP
namespace R1149

/-- `ECDLP.R1149.H3`: prime-order collapse for `c ≤ 2` and bounded cofactor
`h ≤ h0`. -/
theorem H3 (N r h h0 c W_ph : Nat)
    (hc : c ≤ 2)
    (hh : h ≤ h0)
    (hr : r ≤ c * W_ph ^ 2)
    (hN : N ≤ c * h * W_ph ^ 2) :
    r ≤ 2 * W_ph ^ 2 ∧
      N ≤ 2 * h0 * W_ph ^ 2 ∧
      (c = 1 → r ≤ W_ph ^ 2) := by
  have hcW : c * W_ph ^ 2 ≤ 2 * W_ph ^ 2 :=
    Nat.mul_le_mul_right (W_ph ^ 2) hc
  have hFirst : r ≤ 2 * W_ph ^ 2 := le_trans hr hcW
  have hch : c * h ≤ 2 * h0 := by
    calc
      c * h ≤ 2 * h := Nat.mul_le_mul_right h hc
      _ = h * 2 := by ring
      _ ≤ h0 * 2 := Nat.mul_le_mul_right 2 hh
      _ = 2 * h0 := by ring
  have hchW : c * h * W_ph ^ 2 ≤ 2 * h0 * W_ph ^ 2 := by
    calc
      c * h * W_ph ^ 2 = (c * h) * W_ph ^ 2 := by ring
      _ ≤ (2 * h0) * W_ph ^ 2 :=
        Nat.mul_le_mul_right (W_ph ^ 2) hch
      _ = 2 * h0 * W_ph ^ 2 := by ring
  have hSecond : N ≤ 2 * h0 * W_ph ^ 2 := le_trans hN hchW
  have hCollapse : c = 1 → r ≤ W_ph ^ 2 := by
    intro hc1
    rw [hc1] at hr
    simpa using hr
  exact ⟨hFirst, hSecond, hCollapse⟩

/-- Alias `main` for `ECDLP.R1149.H3`. -/
theorem main (N r h h0 c W_ph : Nat)
    (hc : c ≤ 2)
    (hh : h ≤ h0)
    (hr : r ≤ c * W_ph ^ 2)
    (hN : N ≤ c * h * W_ph ^ 2) :
    r ≤ 2 * W_ph ^ 2 ∧
      N ≤ 2 * h0 * W_ph ^ 2 ∧
      (c = 1 → r ≤ W_ph ^ 2) :=
  H3 N r h h0 c W_ph hc hh hr hN

end R1149
end ECDLP
