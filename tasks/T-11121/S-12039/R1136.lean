import Mathlib.Tactic

namespace ECDLP
namespace R1136

/-!
# R1136 Step 3: Constant-factor collapse (`ECDLP.R1136.H3`)

Context/input class: general prime-field elliptic curve
`E / F_p : y^2 = x^3 + a*x + b` with `p > 3`,
`4*a^3 + 27*b^2 != 0 (mod p)`, and prime-order subgroup `<P>` of order `r`.

Under the Lange-Winterhof degree constant `1 <= c_deg <= 2` and the Step-2
hybrid conservation bound `c_deg * W_tot^2 >= 4 * r`, total hybrid
polynomial-interpolation work collapses to `W_tot^2 >= 2 * r` and hence
`W_tot^2 >= r`.  This is the constant-factor `Omega(sqrt(r))` collapse; no
`o(sqrt(r))` classical ECDLP improvement follows.

Evidence status: proved algebraic implication conditional on
`1 <= c_deg <= 2` and the Step-2 bound.
-/

/-- `ECDLP.R1136.H3`: constant-factor collapse under `1 <= c_deg <= 2`. -/
theorem H3 (r c_deg W_tot : Nat)
    (_h_cdeg_pos : 1 <= c_deg)
    (h_cdeg_le : c_deg <= 2)
    (hbase : c_deg * W_tot ^ 2 >= 4 * r) :
    W_tot ^ 2 >= 2 * r ∧ W_tot ^ 2 >= r := by
  have hle : c_deg * W_tot ^ 2 <= 2 * W_tot ^ 2 :=
    Nat.mul_le_mul_right (W_tot ^ 2) h_cdeg_le
  have h2 : 2 * W_tot ^ 2 >= 4 * r := le_trans hbase hle
  have hfirst : W_tot ^ 2 >= 2 * r := by omega
  have hsecond : W_tot ^ 2 >= r := by omega
  exact ⟨hfirst, hsecond⟩

/-- `main` alias for `ECDLP.R1136.H3`. -/
theorem main (r c_deg W_tot : Nat)
    (h_cdeg_pos : 1 <= c_deg)
    (h_cdeg_le : c_deg <= 2)
    (hbase : c_deg * W_tot ^ 2 >= 4 * r) :
    W_tot ^ 2 >= 2 * r ∧ W_tot ^ 2 >= r :=
  H3 r c_deg W_tot h_cdeg_pos h_cdeg_le hbase

end R1136
end ECDLP
