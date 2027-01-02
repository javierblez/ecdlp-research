import Mathlib.Tactic

namespace ECDLP
namespace R1132

/-! # R1132 Step 3: On-curve point-validation collapse (`ECDLP.R1132.H3`)

General prime-field setting (exact scope, evidence status: proved algebraic
collapse under the model hypotheses):
* $E/\mathbb{F}_p : y^2=x^3+ax+b$ ($p>3$, $4a^3+27b^2\not\equiv0\pmod p$)
  with prime-order subgroup $\langle P\rangle$ of order $r$.
* On-curve point validation checks both $y^2\equiv x^3+ax+b\pmod p$ and
  $[r]Q=\mathcal{O}$ on every received point, eliminating invalid-curve and
  unforeseen-subgroup leakage: the oracle leakage modulus collapses to
  `M_crt = 1`.
* Residual and total work satisfy `M_crt * W_rem^2 >= r` and
  `W_tot >= W_rem`.

`H3` proves that `M_crt = 1` collapses these directly to
`W_rem^2 >= r` and `W_tot^2 >= r`.
-/

/-- `ECDLP.R1132.H3`: point-validation collapse (`M_crt = 1`). -/
theorem H3 (r M_crt W_rem W_tot : Nat)
    (_hM1 : M_crt = 1)
    (h_rem : M_crt * W_rem ^ 2 >= r)
    (h_tot : W_tot >= W_rem) :
    W_rem ^ 2 >= r ∧ W_tot ^ 2 >= r := by
  subst M_crt
  have hrem : W_rem ^ 2 >= r := by simpa using h_rem
  have hsq : W_rem ^ 2 <= W_tot ^ 2 :=
    Nat.pow_le_pow_left h_tot 2
  exact ⟨hrem, le_trans hrem hsq⟩

/-- `main` alias for `H3`. -/
theorem main (r M_crt W_rem W_tot : Nat)
    (hM1 : M_crt = 1)
    (h_rem : M_crt * W_rem ^ 2 >= r)
    (h_tot : W_tot >= W_rem) :
    W_rem ^ 2 >= r ∧ W_tot ^ 2 >= r :=
  H3 r M_crt W_rem W_tot hM1 h_rem h_tot

end R1132
end ECDLP
