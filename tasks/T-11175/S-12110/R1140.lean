import Mathlib.Tactic

/-!
# R1140 Step 3: Single-instance collapse (`ECDLP.R1140.H3`)

## Setting

General prime-field elliptic curves
`E / F_p : y^2 = x^3 + a*x + b` with `p > 3`,
`4*a^3 + 27*b^2 != 0 (mod p)`, and prime-order subgroup `<P>` of order `r`.
Here `c` is the success-inverse constant, with constant success probability
`1 <= c <= 2`, and `N = 1` is the single-instance ECDLP case.

## Collapse

The Step-2 multi-target and single-instance barriers at `N = 1` are

  `c * W_batch^2 >= 4 * 1 * r = 4 * r`,
  `c * W_tot^2 >= 4 * r`.

Because `c <= 2`, we have `c * W^2 <= 2 * W^2`, so both inequalities
collapse to `W^2 >= 2*r`, and hence also `W^2 >= r`.  Consequently, even
with preprocessing, single-instance total work cannot beat
`Omega(sqrt(r))` on general prime-field curves; multi-target amortization
does not give a single-instance `o(sqrt(r))` ECDLP algorithm.

Evidence label: **proved** collapse/barrier component conditional on the
Step-2 inequalities (Lean 4, zero `sorry`, standard axioms only).
-/

namespace ECDLP
namespace R1140

/-- Prime-field elliptic-curve parameters
`E / F_p : y^2 = x^3 + a*x + b` with `p > 3`, nonsingular discriminant,
and prime subgroup order `r`. -/
structure CurveParams where
  p : Nat
  a : Nat
  b : Nat
  r : Nat
  p_prime : Nat.Prime p
  p_gt_three : 3 < p
  disc_nonzero : (4 * a ^ 3 + 27 * b ^ 2) % p ≠ 0
  r_prime : Nat.Prime r

/-- `ECDLP.R1140.H3`: single-instance collapse at `N = 1`, `1 <= c <= 2`. -/
theorem H3 (r c W_tot W_batch : Nat)
    (hc1 : 1 <= c)
    (hc2 : c <= 2)
    (hTot : c * W_tot ^ 2 >= 4 * r)
    (hBatch : c * W_batch ^ 2 >= 4 * r) :
    W_tot ^ 2 >= 2 * r ∧ W_tot ^ 2 >= r ∧
      W_batch ^ 2 >= 2 * r ∧ W_batch ^ 2 >= r := by
  have _ := hc1
  have hTotLe : c * W_tot ^ 2 <= 2 * W_tot ^ 2 :=
    Nat.mul_le_mul_right (W_tot ^ 2) hc2
  have hTot2 : 2 * W_tot ^ 2 >= 4 * r := le_trans hTot hTotLe
  have hTotGe2 : W_tot ^ 2 >= 2 * r := by omega
  have hTotGe1 : W_tot ^ 2 >= r := by omega
  have hBatchLe : c * W_batch ^ 2 <= 2 * W_batch ^ 2 :=
    Nat.mul_le_mul_right (W_batch ^ 2) hc2
  have hBatch2 : 2 * W_batch ^ 2 >= 4 * r := le_trans hBatch hBatchLe
  have hBatchGe2 : W_batch ^ 2 >= 2 * r := by omega
  have hBatchGe1 : W_batch ^ 2 >= r := by omega
  exact ⟨hTotGe2, hTotGe1, hBatchGe2, hBatchGe1⟩

/-- Alias `main` for `ECDLP.R1140.H3`. -/
theorem main (r c W_tot W_batch : Nat)
    (hc1 : 1 <= c)
    (hc2 : c <= 2)
    (hTot : c * W_tot ^ 2 >= 4 * r)
    (hBatch : c * W_batch ^ 2 >= 4 * r) :
    W_tot ^ 2 >= 2 * r ∧ W_tot ^ 2 >= r ∧
      W_batch ^ 2 >= 2 * r ∧ W_batch ^ 2 >= r :=
  H3 r c W_tot W_batch hc1 hc2 hTot hBatch

end R1140
end ECDLP
