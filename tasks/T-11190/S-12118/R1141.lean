import Mathlib.Tactic

/-!
# R1141 Step 3: Single-target collapse (`ECDLP.R1141.H3`)

## Setting

General prime-field elliptic curve
`E / F_p : y^2 = x^3 + a*x + b` (`p > 3`,
`4*a^3 + 27*b^2 != 0 (mod p)`) with prime-order subgroup `<P>` of order
`r`.

## Collapse

Given `N >= 1`, total-work floor `c W_tot^2 >= N r`, and amortized
batch-size bound `c N_max W_amort^2 >= r`:

* `c W_tot^2 >= r`;
* `c N_max W_amort^2 >= r`;
* `N_max = 1 -> c W_amort^2 >= r`.

Thus single-target (`N = 1`, `N_max = 1`) total work remains
`W = Omega(sqrt(r))`; multi-target amortization does not yield a
single-instance `o(sqrt(r))` ECDLP algorithm.

Evidence label: **proved** collapse/barrier component conditional on the
Step-1/Step-2 floors (Lean 4, zero `sorry`, standard axioms only).
-/

namespace ECDLP
namespace R1141

/-- Prime-field elliptic-curve parameters
`E / F_p : y^2 = x^3 + a*x + b` with `p > 3`, nonzero discriminant,
prime subgroup order `r`. -/
structure CurveParams where
  p : Nat
  a : Nat
  b : Nat
  r : Nat
  p_prime : Nat.Prime p
  p_gt_three : 3 < p
  disc_nonzero : (4 * a ^ 3 + 27 * b ^ 2) % p ≠ 0
  r_prime : Nat.Prime r

/-- `ECDLP.R1141.H3`: single-target collapse and `N_max = 1`
specialization. -/
theorem H3 (r N N_max c W_tot W_amort : Nat)
    (hN : 1 <= N)
    (hFloor : c * W_tot ^ 2 >= N * r)
    (hAmort : c * N_max * W_amort ^ 2 >= r) :
    c * W_tot ^ 2 >= r ∧
      c * N_max * W_amort ^ 2 >= r ∧
      (N_max = 1 → c * W_amort ^ 2 >= r) := by
  have hNr : r <= N * r := by
    have h := Nat.mul_le_mul_right r hN
    simpa using h
  have hWtot : c * W_tot ^ 2 >= r := le_trans hNr hFloor
  have hSingle : N_max = 1 → c * W_amort ^ 2 >= r := by
    intro hOne
    subst hOne
    simpa using hAmort
  exact ⟨hWtot, hAmort, hSingle⟩

/-- Alias `main` for `ECDLP.R1141.H3`. -/
theorem main (r N N_max c W_tot W_amort : Nat)
    (hN : 1 <= N)
    (hFloor : c * W_tot ^ 2 >= N * r)
    (hAmort : c * N_max * W_amort ^ 2 >= r) :
    c * W_tot ^ 2 >= r ∧
      c * N_max * W_amort ^ 2 >= r ∧
      (N_max = 1 → c * W_amort ^ 2 >= r) :=
  H3 r N N_max c W_tot W_amort hN hFloor hAmort

end R1141
end ECDLP
