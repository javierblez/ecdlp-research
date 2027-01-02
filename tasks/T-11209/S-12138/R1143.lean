import Mathlib.Tactic

/-!
# R1143 Step 3: Full-range collapse (`ECDLP.R1143.H3`)

## Setting

General prime-field elliptic curve
`E / F_p : y^2 = x^3 + a*x + b` (`p > 3`,
`4*a^3 + 27*b^2 != 0 (mod p)`) with prime-order subgroup `<P>` of order
`r`.

A tame/wild kangaroo search covers a `1 / c_int` fraction of `<P>` with
`r <= c_int * W` (`c_int >= 1`) and Gaudry-Schost symmetry factor
`c_gs <= 2`, while distinguished-point work satisfies the Step-2 floor
`4 W <= c_gs * W_dp^2`.

## Proved collapse

`H3` proves `4 r <= c_int * c_gs * W_dp^2`, and when the target interval
covers the full scalar range (`r <= W`) collapses to `2 r <= W_dp^2` and
`r <= W_dp^2`.

Evidence label: **proved** algebraic collapse (Lean 4, zero `sorry`,
standard axioms only).
-/

namespace ECDLP
namespace R1143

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

/-- `ECDLP.R1143.H3`: constant-fraction and full-range `Omega(sqrt(r))`
collapse. -/
theorem H3 (r c_int c_gs W W_dp : Nat)
    (hcint : 1 <= c_int)
    (hcgs : c_gs <= 2)
    (hr : r <= c_int * W)
    (hFloor : 4 * W <= c_gs * W_dp ^ 2) :
    4 * r <= c_int * c_gs * W_dp ^ 2 ∧
      (r <= W → 2 * r <= W_dp ^ 2 ∧ r <= W_dp ^ 2) := by
  have _ := hcint
  -- Constant-fraction bound: multiply 4W <= c_gs W_dp^2 by c_int.
  have hScaled : c_int * (4 * W) <= c_int * (c_gs * W_dp ^ 2) :=
    Nat.mul_le_mul_left c_int hFloor
  have hFourR : 4 * r <= 4 * (c_int * W) :=
    Nat.mul_le_mul_left 4 hr
  have hL : c_int * (4 * W) = 4 * (c_int * W) := by ring
  have hR : c_int * (c_gs * W_dp ^ 2) = c_int * c_gs * W_dp ^ 2 := by ring
  rw [hR] at hScaled
  rw [hL] at hScaled
  have hFrac : 4 * r <= c_int * c_gs * W_dp ^ 2 :=
    le_trans hFourR hScaled
  -- Full-range collapse r <= W.
  have hFull : r <= W → 2 * r <= W_dp ^ 2 ∧ r <= W_dp ^ 2 := by
    intro hW
    have hFourW : 4 * r <= 4 * W := Nat.mul_le_mul_left 4 hW
    have hChain : 4 * r <= c_gs * W_dp ^ 2 := le_trans hFourW hFloor
    have hGsLe : c_gs * W_dp ^ 2 <= 2 * W_dp ^ 2 :=
      Nat.mul_le_mul_right (W_dp ^ 2) hcgs
    have hBound : 4 * r <= 2 * W_dp ^ 2 := le_trans hChain hGsLe
    have hRewrite : 4 * r = 2 * (2 * r) := by ring
    have hBound' : 2 * (2 * r) <= 2 * W_dp ^ 2 := by
      rwa [hRewrite] at hBound
    have hTwoR : 2 * r <= W_dp ^ 2 :=
      Nat.le_of_mul_le_mul_left hBound' (by norm_num)
    have hRLe : r <= W_dp ^ 2 :=
      le_trans (by omega : r <= 2 * r) hTwoR
    exact ⟨hTwoR, hRLe⟩
  exact ⟨hFrac, hFull⟩

/-- Alias `main` for `ECDLP.R1143.H3` (completing the R1143 chain). -/
theorem main (r c_int c_gs W W_dp : Nat)
    (hcint : 1 <= c_int)
    (hcgs : c_gs <= 2)
    (hr : r <= c_int * W)
    (hFloor : 4 * W <= c_gs * W_dp ^ 2) :
    4 * r <= c_int * c_gs * W_dp ^ 2 ∧
      (r <= W → 2 * r <= W_dp ^ 2 ∧ r <= W_dp ^ 2) :=
  H3 r c_int c_gs W W_dp hcint hcgs hr hFloor

end R1143
end ECDLP
