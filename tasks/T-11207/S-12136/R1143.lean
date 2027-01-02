import Mathlib.Tactic

/-!
# R1143 Step 1: Pollard kangaroo tame-wild trap-coverage and mean-step
conservation (`ECDLP.R1143.H1`)

## Setting

General prime-field elliptic curve
`E / F_p : y^2 = x^3 + a*x + b` (`p > 3`,
`4*a^3 + 27*b^2 != 0 (mod p)`) with prime-order subgroup `<P>` of order
`r`.

A tame kangaroo takes `T_tame` steps of mean jump size `m` with
`T_tame >= m`, covering a scalar interval of width `W` together with the
wild kangaroo: `W <= m * T_wild`.  Total group operations satisfy
`W_kang >= T_tame + T_wild`.

## Proved conservation

`H1` proves the trap-coverage product bound `W <= T_tame * T_wild` and the
AM-GM square-root work bound `4 * W <= W_kang^2`.  Hence
`W_kang >= 2 * sqrt(W)`; for short interval width `W` this gives
`Theta(sqrt(W))` work, and only at full range `W = r` does it become the
generic `Omega(sqrt(r))` kangaroo baseline.

Evidence label: **proved** algebraic implication (Lean 4, zero `sorry`,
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

/-- Exact natural-number AM-GM inequality `4*a*b <= (a+b)^2`. -/
lemma four_mul_mul_le_sq (a b : Nat) : 4 * a * b <= (a + b) ^ 2 := by
  nlinarith [Nat.zero_le a, Nat.zero_le b,
    sq_nonneg ((a : Int) - (b : Int))]

/-- `ECDLP.R1143.H1`: tame-wild trap-coverage and mean-step conservation. -/
theorem H1 (W m T_tame T_wild W_kang : Nat)
    (hTame : m <= T_tame)
    (hWild : W <= m * T_wild)
    (hTot : T_tame + T_wild <= W_kang) :
    W <= T_tame * T_wild ∧ 4 * W <= W_kang ^ 2 := by
  have hProd : W <= T_tame * T_wild :=
    le_trans hWild (Nat.mul_le_mul_right T_wild hTame)
  have hFourProd : 4 * W <= 4 * (T_tame * T_wild) :=
    Nat.mul_le_mul_left 4 hProd
  have hAM : 4 * T_tame * T_wild <= (T_tame + T_wild) ^ 2 :=
    four_mul_mul_le_sq T_tame T_wild
  have hAM' : 4 * (T_tame * T_wild) <= (T_tame + T_wild) ^ 2 := by
    have heq : 4 * T_tame * T_wild = 4 * (T_tame * T_wild) := by ring
    rwa [heq] at hAM
  have hSq : (T_tame + T_wild) ^ 2 <= W_kang ^ 2 :=
    Nat.pow_le_pow_left hTot 2
  have hBound : 4 * W <= W_kang ^ 2 :=
    le_trans hFourProd (le_trans hAM' hSq)
  exact ⟨hProd, hBound⟩

/-- Alias `main` for `ECDLP.R1143.H1`. -/
theorem main (W m T_tame T_wild W_kang : Nat)
    (hTame : m <= T_tame)
    (hWild : W <= m * T_wild)
    (hTot : T_tame + T_wild <= W_kang) :
    W <= T_tame * T_wild ∧ 4 * W <= W_kang ^ 2 :=
  H1 W m T_tame T_wild W_kang hTame hWild hTot

end R1143
end ECDLP
