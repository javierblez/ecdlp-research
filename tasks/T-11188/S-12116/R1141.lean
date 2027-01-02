import Mathlib.Tactic

/-!
# R1141 Step 1: Multi-target batch ECDLP work conservation
(`ECDLP.R1141.H1`)

## Setting

General prime-field elliptic curve
`E / F_p : y^2 = x^3 + a*x + b` (`p > 3`,
`4*a^3 + 27*b^2 != 0 (mod p)`) with prime-order subgroup `<P>` of order
`r`, and `N >= 1` independent targets `Q_1,...,Q_N in <P>`.

## Work model

With constant success factor `c >= 1` and per-target verification cost
`C_ver >= 1`:

* first-target collision floor `c * N * W_first^2 >= r`;
* all-target Kuhn-Struik batch collision floor `c * W_all^2 >= N * r`;
* total work `W_tot >= W_all + N * C_ver`.

## Proved conservation

`H1` establishes `c * N * W_first^2 >= r`, `c * W_tot^2 >= N * r`, and
`c * W_tot^2 >= N * r + c * (N * C_ver)^2`.

The first-target floor scales as `W_first = Omega(sqrt(r/N))` (a
multi-target per-first-hit speedup), while total work over all `N` targets
scales as `W_tot = Omega(sqrt(N r))` (Kuhn-Struik batch scaling); in
particular setting `N = 1` recovers `W_tot = Omega(sqrt(r))`.

Evidence label: **proved** barrier/reduction component (Lean 4, zero
`sorry`, standard axioms only).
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

/-- `ECDLP.R1141.H1`: multi-target batch ECDLP work conservation. -/
theorem H1 (r N c C_ver W_first W_all W_tot : Nat)
    (hN : 1 <= N)
    (hc : 1 <= c)
    (hC : 1 <= C_ver)
    (hFirst : c * N * W_first ^ 2 >= r)
    (hAll : c * W_all ^ 2 >= N * r)
    (hTot : W_tot >= W_all + N * C_ver) :
    c * N * W_first ^ 2 >= r ∧
      c * W_tot ^ 2 >= N * r ∧
      c * W_tot ^ 2 >= N * r + c * (N * C_ver) ^ 2 := by
  have _ := hN
  have _ := hc
  have _ := hC
  -- W_tot >= W_all gives the second bound.
  have hWallLe : W_all <= W_tot := by
    have h1 : W_all <= W_all + N * C_ver :=
      Nat.le_add_right W_all (N * C_ver)
    exact le_trans h1 hTot
  have hWallSq : W_all ^ 2 <= W_tot ^ 2 := Nat.pow_le_pow_left hWallLe 2
  have hAllMul : c * W_all ^ 2 <= c * W_tot ^ 2 :=
    Nat.mul_le_mul_left c hWallSq
  have hSecond : c * W_tot ^ 2 >= N * r := le_trans hAll hAllMul
  -- (W_all + N C_ver)^2 <= W_tot^2 and sum-of-squares lower bound.
  have hTotSq : (W_all + N * C_ver) ^ 2 <= W_tot ^ 2 :=
    Nat.pow_le_pow_left hTot 2
  have hSqSplit : W_all ^ 2 + (N * C_ver) ^ 2 <=
      (W_all + N * C_ver) ^ 2 := by
    nlinarith [Nat.zero_le (2 * W_all * (N * C_ver))]
  have hSumSq : W_all ^ 2 + (N * C_ver) ^ 2 <= W_tot ^ 2 :=
    le_trans hSqSplit hTotSq
  have hMulSum : c * (W_all ^ 2 + (N * C_ver) ^ 2) <= c * W_tot ^ 2 :=
    Nat.mul_le_mul_left c hSumSq
  have hExpand : c * (W_all ^ 2 + (N * C_ver) ^ 2) =
      c * W_all ^ 2 + c * (N * C_ver) ^ 2 := by ring
  rw [hExpand] at hMulSum
  have hAdd : N * r + c * (N * C_ver) ^ 2 <=
      c * W_all ^ 2 + c * (N * C_ver) ^ 2 :=
    Nat.add_le_add_right hAll _
  have hThird : c * W_tot ^ 2 >= N * r + c * (N * C_ver) ^ 2 :=
    le_trans hAdd hMulSum
  exact ⟨hFirst, hSecond, hThird⟩

/-- Alias `main` for `ECDLP.R1141.H1`. -/
theorem main (r N c C_ver W_first W_all W_tot : Nat)
    (hN : 1 <= N)
    (hc : 1 <= c)
    (hC : 1 <= C_ver)
    (hFirst : c * N * W_first ^ 2 >= r)
    (hAll : c * W_all ^ 2 >= N * r)
    (hTot : W_tot >= W_all + N * C_ver) :
    c * N * W_first ^ 2 >= r ∧
      c * W_tot ^ 2 >= N * r ∧
      c * W_tot ^ 2 >= N * r + c * (N * C_ver) ^ 2 :=
  H1 r N c C_ver W_first W_all W_tot hN hc hC hFirst hAll hTot

end R1141
end ECDLP
