import Mathlib.Tactic

/-!
# R1143 Step 2: Multi-kangaroo / Gaudry-Schost distinguished-point
conservation (`ECDLP.R1143.H2`)

## Setting

General prime-field elliptic curve
`E / F_p : y^2 = x^3 + a*x + b` (`p > 3`,
`4*a^3 + 27*b^2 != 0 (mod p)`) with prime-order subgroup `<P>` of order
`r`.

Parallel Pollard kangaroo / Gaudry-Schost tame-wild collision search uses
`P_proc` parallel kangaroos and distinguished-point spacing `D`.  Given the
symmetry-adjusted interval work floor `4 W <= c_gs * W_tot^2` and
distinguished-point halting overhead `W_tot + P_proc * D <= W_dp`, total
work obeys both `4 W + c_gs * (P_proc * D)^2 <= c_gs * W_dp^2` and
`4 W <= c_gs * W_dp^2`.

Parallelism (`P_proc` processors) can reduce elapsed time, but the total
work conservation plus the `P_proc * D` distinguished-point halting
overhead cannot be hidden: the cross term and square overhead only tighten
the total-work floor.

Evidence label: **proved** algebraic cost conservation (Lean 4, zero
`sorry`, standard axioms only).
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

/-- Natural sum-of-squares bound `a^2 + b^2 <= (a + b)^2`. -/
lemma sq_add_sq_le_sq_add (a b : Nat) :
    a ^ 2 + b ^ 2 <= (a + b) ^ 2 := by
  nlinarith [Nat.zero_le a, Nat.zero_le b]

/-- `ECDLP.R1143.H2`: multi-kangaroo / Gaudry-Schost distinguished-point
conservation. -/
theorem H2 (W c_gs W_tot P_proc D W_dp : Nat)
    (hFloor : 4 * W <= c_gs * W_tot ^ 2)
    (hDp : W_tot + P_proc * D <= W_dp) :
    4 * W + c_gs * (P_proc * D) ^ 2 <= c_gs * W_dp ^ 2 ∧
      4 * W <= c_gs * W_dp ^ 2 := by
  have hDpSq : (W_tot + P_proc * D) ^ 2 <= W_dp ^ 2 :=
    Nat.pow_le_pow_left hDp 2
  have hSplit : W_tot ^ 2 + (P_proc * D) ^ 2 <=
      (W_tot + P_proc * D) ^ 2 :=
    sq_add_sq_le_sq_add W_tot (P_proc * D)
  have hSumSq : W_tot ^ 2 + (P_proc * D) ^ 2 <= W_dp ^ 2 :=
    le_trans hSplit hDpSq
  have hMul : c_gs * (W_tot ^ 2 + (P_proc * D) ^ 2) <=
      c_gs * W_dp ^ 2 :=
    Nat.mul_le_mul_left c_gs hSumSq
  have hExpand : c_gs * (W_tot ^ 2 + (P_proc * D) ^ 2) =
      c_gs * W_tot ^ 2 + c_gs * (P_proc * D) ^ 2 := by ring
  rw [hExpand] at hMul
  have hAdd : 4 * W + c_gs * (P_proc * D) ^ 2 <=
      c_gs * W_tot ^ 2 + c_gs * (P_proc * D) ^ 2 :=
    Nat.add_le_add_right hFloor _
  have hFirst : 4 * W + c_gs * (P_proc * D) ^ 2 <=
      c_gs * W_dp ^ 2 :=
    le_trans hAdd hMul
  have hSecond : 4 * W <= c_gs * W_dp ^ 2 :=
    le_trans (Nat.le_add_right (4 * W) _) hFirst
  exact ⟨hFirst, hSecond⟩

/-- Alias `main` for `ECDLP.R1143.H2`. -/
theorem main (W c_gs W_tot P_proc D W_dp : Nat)
    (hFloor : 4 * W <= c_gs * W_tot ^ 2)
    (hDp : W_tot + P_proc * D <= W_dp) :
    4 * W + c_gs * (P_proc * D) ^ 2 <= c_gs * W_dp ^ 2 ∧
      4 * W <= c_gs * W_dp ^ 2 :=
  H2 W c_gs W_tot P_proc D W_dp hFloor hDp

end R1143
end ECDLP
