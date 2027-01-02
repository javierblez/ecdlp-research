import Mathlib.Tactic

/-!
# R1140 Step 1: Non-uniform advice and chain-coverage conservation
(`ECDLP.R1140.H1`)

## Setting

General prime-field elliptic curve
`E / F_p : y^2 = x^3 + a*x + b` with `p > 3`,
`4*a^3 + 27*b^2 != 0 (mod p)`, and prime-order subgroup `<P>` of order `r`.

## Non-uniform Generic Group Model hypotheses

The Corrigan-Gibbs--Kogan non-uniform GGM tradeoff is

  `c * S * T^2 >= r`

with success-inverse constant `c >= 1`, stored advice size `S >= 1`, and
online query budget `T >= 1`.  Offline chain-generation preprocessing work
satisfies `W_pre >= S * T`, and online work satisfies `W_on >= T`.

## Proved barrier/reduction component

`H1` proves the preprocessing/online product barrier
`c * W_pre * W_on >= r` and the sum-of-work barrier
`c * (W_pre + W_on)^2 >= 4 * r`, using exact natural-number arithmetic.
These are proved non-uniform GGM accounting inequalities conditional on
the stated Corrigan-Gibbs--Kogan tradeoff; they are not an unconditional
lower bound for concrete ECDLP algorithms.

Evidence label: **proved** barrier/reduction component (Lean 4, zero
`sorry`, standard axioms only).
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

/-- Corrigan-Gibbs--Kogan non-uniform GGM tradeoff `c * S * T^2 >= r`. -/
def NonUniformTradeoff (c S T r : Nat) : Prop :=
  c * S * T ^ 2 >= r

/-- Offline chain-generation work hypothesis `W_pre >= S * T`. -/
def OfflineChainWork (S T W_pre : Nat) : Prop :=
  W_pre >= S * T

/-- Online work hypothesis `W_on >= T`. -/
def OnlineWork (T W_on : Nat) : Prop :=
  W_on >= T

/-- `ECDLP.R1140.H1`: non-uniform advice and chain-coverage conservation. -/
theorem H1 (r c S T W_pre W_on : Nat)
    (hc : 1 <= c)
    (hS : 1 <= S)
    (hT : 1 <= T)
    (hTrade : c * S * T ^ 2 >= r)
    (hPre : W_pre >= S * T)
    (hOn : W_on >= T) :
    c * W_pre * W_on >= r ∧
      c * (W_pre + W_on) ^ 2 >= 4 * r := by
  have _ := hc
  have _ := hS
  have _ := hT
  have hProd : S * T * T <= W_pre * W_on :=
    Nat.mul_le_mul hPre hOn
  have hProd' : S * T ^ 2 <= W_pre * W_on := by
    have heq : S * T * T = S * T ^ 2 := by ring
    rwa [heq] at hProd
  have hFirst : c * W_pre * W_on >= r := by
    have hcMul : c * (S * T ^ 2) <= c * (W_pre * W_on) :=
      Nat.mul_le_mul_left c hProd'
    have hTrade' : r <= c * (S * T ^ 2) := by
      have heq : c * S * T ^ 2 = c * (S * T ^ 2) := by ring
      rwa [heq] at hTrade
    have hcMul' : c * (W_pre * W_on) = c * W_pre * W_on := by ring
    rw [hcMul'] at hcMul
    exact le_trans hTrade' hcMul
  have hSquare : 4 * (W_pre * W_on) <= (W_pre + W_on) ^ 2 := by
    nlinarith [sq_nonneg ((W_pre : Int) - (W_on : Int))]
  have hSecond : c * (W_pre + W_on) ^ 2 >= 4 * r := by
    have hFirstTimes4 : 4 * r <= 4 * (c * W_pre * W_on) :=
      Nat.mul_le_mul_left 4 hFirst
    have hMulSq : 4 * (c * W_pre * W_on) <=
        c * (W_pre + W_on) ^ 2 := by
      have h := Nat.mul_le_mul_left c hSquare
      have heq : c * (4 * (W_pre * W_on)) =
          4 * (c * W_pre * W_on) := by ring
      have heq2 : c * (W_pre + W_on) ^ 2 =
          c * (W_pre + W_on) ^ 2 := rfl
      rwa [heq] at h
    exact le_trans hFirstTimes4 hMulSq
  exact ⟨hFirst, hSecond⟩

/-- Alias `main` for `ECDLP.R1140.H1`. -/
theorem main (r c S T W_pre W_on : Nat)
    (hc : 1 <= c)
    (hS : 1 <= S)
    (hT : 1 <= T)
    (hTrade : c * S * T ^ 2 >= r)
    (hPre : W_pre >= S * T)
    (hOn : W_on >= T) :
    c * W_pre * W_on >= r ∧
      c * (W_pre + W_on) ^ 2 >= 4 * r :=
  H1 r c S T W_pre W_on hc hS hT hTrade hPre hOn

end R1140
end ECDLP
