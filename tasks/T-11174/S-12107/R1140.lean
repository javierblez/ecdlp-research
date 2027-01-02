import Mathlib.Tactic

/-!
# R1140 Step 2: Multi-target batch amortization conservation
(`ECDLP.R1140.H2`)

## Setting

General prime-field elliptic curve
`E / F_p : y^2 = x^3 + a*x + b` (`p > 3`,
`4*a^3 + 27*b^2 != 0 (mod p)`) with prime-order subgroup `<P>` of order
`r`.

For `N >= 1` independent ECDLP targets sharing an offline preprocessing
table of cost `W_pre`:

- single-instance work satisfies `W_tot >= W_pre + W_on`;
- total batch work satisfies `W_batch >= W_pre + N * W_on`;
- the non-uniform preprocessing barrier is `c * W_pre * W_on >= r`.

## Proved conservation

`H2` proves `c * W_batch^2 >= 4 * N * r` (recovering the
Kuhn-Struik / Bernstein-Lange `Omega(sqrt(N r))` multi-target work floor)
and `c * W_tot^2 >= 4 * r`.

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

/-- AM-GM square bound `4*a*b <= (a+b)^2` for naturals. -/
lemma four_mul_mul_le_sq (a b : Nat) : 4 * a * b <= (a + b) ^ 2 := by
  nlinarith [sq_nonneg ((a : Int) - (b : Int))]

/-- Amortized `N`-target batch work model. -/
def BatchWork (N W_pre W_on W_batch : Nat) : Prop :=
  W_batch >= W_pre + N * W_on

/-- Single-target total work model. -/
def SingleTotalWork (W_pre W_on W_tot : Nat) : Prop :=
  W_tot >= W_pre + W_on

/-- `ECDLP.R1140.H2`: multi-target batch amortization conservation. -/
theorem H2 (r c N W_pre W_on W_batch W_tot : Nat)
    (hN : 1 <= N)
    (hc : 1 <= c)
    (hPreOn : c * W_pre * W_on >= r)
    (hBatch : W_batch >= W_pre + N * W_on)
    (hTot : W_tot >= W_pre + W_on) :
    c * W_batch ^ 2 >= 4 * N * r ∧
      c * W_tot ^ 2 >= 4 * r := by
  have _ := hN
  have _ := hc
  have hBatchCore : 4 * N * (W_pre * W_on) <= W_batch ^ 2 := by
    have hAM := four_mul_mul_le_sq W_pre (N * W_on)
    have hAM' : 4 * W_pre * (N * W_on) <=
        (W_pre + N * W_on) ^ 2 := hAM
    have hAssign : 4 * W_pre * (N * W_on) =
        4 * N * (W_pre * W_on) := by ring
    rw [hAssign] at hAM'
    have hsq : (W_pre + N * W_on) ^ 2 <= W_batch ^ 2 :=
      Nat.pow_le_pow_left hBatch 2
    exact le_trans hAM' hsq
  have hFirst : c * W_batch ^ 2 >= 4 * N * r := by
    have hTradeN : 4 * N * r <= 4 * N * (c * W_pre * W_on) :=
      Nat.mul_le_mul_left (4 * N) hPreOn
    have hScale : 4 * N * (c * W_pre * W_on) <= c * W_batch ^ 2 := by
      have h := Nat.mul_le_mul_left c hBatchCore
      have heqL : c * (4 * N * (W_pre * W_on)) =
          4 * N * (c * W_pre * W_on) := by ring
      have heqR : c * W_batch ^ 2 = c * W_batch ^ 2 := rfl
      rwa [heqL] at h
    exact le_trans hTradeN hScale
  have hTotCore : 4 * (W_pre * W_on) <= W_tot ^ 2 := by
    have hAM := four_mul_mul_le_sq W_pre W_on
    have hAM' : 4 * W_pre * W_on <= (W_pre + W_on) ^ 2 := hAM
    have hAssign : 4 * W_pre * W_on = 4 * (W_pre * W_on) := by ring
    rw [hAssign] at hAM'
    have hsq : (W_pre + W_on) ^ 2 <= W_tot ^ 2 :=
      Nat.pow_le_pow_left hTot 2
    exact le_trans hAM' hsq
  have hSecond : c * W_tot ^ 2 >= 4 * r := by
    have hTrade4 : 4 * r <= 4 * (c * W_pre * W_on) :=
      Nat.mul_le_mul_left 4 hPreOn
    have hScale : 4 * (c * W_pre * W_on) <= c * W_tot ^ 2 := by
      have h := Nat.mul_le_mul_left c hTotCore
      have heqL : c * (4 * (W_pre * W_on)) =
          4 * (c * W_pre * W_on) := by ring
      rwa [heqL] at h
    exact le_trans hTrade4 hScale
  exact ⟨hFirst, hSecond⟩

/-- Alias `main` for `ECDLP.R1140.H2`. -/
theorem main (r c N W_pre W_on W_batch W_tot : Nat)
    (hN : 1 <= N)
    (hc : 1 <= c)
    (hPreOn : c * W_pre * W_on >= r)
    (hBatch : W_batch >= W_pre + N * W_on)
    (hTot : W_tot >= W_pre + W_on) :
    c * W_batch ^ 2 >= 4 * N * r ∧
      c * W_tot ^ 2 >= 4 * r :=
  H2 r c N W_pre W_on W_batch W_tot
    hN hc hPreOn hBatch hTot

end R1140
end ECDLP
