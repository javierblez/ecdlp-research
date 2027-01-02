import Mathlib.Tactic

/-!
# R1141 Step 2: Amortized per-target and batch-size conservation
(`ECDLP.R1141.H2`)

## Setting

General prime-field elliptic curve
`E / F_p : y^2 = x^3 + a*x + b` (`p > 3`,
`4*a^3 + 27*b^2 != 0 (mod p)`) with prime-order subgroup `<P>` of order
`r`, batch size `1 <= N <= N_max`, and amortized per-target work
`W_amort` satisfying `N * W_amort >= W_tot`.

Total-work floor (from H1):
`c * W_tot^2 >= N * r + c * (N * C_ver)^2`.

## Proved conservation

`H2` proves:

* `c * (N * W_amort)^2 >= N * r + c * (N * C_ver)^2`;
* `c * N * W_amort^2 >= r`;
* `c * N_max * W_amort^2 >= r`.

Dividing by `N >= 1` isolates the exact `1/sqrt(N)` amortization factor:
`W_amort = Omega(sqrt(r/N))`.  Only as `N -> infinity` does this become
`o(sqrt(r))` per-target work; at `N = 1` it reduces to the single-target
`Omega(sqrt(r))` floor, so batch amortization alone does not yield a
single-instance `o(sqrt(r))` ECDLP algorithm.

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

/-- `ECDLP.R1141.H2`: amortized per-target work and batch-size
conservation. -/
theorem H2 (r N N_max c C_ver W_amort W_tot : Nat)
    (hN : 1 <= N)
    (hNmax : N <= N_max)
    (hAvg : N * W_amort >= W_tot)
    (hFloor : c * W_tot ^ 2 >=
      N * r + c * (N * C_ver) ^ 2) :
    c * (N * W_amort) ^ 2 >=
        N * r + c * (N * C_ver) ^ 2 ∧
      c * N * W_amort ^ 2 >= r ∧
      c * N_max * W_amort ^ 2 >= r := by
  have hNpos : 0 < N := by omega
  have hTotSq : W_tot ^ 2 <= (N * W_amort) ^ 2 :=
    Nat.pow_le_pow_left hAvg 2
  have hTotMul : c * W_tot ^ 2 <= c * (N * W_amort) ^ 2 :=
    Nat.mul_le_mul_left c hTotSq
  have hFirst : c * (N * W_amort) ^ 2 >=
      N * r + c * (N * C_ver) ^ 2 :=
    le_trans hFloor hTotMul
  have hPruned : c * (N * W_amort) ^ 2 >= N * r := by
    have hNonneg : 0 <= c * (N * C_ver) ^ 2 := Nat.zero_le _
    omega
  have hRewrite : c * (N * W_amort) ^ 2 =
      N * (c * N * W_amort ^ 2) := by ring
  have hRewriteNr : N * r = N * r := rfl
  have hSecond : c * N * W_amort ^ 2 >= r := by
    rw [hRewrite] at hPruned
    have hCancel : c * N * W_amort ^ 2 >= r :=
      Nat.le_of_mul_le_mul_left (by simpa [hRewriteNr] using hPruned) hNpos
    exact hCancel
  have hNle : N <= N_max := hNmax
  have hWsq : N * W_amort ^ 2 <= N_max * W_amort ^ 2 :=
    Nat.mul_le_mul_right (W_amort ^ 2) hNle
  have hMul : c * N * W_amort ^ 2 <= c * N_max * W_amort ^ 2 := by
    have h := Nat.mul_le_mul_left c hWsq
    simpa [Nat.mul_assoc] using h
  have hThird : c * N_max * W_amort ^ 2 >= r := le_trans hSecond hMul
  exact ⟨hFirst, hSecond, hThird⟩

/-- Alias `main` for `ECDLP.R1141.H2`. -/
theorem main (r N N_max c C_ver W_amort W_tot : Nat)
    (hN : 1 <= N)
    (hNmax : N <= N_max)
    (hAvg : N * W_amort >= W_tot)
    (hFloor : c * W_tot ^ 2 >=
      N * r + c * (N * C_ver) ^ 2) :
    c * (N * W_amort) ^ 2 >=
        N * r + c * (N * C_ver) ^ 2 ∧
      c * N * W_amort ^ 2 >= r ∧
      c * N_max * W_amort ^ 2 >= r :=
  H2 r N N_max c C_ver W_amort W_tot hN hNmax hAvg hFloor

end R1141
end ECDLP
