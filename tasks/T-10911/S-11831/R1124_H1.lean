import Mathlib.Tactic

namespace ECDLP.R1124

/-- Pohlig-Hellman factor-split and prime-power lifting work conservation.

Part (1): if a composite subgroup order splits as `N = A * B`, the two
factor subproblems are solved with work budgets `W_A`, `W_B` satisfying
`A <= W_A ^ 2` and `B <= W_B ^ 2` (square-root work per factor), and the
total Pohlig-Hellman budget satisfies `W_A + W_B <= W_PH`, then
`A + B <= W_PH ^ 2`, `B <= W_PH ^ 2`, and `4 * N <= W_PH ^ 4`.

Part (2): if `e >= 1` prime-power lifts of an order-`q` subproblem each
cost `W_step` with `q <= W_step ^ 2` and total lifting budget
`e * W_step <= W_lift`, then `e ^ 2 * q <= W_lift ^ 2` and
`q <= W_lift ^ 2`. -/
theorem H1
    (N A B W_A W_B W_PH e q W_step W_lift : Nat)
    (hN : N = A * B)
    (hA : A <= W_A ^ 2)
    (hB : B <= W_B ^ 2)
    (hW : W_A + W_B <= W_PH)
    (he : 1 <= e)
    (hq : q <= W_step ^ 2)
    (hlift : e * W_step <= W_lift) :
    A + B <= W_PH ^ 2 ∧
    B <= W_PH ^ 2 ∧
    4 * N <= W_PH ^ 4 ∧
    e ^ 2 * q <= W_lift ^ 2 ∧
    q <= W_lift ^ 2 := by
  have hsum_sq : (W_A + W_B) ^ 2 <= W_PH ^ 2 :=
    Nat.pow_le_pow_left hW 2
  have hAB : A + B <= W_PH ^ 2 := by
    nlinarith [hA, hB, hsum_sq, Nat.zero_le (W_A * W_B)]
  have hB' : B <= W_PH ^ 2 := by omega
  have h4N : 4 * N <= W_PH ^ 4 := by
    have hamgm : 4 * (A * B) <= (A + B) ^ 2 := by
      nlinarith [sq_nonneg ((A : Int) - (B : Int))]
    have hsq : (A + B) ^ 2 <= (W_PH ^ 2) ^ 2 :=
      Nat.pow_le_pow_left hAB 2
    have hpow : (W_PH ^ 2) ^ 2 = W_PH ^ 4 := by ring
    omega
  have hlift_sq : (e * W_step) ^ 2 <= W_lift ^ 2 :=
    Nat.pow_le_pow_left hlift 2
  have heq : e ^ 2 * q <= W_lift ^ 2 := by
    have h1 : e ^ 2 * q <= e ^ 2 * W_step ^ 2 :=
      Nat.mul_le_mul_left _ hq
    have h2 : e ^ 2 * W_step ^ 2 = (e * W_step) ^ 2 := by ring
    omega
  have hq' : q <= W_lift ^ 2 := by
    have h1 : 1 * q <= e ^ 2 * q := by
      apply Nat.mul_le_mul_right
      nlinarith [he]
    omega
  exact ⟨hAB, hB', h4N, heq, hq'⟩

/-- Two-factor conservation alone, as a standalone corollary. -/
theorem H1_factor_split
    (N A B W_A W_B W_PH : Nat)
    (hN : N = A * B)
    (hA : A <= W_A ^ 2)
    (hB : B <= W_B ^ 2)
    (hW : W_A + W_B <= W_PH) :
    A + B <= W_PH ^ 2 ∧ B <= W_PH ^ 2 ∧ 4 * N <= W_PH ^ 4 := by
  have h := H1 N A B W_A W_B W_PH 1 0 0 0 hN hA hB hW
    (le_refl 1) (Nat.zero_le _) (Nat.zero_le _)
  exact ⟨h.1, h.2.1, h.2.2.1⟩

/-- Prime-power lifting conservation alone, as a standalone corollary. -/
theorem H1_prime_power_lift
    (e q W_step W_lift : Nat)
    (he : 1 <= e)
    (hq : q <= W_step ^ 2)
    (hlift : e * W_step <= W_lift) :
    e ^ 2 * q <= W_lift ^ 2 ∧ q <= W_lift ^ 2 := by
  have h := H1 0 0 0 0 0 0 e q W_step W_lift rfl
    (Nat.zero_le _) (Nat.zero_le _) (Nat.zero_le _) he hq hlift
  exact ⟨h.2.2.2.1, h.2.2.2.2⟩

end ECDLP.R1124
