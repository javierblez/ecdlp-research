import Mathlib

/-!
# Reduction R1124: Pohlig-Hellman Factor-Split, Cofactor-Clearing,
# and Prime-Order Collapse for General Prime-Field ECDLP

Scope: general prime-field elliptic curves
`E / F_p : y^2 = x^3 + a x + b` with `p > 3`, `4 a^3 + 27 b^2 != 0 mod p`,
prime-order subgroup `<P>` of order `r`, and target `Q = [n] P`.

The work budgets below are abstract natural-number group-operation counts.
For a subproblem of order `X` solved by a square-root generic method we
write `X <= W^2`.  The theorems are pure arithmetic consequences of these
budgets, so they hold for every curve in the stated scope.

* `H1`: Pohlig-Hellman factor-split and prime-power lifting conservation.
* `H2`: full-group `E(F_p)` cofactor-clearing overhead conservation.
* `H3`: prime-order collapse (`A = 1`, `B = r`, `e = 1`).
* `main`: conjunction of H1, H2, and H3.
-/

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
    have h1' : e ^ 2 * q <= e ^ 2 * W_step ^ 2 :=
      Nat.mul_le_mul_left _ hq
    have h2' : e ^ 2 * W_step ^ 2 = (e * W_step) ^ 2 := by ring
    omega
  have hq' : q <= W_lift ^ 2 := by
    have h1' : 1 * q <= e ^ 2 * q := by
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

/-- Full-group `E(F_p)` cofactor-clearing conservation (H2).

For `N = h * r` with cofactor `h >= 1`:
1. a cofactor-split solver with `W_h + W_r <= W_full` and
   `r <= W_r^2` satisfies `W_h^2 + r <= W_full^2` and `r <= W_full^2`;
2. an unfactored full-group generic search satisfying `h * r <= W_gen^2`
   satisfies `r <= W_gen^2`. -/
theorem H2
    (h r W_h W_r W_full W_gen : Nat)
    (h_h_pos : 1 <= h)
    (h_sum : W_h + W_r <= W_full)
    (h_r_bound : r <= W_r ^ 2)
    (h_unfactored : h * r <= W_gen ^ 2) :
    (W_h ^ 2 + r <= W_full ^ 2 ∧ r <= W_full ^ 2) ∧
    r <= W_gen ^ 2 := by
  have hsq : (W_h + W_r) ^ 2 <= W_full ^ 2 :=
    Nat.pow_le_pow_left h_sum 2
  have hwr : W_h ^ 2 + r <= W_full ^ 2 := by
    have hrw : r <= W_r ^ 2 := h_r_bound
    nlinarith [hsq, Nat.zero_le (W_h * W_r)]
  have hrfull : r <= W_full ^ 2 := by
    have hw : W_r <= W_full := by omega
    have hwr2 : W_r ^ 2 <= W_full ^ 2 := Nat.pow_le_pow_left hw 2
    omega
  have hrgen : r <= W_gen ^ 2 := by
    have h1' : r <= h * r := by
      have := Nat.mul_le_mul_right r h_h_pos
      simpa using this
    omega
  exact ⟨⟨hwr, hrfull⟩, hrgen⟩

/-- Prime-order collapse (H3).

On a prime-order subgroup `<P>` of order `r` the factor split is trivial
(`A = 1`, `B = r`) and there is a single lift (`e = 1`).  Hence
`1 + r <= W_PH^2` forces `r <= W_PH^2`, and `1^2 * r <= W_lift^2`
forces `r <= W_lift^2`.  Both bounds are the `Omega(sqrt r)` floor. -/
theorem H3
    (r W_PH W_lift : Nat)
    (hPH : 1 + r <= W_PH ^ 2)
    (hlift : 1 ^ 2 * r <= W_lift ^ 2) :
    r <= W_PH ^ 2 ∧ r <= W_lift ^ 2 := by
  constructor
  · omega
  · simpa using hlift

/-- H3 derived from the H1 factor-split clause at the trivial split
`A = 1`, `B = r` (with `W_A = 1` and factor budget `W_B`). -/
theorem H3_factor_split_corollary
    (r W_B W_PH W_lift : Nat)
    (hB : r <= W_B ^ 2)
    (hW : 1 + W_B <= W_PH)
    (hlift : 1 ^ 2 * r <= W_lift ^ 2) :
    r <= W_PH ^ 2 ∧ r <= W_lift ^ 2 := by
  have h := H1_factor_split r 1 r 1 W_B W_PH (by ring) (by norm_num) hB hW
  have hPH : r <= W_PH ^ 2 := by omega
  have hl : r <= W_lift ^ 2 := by simpa using hlift
  exact ⟨hPH, hl⟩

/-- Complete R1124 package: conjunction of H1, H2, and H3. -/
theorem main
    (N A B W_A W_B W_PH e q W_step W_lift : Nat)
    (hN : N = A * B)
    (hA : A <= W_A ^ 2)
    (hB : B <= W_B ^ 2)
    (hW : W_A + W_B <= W_PH)
    (he : 1 <= e)
    (hq : q <= W_step ^ 2)
    (hlift : e * W_step <= W_lift)
    (h r W_h W_r W_full W_gen : Nat)
    (h_h_pos : 1 <= h)
    (h_sum : W_h + W_r <= W_full)
    (h_r_bound : r <= W_r ^ 2)
    (h_unfactored : h * r <= W_gen ^ 2)
    (hPH3 : 1 + r <= W_PH ^ 2)
    (hlift3 : 1 ^ 2 * r <= W_lift ^ 2) :
    (A + B <= W_PH ^ 2 ∧
      B <= W_PH ^ 2 ∧
      4 * N <= W_PH ^ 4 ∧
      e ^ 2 * q <= W_lift ^ 2 ∧
      q <= W_lift ^ 2) ∧
    ((W_h ^ 2 + r <= W_full ^ 2 ∧ r <= W_full ^ 2) ∧
      r <= W_gen ^ 2) ∧
    (r <= W_PH ^ 2 ∧ r <= W_lift ^ 2) := by
  exact ⟨H1 N A B W_A W_B W_PH e q W_step W_lift
          hN hA hB hW he hq hlift,
         H2 h r W_h W_r W_full W_gen
          h_h_pos h_sum h_r_bound h_unfactored,
         H3 r W_PH W_lift hPH3 hlift3⟩

-- Root-level aliases for downstream reduction packaging.
theorem ECDLP_R1124_H3
    (r W_PH W_lift : Nat)
    (hPH : 1 + r <= W_PH ^ 2)
    (hlift : 1 ^ 2 * r <= W_lift ^ 2) :
    r <= W_PH ^ 2 ∧ r <= W_lift ^ 2 :=
  H3 r W_PH W_lift hPH hlift

end ECDLP.R1124
