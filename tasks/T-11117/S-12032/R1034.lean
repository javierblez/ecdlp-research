import Mathlib.Tactic

namespace ECDLP
namespace R1034

/-!
# R1034 Step 2: `G_6`-quotient worst-case-to-average-case barrier inheritance
(`ECDLP.R1034.H2`)

Context: prime-order `j = 0` CM curve family
`E_b / F_p : y^2 = x^3 + b` with pseudo-Mersenne `p = 2^k - c ≡ 1 (mod 3)`,
`b ≠ 0`, prime order `r = #E_b(F_p) > 3`, cofactor `h = 1`, order-3
endomorphism `phi(x,y) = (beta x, y)` (`beta^2+beta+1 = 0` over `F_p`), and
`G_6 = <-1, phi>` of order 6.  The quotient action has `(r-1)/6` non-identity
`G_6`-orbits over the prime-order subgroup.

The lower bound `6 * c * W_wc^2 >= r - 1` isolates the `sqrt(6)` automorphism
factor arising from quotienting by `G_6`.  Given the wrapper upper bound
`W_wc <= K * (C_blind + C_avg + C_ver)` and solver-dominance
`C_blind + C_ver <= C_avg`, the total per-call quantity
`S = C_blind + C_avg + C_ver` satisfies `S <= 2 * C_avg`; squaring gives
`S^2 <= 4 * C_avg^2`.  Combined with the factor 6 and `K^2`, this yields the
factor-24 average-case conservation bound
`24 * c * K^2 * C_avg^2 >= r - 1`.

Evidence status: proved algebraic barrier-inheritance implication
(conditional on the stated wrapper/lower-bound/dominance hypotheses).
-/

/-- Upper-bound transfer through the `G_6`-quotient wrapper:
`6 * c * W_wc^2 <= 6 * c * K^2 * (C_blind + C_avg + C_ver)^2` follows from
`W_wc <= K * (C_blind + C_avg + C_ver)`. -/
theorem H2_six_upper (K c C_blind C_avg C_ver W_wc : Nat)
    (h_upper : W_wc <= K * (C_blind + C_avg + C_ver)) :
    6 * c * W_wc ^ 2 <=
      6 * c * K ^ 2 * (C_blind + C_avg + C_ver) ^ 2 := by
  have hsq : W_wc ^ 2 <= (K * (C_blind + C_avg + C_ver)) ^ 2 :=
    Nat.pow_le_pow_left h_upper 2
  have hmul : 6 * c * W_wc ^ 2 <=
      6 * c * (K * (C_blind + C_avg + C_ver)) ^ 2 :=
    Nat.mul_le_mul_left (6 * c) hsq
  have heq : 6 * c * (K * (C_blind + C_avg + C_ver)) ^ 2 =
      6 * c * K ^ 2 * (C_blind + C_avg + C_ver) ^ 2 := by ring
  rwa [heq] at hmul

/-- Solver-dominance step: `C_blind + C_ver <= C_avg` gives
`S = C_blind + C_avg + C_ver <= 2 * C_avg`, hence the factor-6 lower-bound
transfer becomes the factor-24 bound `6 * c * K^2 * S^2 <= 24 * c * K^2 * C_avg^2`.
-/
theorem H2_factor24_step (K c C_blind C_avg C_ver : Nat)
    (h_dom : C_avg >= C_blind + C_ver) :
    C_blind + C_avg + C_ver <= 2 * C_avg ∧
      6 * c * K ^ 2 * (C_blind + C_avg + C_ver) ^ 2 <=
        24 * c * K ^ 2 * C_avg ^ 2 := by
  have hsum : C_blind + C_avg + C_ver <= 2 * C_avg := by omega
  have hsq : (C_blind + C_avg + C_ver) ^ 2 <= (2 * C_avg) ^ 2 :=
    Nat.pow_le_pow_left hsum 2
  have hmul : 6 * c * K ^ 2 * (C_blind + C_avg + C_ver) ^ 2 <=
      6 * c * K ^ 2 * (2 * C_avg) ^ 2 :=
    Nat.mul_le_mul_left (6 * c * K ^ 2) hsq
  have h4 : 6 * c * K ^ 2 * (2 * C_avg) ^ 2 =
      24 * c * K ^ 2 * C_avg ^ 2 := by ring
  exact ⟨hsum, by rwa [h4] at hmul⟩

/-- `ECDLP.R1034.H2`: `G_6`-quotient worst-case-to-average-case barrier
inheritance. -/
theorem H2 (r K c C_blind C_avg C_ver W_wc : Nat)
    (_h_ver : 1 <= C_ver)
    (h_upper : W_wc <= K * (C_blind + C_avg + C_ver))
    (h_lower : 6 * c * W_wc ^ 2 >= r - 1)
    (h_dom : C_avg >= C_blind + C_ver) :
    6 * c * K ^ 2 * (C_blind + C_avg + C_ver) ^ 2 >= r - 1 ∧
      24 * c * K ^ 2 * C_avg ^ 2 >= r - 1 := by
  have hupper : 6 * c * W_wc ^ 2 <=
      6 * c * K ^ 2 * (C_blind + C_avg + C_ver) ^ 2 :=
    H2_six_upper K c C_blind C_avg C_ver W_wc h_upper
  have hfirst : 6 * c * K ^ 2 * (C_blind + C_avg + C_ver) ^ 2 >= r - 1 :=
    le_trans h_lower hupper
  have hstep := H2_factor24_step K c C_blind C_avg C_ver h_dom
  have hsecond : 24 * c * K ^ 2 * C_avg ^ 2 >= r - 1 :=
    le_trans hfirst hstep.2
  exact ⟨hfirst, hsecond⟩

/-- `main` alias for `ECDLP.R1034.H2`. -/
theorem main (r K c C_blind C_avg C_ver W_wc : Nat)
    (_h_ver : 1 <= C_ver)
    (h_upper : W_wc <= K * (C_blind + C_avg + C_ver))
    (h_lower : 6 * c * W_wc ^ 2 >= r - 1)
    (h_dom : C_avg >= C_blind + C_ver) :
    6 * c * K ^ 2 * (C_blind + C_avg + C_ver) ^ 2 >= r - 1 ∧
      24 * c * K ^ 2 * C_avg ^ 2 >= r - 1 :=
  H2 r K c C_blind C_avg C_ver W_wc
    _h_ver h_upper h_lower h_dom

end R1034
end ECDLP
