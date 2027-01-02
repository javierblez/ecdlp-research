import Mathlib.Tactic

namespace ECDLP
namespace R1135

/-! # R1135 Step 2: Worst-case-to-average-case barrier inheritance (`ECDLP.R1135.H2`)

Model assumptions (evidence status: proved algebraic barrier implication):
* Prime-order subgroup $\langle P\rangle$ of order $r$ on
  $E/\mathbb{F}_p : y^2=x^3+ax+b$ ($p>3$, discriminant nonzero).
* Worst-case RSR wrapper satisfies
  `W_wc <= K * (C_blind + C_avg + C_ver)`, where `C_ver` is verification cost.
* Worst-case ECDLP lower bound `W_wc^2 >= r`.
* Solver-dominance `C_avg >= C_blind + C_ver`.

`H2` proves `K^2 * (C_blind + C_avg + C_ver)^2 >= r` and
`4 * K^2 * C_avg^2 >= r`.
-/

/-- `ECDLP.R1135.H2`: worst-case-to-average-case barrier inheritance. -/
theorem H2 (r K C_blind C_avg C_ver W_wc : Nat)
    (h_upper : W_wc <= K * (C_blind + C_avg + C_ver))
    (h_lower : W_wc ^ 2 >= r)
    (h_dom : C_avg >= C_blind + C_ver) :
    K ^ 2 * (C_blind + C_avg + C_ver) ^ 2 >= r ∧
      4 * K ^ 2 * C_avg ^ 2 >= r := by
  -- Lower bound transfers through the wrapper upper bound.
  have hWsq : W_wc ^ 2 <= (K * (C_blind + C_avg + C_ver)) ^ 2 :=
    Nat.pow_le_pow_left h_upper 2
  have hKsq : (K * (C_blind + C_avg + C_ver)) ^ 2 =
      K ^ 2 * (C_blind + C_avg + C_ver) ^ 2 := by ring
  have hfirst : K ^ 2 * (C_blind + C_avg + C_ver) ^ 2 >= r := by
    rw [← hKsq]
    exact le_trans h_lower hWsq
  -- Solver dominance: C_blind + C_avg + C_ver <= 2*C_avg.
  have hsum_le : C_blind + C_avg + C_ver <= 2 * C_avg := by omega
  have hsum_sq : (C_blind + C_avg + C_ver) ^ 2 <= (2 * C_avg) ^ 2 :=
    Nat.pow_le_pow_left hsum_le 2
  have hsq_eq : (2 * C_avg) ^ 2 = 4 * C_avg ^ 2 := by ring
  have hKsum : K ^ 2 * (C_blind + C_avg + C_ver) ^ 2 <=
      K ^ 2 * (2 * C_avg) ^ 2 :=
    Nat.mul_le_mul_left (K ^ 2) hsum_sq
  have hK2 : K ^ 2 * (2 * C_avg) ^ 2 = 4 * K ^ 2 * C_avg ^ 2 := by ring
  have hsecond : 4 * K ^ 2 * C_avg ^ 2 >= r := by
    rw [← hK2]
    exact le_trans hfirst hKsum
  exact ⟨hfirst, hsecond⟩

/-- `main` alias for `H2`. -/
theorem main (r K C_blind C_avg C_ver W_wc : Nat)
    (h_upper : W_wc <= K * (C_blind + C_avg + C_ver))
    (h_lower : W_wc ^ 2 >= r)
    (h_dom : C_avg >= C_blind + C_ver) :
    K ^ 2 * (C_blind + C_avg + C_ver) ^ 2 >= r ∧
      4 * K ^ 2 * C_avg ^ 2 >= r :=
  H2 r K C_blind C_avg C_ver W_wc h_upper h_lower h_dom

end R1135
end ECDLP
