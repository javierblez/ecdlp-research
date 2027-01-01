import Mathlib

/-!
# Reduction R1126: Shoup GGM Conservation, Monte Carlo Amplification,
# and Arithmetic-to-Bit-Complexity Lifting Collapse

Scope: general prime-field elliptic curves
`E / F_p : y^2 = x^3 + a x + b` with `p > 3`,
`4 a^3 + 27 b^2 != 0 mod p`, and a prime-order subgroup `<P>` of order `r`.
The work budgets below are abstract natural-number operation counts. The
theorems are pure arithmetic consequences of the stated work inequalities and
therefore apply to every curve in the stated scope.

* `H1`: Shoup GGM pairwise-collision and success-probability conservation:
  `2 * e_num * r <= e_den * Q^2` and `e_den <= c * e_num` imply
  `2 * r <= c * Q^2`, with `r <= Q^2` at `c = 2`.
* `H2`: Monte Carlo amplification and independent-trial work conservation:
  `K` independent trials with `e_den <= K * e_num` and `K * Q <= W_tot`
  imply `2 * r <= K * Q^2`, `2 * K * r <= W_tot^2`, and `2 * r <= W_tot^2`.
* `H3`: Arithmetic-to-bit-complexity lifting collapse: group operations of
  field-operation cost `C_op >= 1` and bit cost `B_bit >= 1` with
  `W_tot * C_op * B_bit <= W_bit` imply
  `2 * K * C_op^2 * B_bit^2 * r <= W_bit^2` and `r <= W_bit^2`.
* `main`: conjunction of H1, H2, and H3.
-/

namespace ECDLP.R1126

/-- `ECDLP.R1126.H1`: Shoup GGM pairwise-collision and success-probability
conservation.

Given `1 <= e_num`, the Shoup pairwise-collision bound
`2 * e_num * r <= e_den * Q^2`, and constant success probability
`e_den <= c * e_num` (that is `epsilon = e_num / e_den >= 1 / c`), we have
`2 * r <= c * Q^2`; moreover at `c = 2` (success probability at least `1/2`)
we have `r <= Q^2`. -/
theorem H1
    (r Q e_num e_den c : Nat)
    (hnum : 1 <= e_num)
    (hbound : 2 * e_num * r <= e_den * Q ^ 2)
    (hprob : e_den <= c * e_num) :
    2 * r <= c * Q ^ 2 ∧ (c = 2 → r <= Q ^ 2) := by
  have hmul : e_num * (2 * r) <= e_num * (c * Q ^ 2) := by
    calc
      e_num * (2 * r) = 2 * e_num * r := by ring
      _ <= e_den * Q ^ 2 := hbound
      _ <= (c * e_num) * Q ^ 2 := Nat.mul_le_mul_right (Q ^ 2) hprob
      _ = e_num * (c * Q ^ 2) := by ring
  have hpos : 0 < e_num := Nat.lt_of_lt_of_le Nat.zero_lt_one hnum
  have hmain : 2 * r <= c * Q ^ 2 :=
    Nat.le_of_mul_le_mul_left hmul hpos
  refine ⟨hmain, ?_⟩
  intro hc
  rw [hc] at hmain
  exact Nat.le_of_mul_le_mul_left hmain (by norm_num : 0 < 2)

/-- `ECDLP.R1126.H2`: Monte Carlo amplification and independent-trial work
conservation.

Starting from `K >= 1` independent trials, per-trial success probability
`e_num / e_den` satisfying the Shoup bound `2 * e_num * r <= e_den * Q^2`,
union-bound amplification threshold `e_den <= K * e_num`, and total amplified
work `K * Q <= W_tot`, we derive `2 * r <= K * Q^2`, `2 * K * r <= W_tot^2`,
and `2 * r <= W_tot^2`. Thus amplifying a low-probability trial with
`K` repetitions costs an extra `sqrt(K)` factor in total work rather than
breaking the `Omega(sqrt(r))` generic-group floor. -/
theorem H2
    (r Q K e_num e_den W_tot : Nat)
    (hnum : 1 <= e_num)
    (hK : 1 <= K)
    (hbound : 2 * e_num * r <= e_den * Q ^ 2)
    (hprob : e_den <= K * e_num)
    (hwork : K * Q <= W_tot) :
    2 * r <= K * Q ^ 2 ∧ 2 * K * r <= W_tot ^ 2 ∧ 2 * r <= W_tot ^ 2 := by
  have hmul : e_num * (2 * r) <= e_num * (K * Q ^ 2) := by
    calc
      e_num * (2 * r) = 2 * e_num * r := by ring
      _ <= e_den * Q ^ 2 := hbound
      _ <= (K * e_num) * Q ^ 2 := Nat.mul_le_mul_right (Q ^ 2) hprob
      _ = e_num * (K * Q ^ 2) := by ring
  have hpos : 0 < e_num := Nat.lt_of_lt_of_le Nat.zero_lt_one hnum
  have h2rKQ : 2 * r <= K * Q ^ 2 :=
    Nat.le_of_mul_le_mul_left hmul hpos
  have h2Kr : 2 * K * r <= W_tot ^ 2 := by
    calc
      2 * K * r = K * (2 * r) := by ring
      _ <= K * (K * Q ^ 2) := Nat.mul_le_mul_left K h2rKQ
      _ = (K * Q) ^ 2 := by ring
      _ <= W_tot ^ 2 := Nat.pow_le_pow_left hwork 2
  have h2rW : 2 * r <= W_tot ^ 2 := by
    have hkr : r <= K * r := by
      have h := Nat.mul_le_mul_right r hK
      simpa using h
    have h1 : 2 * r <= 2 * (K * r) := Nat.mul_le_mul_left 2 hkr
    have h2 : 2 * (K * r) = 2 * K * r := by ring
    exact le_trans h1 (le_trans (le_of_eq h2) h2Kr)
  exact ⟨h2rKQ, h2Kr, h2rW⟩

/-- `ECDLP.R1126.H3`: arithmetic-to-bit-complexity lifting collapse.

From the Monte Carlo conservation bounds of H2, together with field-operation
cost `C_op >= 1` per group operation, bit cost `B_bit >= 1` per field
operation, and total bit complexity estimate `W_tot * C_op * B_bit <= W_bit`,
we obtain `2 * K * C_op^2 * B_bit^2 * r <= W_bit^2` and the lifted
square-root floor `r <= W_bit^2`. -/
theorem H3
    (r Q K e_num e_den C_op B_bit W_tot W_bit : Nat)
    (hnum : 1 <= e_num)
    (hK : 1 <= K)
    (hCop : 1 <= C_op)
    (hBbit : 1 <= B_bit)
    (hbound : 2 * e_num * r <= e_den * Q ^ 2)
    (hprob : e_den <= K * e_num)
    (hwork : K * Q <= W_tot)
    (hbit : W_tot * C_op * B_bit <= W_bit) :
    2 * K * C_op ^ 2 * B_bit ^ 2 * r <= W_bit ^ 2 ∧ r <= W_bit ^ 2 := by
  have h2 := H2 r Q K e_num e_den W_tot hnum hK hbound hprob hwork
  have h2Kr : 2 * K * r <= W_tot ^ 2 := h2.2.1
  have hbig : 2 * K * C_op ^ 2 * B_bit ^ 2 * r <= W_bit ^ 2 := by
    calc
      2 * K * C_op ^ 2 * B_bit ^ 2 * r =
          (2 * K * r) * C_op ^ 2 * B_bit ^ 2 := by ring
      _ <= W_tot ^ 2 * C_op ^ 2 * B_bit ^ 2 := by
        have h1 := Nat.mul_le_mul_right (C_op ^ 2) h2Kr
        exact Nat.mul_le_mul_right (B_bit ^ 2) h1
      _ <= W_bit ^ 2 := by
        have hmono : (W_tot * C_op * B_bit) ^ 2 <= W_bit ^ 2 :=
          Nat.pow_le_pow_left hbit 2
        have heq : (W_tot * C_op * B_bit) ^ 2 =
            W_tot ^ 2 * C_op ^ 2 * B_bit ^ 2 := by ring
        rwa [heq] at hmono
  have hC2 : 1 <= C_op ^ 2 := by
    calc
      1 = 1 ^ 2 := by norm_num
      _ <= C_op ^ 2 := Nat.pow_le_pow_left hCop 2
  have hB2 : 1 <= B_bit ^ 2 := by
    calc
      1 = 1 ^ 2 := by norm_num
      _ <= B_bit ^ 2 := Nat.pow_le_pow_left hBbit 2
  have h2K : 1 <= 2 * K := by
    calc
      1 = 1 * 1 := by ring
      _ <= 2 * K := Nat.mul_le_mul (by norm_num : 1 <= 2) hK
  have h2KC : 1 <= 2 * K * C_op ^ 2 := by
    calc
      1 = 1 * 1 := by ring
      _ <= (2 * K) * C_op ^ 2 := Nat.mul_le_mul h2K hC2
  have hone : 1 <= 2 * K * C_op ^ 2 * B_bit ^ 2 := by
    calc
      1 = 1 * 1 := by ring
      _ <= (2 * K * C_op ^ 2) * B_bit ^ 2 := Nat.mul_le_mul h2KC hB2
  have hr_le : r <= 2 * K * C_op ^ 2 * B_bit ^ 2 * r := by
    calc
      r = 1 * r := by ring
      _ <= (2 * K * C_op ^ 2 * B_bit ^ 2) * r :=
        Nat.mul_le_mul_right r hone
  exact ⟨hbig, le_trans hr_le hbig⟩

/-- Complete R1126 package: conjunction of H1, H2, and H3. -/
theorem main
    (r Q e_num e_den c K C_op B_bit W_tot W_bit : Nat)
    (hnum : 1 <= e_num)
    (hK : 1 <= K)
    (hCop : 1 <= C_op)
    (hBbit : 1 <= B_bit)
    (hbound : 2 * e_num * r <= e_den * Q ^ 2)
    (hprob1 : e_den <= c * e_num)
    (hprob2 : e_den <= K * e_num)
    (hwork : K * Q <= W_tot)
    (hbit : W_tot * C_op * B_bit <= W_bit) :
    (2 * r <= c * Q ^ 2 ∧ (c = 2 → r <= Q ^ 2)) ∧
    (2 * r <= K * Q ^ 2 ∧ 2 * K * r <= W_tot ^ 2 ∧ 2 * r <= W_tot ^ 2) ∧
    (2 * K * C_op ^ 2 * B_bit ^ 2 * r <= W_bit ^ 2 ∧ r <= W_bit ^ 2) := by
  exact ⟨H1 r Q e_num e_den c hnum hbound hprob1,
         H2 r Q K e_num e_den W_tot hnum hK hbound hprob2 hwork,
         H3 r Q K e_num e_den C_op B_bit W_tot W_bit
           hnum hK hCop hBbit hbound hprob2 hwork hbit⟩

-- Root-level alias for downstream reduction packaging.
theorem ECDLP_R1126_H3
    (r Q K e_num e_den C_op B_bit W_tot W_bit : Nat)
    (hnum : 1 <= e_num)
    (hK : 1 <= K)
    (hCop : 1 <= C_op)
    (hBbit : 1 <= B_bit)
    (hbound : 2 * e_num * r <= e_den * Q ^ 2)
    (hprob : e_den <= K * e_num)
    (hwork : K * Q <= W_tot)
    (hbit : W_tot * C_op * B_bit <= W_bit) :
    2 * K * C_op ^ 2 * B_bit ^ 2 * r <= W_bit ^ 2 ∧ r <= W_bit ^ 2 :=
  H3 r Q K e_num e_den C_op B_bit W_tot W_bit
    hnum hK hCop hBbit hbound hprob hwork hbit

end ECDLP.R1126
