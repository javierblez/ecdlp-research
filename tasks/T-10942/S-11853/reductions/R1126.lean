import Mathlib

/-!
# ECDLP.R1126.H1 — Shoup GGM pairwise-collision and success-probability conservation

Scope: general prime-field elliptic curves
`E / F_p : y^2 = x^3 + a x + b` with `p > 3`,
`4 a^3 + 27 b^2 != 0 mod p`, and a prime-order subgroup `<P>` of order `r`.
In Shoup's Generic Group Model, an algorithm making `Q` group-operation queries
defines at most `Q` linear forms `a_i + b_i n (mod r)`, hence at most
`C(Q, 2) <= Q^2 / 2` distinct collision pairs, giving success probability
`epsilon = e_num / e_den <= Q^2 / (2 r)`, i.e. the pairwise-collision bound
`2 * e_num * r <= e_den * Q^2`.

The theorem below isolates the exact arithmetic conservation step. For all
natural numbers `r, Q, e_num, e_den, c` satisfying
`1 <= e_num`, `2 * e_num * r <= e_den * Q^2`, and `e_den <= c * e_num`
(so `epsilon = e_num / e_den >= 1 / c`), positive cancellation of `e_num`
yields `2 * r <= c * Q^2`; at `c = 2` (success probability at least `1/2`)
this specializes to `r <= Q^2`.

Consequently a Shoup-GGM solver with constant success probability
`epsilon >= 1 / c` must make `Q = Omega(sqrt(r / c))` group queries, so no
constant-probability generic algorithm can achieve `o(sqrt(r))` queries.
All arithmetic is over `Nat`, with zero `sorry` and only standard axioms.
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
    (r Q e_num e_den c : ℕ)
    (hnum : 1 ≤ e_num)
    (hbound : 2 * e_num * r ≤ e_den * Q ^ 2)
    (hprob : e_den ≤ c * e_num) :
    2 * r ≤ c * Q ^ 2 ∧ (c = 2 → r ≤ Q ^ 2) := by
  have hmul : e_num * (2 * r) ≤ e_num * (c * Q ^ 2) := by
    calc
      e_num * (2 * r) = 2 * e_num * r := by ring
      _ ≤ e_den * Q ^ 2 := hbound
      _ ≤ (c * e_num) * Q ^ 2 := Nat.mul_le_mul_right (Q ^ 2) hprob
      _ = e_num * (c * Q ^ 2) := by ring
  have hpos : 0 < e_num := Nat.lt_of_lt_of_le Nat.zero_lt_one hnum
  have hmain : 2 * r ≤ c * Q ^ 2 :=
    Nat.le_of_mul_le_mul_left hmul hpos
  refine ⟨hmain, ?_⟩
  intro hc
  rw [hc] at hmain
  exact Nat.le_of_mul_le_mul_left hmain (by norm_num : 0 < 2)

/-- Root-level alias for the first step of reduction R1126. -/
theorem main
    (r Q e_num e_den c : ℕ)
    (hnum : 1 ≤ e_num)
    (hbound : 2 * e_num * r ≤ e_den * Q ^ 2)
    (hprob : e_den ≤ c * e_num) :
    2 * r ≤ c * Q ^ 2 ∧ (c = 2 → r ≤ Q ^ 2) :=
  H1 r Q e_num e_den c hnum hbound hprob

end ECDLP.R1126
