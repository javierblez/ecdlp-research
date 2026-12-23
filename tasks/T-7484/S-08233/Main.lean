/-
T-7484 (J0-PseudoMersenne.3, reduction R890).

Standalone Lean 4 + Mathlib synthesis for pseudo-Mersenne moduli
`p = B - c` (`B = 2^k`) and the ordinary `j = 0` residue criterion:

* `H1` — two-fold Crandall folding preserves the exact residue modulo `B - c`;
* `H2` — two-fold pseudo-Mersenne contraction `q2 ≤ c` and
  `q2 * c + r2 < 2 * B` from `0 < c` and `c ^ 2 < B`;
* `H3` — if `3 ∣ B - 1`, then `3 ∣ (B - c) - 1 ↔ 3 ∣ c`;
* `main` — packaged synthesis of `H1`, `H2`, and `H3`.

No `sorry`, no `axiom`, and no local imports.
-/

import Mathlib

namespace ECDLP
namespace R359J0

/-- `ECDLP.R359J0.H1`: two-step Crandall folding preserves the exact
residue modulo `p = B - c`.  If `x = q1 * B + r1` and the first fold
`y = q1 * c + r1` is written as `y = q2 * B + r2`, then the second fold
`z = q2 * c + r2` satisfies `B - c ∣ x - z`, with the explicit quotient
`q1 + q2`. -/
theorem H1 (B c x q1 r1 q2 r2 : ℤ)
    (hx : x = q1 * B + r1)
    (hfold : q1 * c + r1 = q2 * B + r2) :
    B - c ∣ x - (q2 * c + r2) := by
  refine ⟨q1 + q2, ?_⟩
  rw [hx]
  linarith [hfold]

/-- `ECDLP.R359J0.H2`: two-fold pseudo-Mersenne (Crandall/Solinas)
contraction.  For `p = B - c` with `0 < c` and `c ^ 2 < B`, reducing a
`2k`-bit integer `x < B ^ 2` by first folding `B ≡ c` produces
`y = q1 * c + r1 = q2 * B + r2` with `r2 < B`, `q2 ≤ c`, and
`q2 * c + r2 < 2 * B`. -/
theorem H2
    (B c x q1 r1 q2 r2 : ℕ)
    (hc : 0 < c)
    (hcB : c ^ 2 < B)
    (hx : x < B ^ 2)
    (hxrep : x = q1 * B + r1)
    (hr1 : r1 < B)
    (hyrep : q1 * c + r1 = q2 * B + r2)
    (hr2 : r2 < B) :
    q2 ≤ c ∧ q2 * c + r2 < 2 * B := by
  have hBpos : 0 < B := lt_of_le_of_lt (Nat.zero_le (c ^ 2)) hcB
  have hq1B : q1 * B < B * B := by
    have hxB : q1 * B + r1 < B * B := by
      calc
        q1 * B + r1 = x := hxrep.symm
        _ < B ^ 2 := hx
        _ = B * B := by ring
    exact lt_of_le_of_lt (Nat.le_add_right _ _) hxB
  have hq1 : q1 < B := by
    exact (Nat.mul_lt_mul_right hBpos).mp (by simpa [Nat.mul_comm] using hq1B)
  have hfold_lt : q1 * c + r1 < (c + 1) * B := by
    have hq1c : q1 * c < B * c :=
      Nat.mul_lt_mul_of_pos_right hq1 hc
    nlinarith [hq1c, hr1]
  have hq2_lt : q2 < c + 1 := by
    apply (Nat.mul_lt_mul_right hBpos).mp
    have hle : q2 * B ≤ q2 * B + r2 := Nat.le_add_right _ _
    have heq : q2 * B + r2 = q1 * c + r1 := hyrep.symm
    calc
      q2 * B ≤ q2 * B + r2 := hle
      _ = q1 * c + r1 := heq
      _ < (c + 1) * B := hfold_lt
  have hq2_le : q2 ≤ c := by omega
  have hcontract : q2 * c + r2 < 2 * B := by
    have hq2c : q2 * c ≤ c * c := Nat.mul_le_mul_right c hq2_le
    have hcc : c * c = c ^ 2 := by ring
    nlinarith [hq2c, hcc, hcB, hr2]
  exact ⟨hq2_le, hcontract⟩

/-- `ECDLP.R359J0.H3`: for a pseudo-Mersenne modulus `p = B - c` with
`B ≡ 1 (mod 3)` (automatic when `B = 2 ^ (2 * m)`), the ordinary `j = 0`
residue criterion holds: `p ≡ 1 (mod 3)` iff `3 ∣ c`. -/
theorem H3 (B c : ℤ) (hB : 3 ∣ B - 1) :
    3 ∣ (B - c) - 1 ↔ 3 ∣ c := by
  have h : (B - c) - 1 = (B - 1) - c := by ring
  rw [h]
  constructor
  · intro hc
    have hdiff : 3 ∣ (B - 1) - ((B - 1) - c) := dvd_sub hB hc
    simpa using hdiff
  · intro hc
    exact dvd_sub hB hc

/-- `ECDLP.R359J0.main`: packaged synthesis of the two-step Crandall
folding divisibility `H1`, the two-fold contraction inequality `H2`, and
the `3 ∣ c` ordinary `j = 0` residue criterion `H3`. -/
theorem main
    (B c x q1 r1 q2 r2 : ℤ)
    (Bn cn xn q1n r1n q2n r2n : ℕ)
    (hB : 3 ∣ B - 1)
    (hx : x = q1 * B + r1)
    (hfold : q1 * c + r1 = q2 * B + r2)
    (hc : 0 < cn)
    (hcB : cn ^ 2 < Bn)
    (hxn : xn < Bn ^ 2)
    (hxrep : xn = q1n * Bn + r1n)
    (hr1 : r1n < Bn)
    (hyrep : q1n * cn + r1n = q2n * Bn + r2n)
    (hr2 : r2n < Bn) :
    (B - c ∣ x - (q2 * c + r2)) ∧
    (q2n ≤ cn ∧ q2n * cn + r2n < 2 * Bn) ∧
    (3 ∣ (B - c) - 1 ↔ 3 ∣ c) := by
  exact ⟨H1 B c x q1 r1 q2 r2 hx hfold,
    H2 Bn cn xn q1n r1n q2n r2n hc hcB hxn hxrep hr1 hyrep hr2,
    H3 B c hB⟩

end R359J0
end ECDLP
