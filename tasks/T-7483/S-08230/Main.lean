import Mathlib

namespace ECDLP.R359J0

/--
Two-fold pseudo-Mersenne (Crandall/Solinas) contraction.

For `p = B - c` with `0 < c` and `c^2 < B`, reducing a `2k`-bit integer
`x < B^2` by first folding `B ≡ c` produces
`y = q1 * c + r1 = q2 * B + r2` with `r2 < B`, `q2 ≤ c`, and
`q2 * c + r2 < 2 * B`.
-/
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

/--
The same contraction with the final representative written explicitly.
-/
theorem H2_contraction
    (B c x q1 r1 q2 r2 : ℕ)
    (hc : 0 < c)
    (hcB : c ^ 2 < B)
    (hx : x < B ^ 2)
    (hxrep : x = q1 * B + r1)
    (hr1 : r1 < B)
    (hyrep : q1 * c + r1 = q2 * B + r2)
    (hr2 : r2 < B) :
    q2 ≤ c ∧ q2 * c + r2 < 2 * B :=
  H2 B c x q1 r1 q2 r2 hc hcB hx hxrep hr1 hyrep hr2

end ECDLP.R359J0
