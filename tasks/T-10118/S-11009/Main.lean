import Mathlib

/-!
# T-10118: sextic-twist trace identity and embedding-degree order bound

Formal Lean 4 / Mathlib proofs with no `sorry`, no custom axioms, and no
`#command`s.

(1) If `4p = L^2 + 27M^2` and `L ≡ M [ZMOD 2]`, then the six sextic-twist
Frobenius traces `±L, ±(L+9M)/2, ±(L-9M)/2` sum to `0` and their squares sum
to `12p`.  The algebraic identity holds over `ℚ` for all `L,M`; the parity
hypothesis ensures that the six displayed values are integers.

(2) If `r` is prime, `k > 0`, and `r | p^k - 1`, then
`orderOf (p : ZMod r) ∣ k`, hence `orderOf (p : ZMod r) ≤ k`.
This is the arithmetic order bound behind the embedding-degree / MOV-Frey-Rück
analysis: any `k` with `r | p^k - 1` is a multiple of the order of `p mod r`.
-/

namespace ECDLP.R999

/-- The six sextic-twist traces as rational numbers. -/
def sexticTraces (L M : ℚ) : Fin 6 → ℚ :=
  ![L, -L, (L + 9 * M) / 2, -(L + 9 * M) / 2, (L - 9 * M) / 2,
    -(L - 9 * M) / 2]

/-- Sum of the six traces is zero. -/
theorem sexticTraces_sum_eq_zero (L M : ℚ) :
    (sexticTraces L M 0) + (sexticTraces L M 1) + (sexticTraces L M 2)
      + (sexticTraces L M 3) + (sexticTraces L M 4) + (sexticTraces L M 5) = 0 := by
  simp [sexticTraces]
  ring

/-- Sum of the squares of the six traces is `12p` when `4p = L^2 + 27M^2`. -/
theorem sexticTraces_sum_sq_eq (p L M : ℚ) (hp : 4 * p = L ^ 2 + 27 * M ^ 2) :
    (sexticTraces L M 0) ^ 2 + (sexticTraces L M 1) ^ 2
        + (sexticTraces L M 2) ^ 2 + (sexticTraces L M 3) ^ 2
        + (sexticTraces L M 4) ^ 2 + (sexticTraces L M 5) ^ 2 = 12 * p := by
  have hsq :
      (sexticTraces L M 0) ^ 2 + (sexticTraces L M 1) ^ 2
          + (sexticTraces L M 2) ^ 2 + (sexticTraces L M 3) ^ 2
          + (sexticTraces L M 4) ^ 2 + (sexticTraces L M 5) ^ 2
        = 3 * (L ^ 2 + 27 * M ^ 2) := by
    simp [sexticTraces]
    ring
  rw [hsq]
  have hp' : L ^ 2 + 27 * M ^ 2 = 4 * p := hp.symm
  rw [hp']
  ring

/-- Under the parity hypothesis `2 ∣ L - M` (the divisibility form of
`L ≡ M [ZMOD 2]`), both integer traces `(L ± 9M)/2` are integers. -/
theorem sextic_trace_int (L M : ℤ) (h : 2 ∣ L - M) :
    (2 : ℤ) ∣ L + 9 * M ∧ (2 : ℤ) ∣ L - 9 * M := by
  have h10 : (2 : ℤ) ∣ 10 * M := by
    use 5 * M
    ring
  have h8 : (2 : ℤ) ∣ 8 * M := by
    use 4 * M
    ring
  constructor
  · rw [show L + 9 * M = (L - M) + 10 * M by ring]
    exact dvd_add h h10
  · rw [show L - 9 * M = (L - M) - 8 * M by ring]
    exact dvd_sub h h8

/-- `L ≡ M [ZMOD 2]` is equivalent to `2 ∣ L - M`; the forward direction is
  what the parity hypothesis gives. -/
theorem modEq_two_iff_dvd_sub (L M : ℤ) : L ≡ M [ZMOD 2] ↔ 2 ∣ L - M := by
  constructor
  · intro h
    rcases Int.ModEq.dvd h with ⟨c, hc⟩
    use -c
    linarith
  · intro h
    exact (Int.modEq_iff_dvd.mpr h).symm

/-- The six integer traces (under the parity hypothesis), with the sum and
sum-of-squares identities. -/
theorem sextic_twist_integer_identity
    (p L M : ℤ) (hp : (4 * p : ℚ) = (L : ℚ) ^ 2 + 27 * (M : ℚ) ^ 2)
    (hparity : L ≡ M [ZMOD 2]) :
    ((2 : ℤ) ∣ L + 9 * M ∧ (2 : ℤ) ∣ L - 9 * M) ∧
    ((L : ℚ) + (-(L : ℚ)) + (((L : ℚ) + 9 * (M : ℚ)) / 2)
        + (-(((L : ℚ) + 9 * (M : ℚ)) / 2))
      + (((L : ℚ) - 9 * (M : ℚ)) / 2) + (-(((L : ℚ) - 9 * (M : ℚ)) / 2)) = 0 ∧
    (L : ℚ) ^ 2 + (-(L : ℚ)) ^ 2
      + (((L : ℚ) + 9 * (M : ℚ)) / 2) ^ 2
        + (-(((L : ℚ) + 9 * (M : ℚ)) / 2)) ^ 2
      + (((L : ℚ) - 9 * (M : ℚ)) / 2) ^ 2
        + (-(((L : ℚ) - 9 * (M : ℚ)) / 2)) ^ 2 = 12 * (p : ℚ)) := by
  have hdiv : 2 ∣ L - M := (modEq_two_iff_dvd_sub L M).mp hparity
  have hint := sextic_trace_int L M hdiv
  constructor
  · exact hint
  · constructor
    · ring
    · have hsq :
          (L : ℚ) ^ 2 + (-(L : ℚ)) ^ 2
            + (((L : ℚ) + 9 * (M : ℚ)) / 2) ^ 2
              + (-(((L : ℚ) + 9 * (M : ℚ)) / 2)) ^ 2
            + (((L : ℚ) - 9 * (M : ℚ)) / 2) ^ 2
              + (-(((L : ℚ) - 9 * (M : ℚ)) / 2)) ^ 2
          = 3 * ((L : ℚ) ^ 2 + 27 * (M : ℚ) ^ 2) := by
        ring
      rw [hsq, ← hp]
      ring

/-- If `r | p^k - 1` with `k > 0`, then the multiplicative order of `p`
modulo `r` divides `k`. -/
theorem orderOf_dvd_of_dvd_pow_sub_one
    (p r k : ℕ)
    (hdiv : (r : ℤ) ∣ (p : ℤ) ^ k - 1) :
    orderOf (p : ZMod r) ∣ k := by
  have hpow : (p : ZMod r) ^ k = 1 := by
    have hz : (((p : ℤ) ^ k - 1 : ℤ) : ZMod r) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact hdiv
    have hcast : (((p : ℤ) ^ k - 1 : ℤ) : ZMod r) = (p : ZMod r) ^ k - 1 := by
      push_cast
      ring
    rw [hcast] at hz
    exact sub_eq_zero.mp hz
  exact orderOf_dvd_of_pow_eq_one hpow

/-- Corollary: the order is at most `k`. -/
theorem orderOf_le_of_dvd_pow_sub_one
    (p r k : ℕ) (hk : 0 < k)
    (hdiv : (r : ℤ) ∣ (p : ℤ) ^ k - 1) :
    orderOf (p : ZMod r) ≤ k :=
  Nat.le_of_dvd hk (orderOf_dvd_of_dvd_pow_sub_one p r k hdiv)

end ECDLP.R999