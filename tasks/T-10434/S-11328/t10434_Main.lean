import Mathlib.Tactic

/-!
# `ECDLP.R1008.H2`: Cheon auxiliary-input work floor and divisor barrier

Cheon's auxiliary-input attack on a prime-order group of order `r` with an
oracle `[n^d]P` for `d | (r ± 1)` has work `O(sqrt (r / d) + sqrt d)`.
Model its two work terms by natural numbers `A` and `B` with
`r ≤ A^2 * d` and `d ≤ B^2`.

This file proves, with no `sorry` and no custom axioms:

* `cheon_floor`: `16 * r ≤ (A + B)^4`, i.e. `Omega (r^(1/4))` work even with
  an optimal auxiliary-input oracle;
* `bounded_divisor_barrier`: if `d ≤ D`, then `r ≤ D * A^2`, i.e.
  `Omega (sqrt r)` work whenever the auxiliary exponent `d` is bounded;
* `H2`: the combined statement `ECDLP.R1008.H2`.

The standard ECDLP input is only `(P, Q = [n]P)`, which supplies no `[n^d]P`
oracle, so these auxiliary-input bounds do not apply to standard ECDLP.
-/

namespace ECDLP.R1008

/-- Cheon auxiliary-input floor: `r ≤ A^2 d` and `d ≤ B^2` imply
`16 r ≤ (A + B)^4`. -/
theorem cheon_floor (r d A B : ℕ) (h1 : r ≤ A ^ 2 * d) (h2 : d ≤ B ^ 2) :
    16 * r ≤ (A + B) ^ 4 := by
  have hrd : r ≤ A ^ 2 * B ^ 2 := le_trans h1 (Nat.mul_le_mul_left (A ^ 2) h2)
  have hA : (A : ℤ) ≥ 0 := Int.natCast_nonneg A
  have hB : (B : ℤ) ≥ 0 := Int.natCast_nonneg B
  have key : 16 * ((A : ℤ) * B) ^ 2 ≤ ((A : ℤ) + B) ^ 4 := by
    have hs : 0 ≤ ((A : ℤ) - B) ^ 2 := sq_nonneg ((A : ℤ) - B)
    have ht : 0 ≤ (A : ℤ) ^ 2 + 6 * (A : ℤ) * B + (B : ℤ) ^ 2 := by
      nlinarith [sq_nonneg (A : ℤ), sq_nonneg (B : ℤ), hA, hB]
    have hmul : 0 ≤ ((A : ℤ) - B) ^ 2 *
        ((A : ℤ) ^ 2 + 6 * (A : ℤ) * B + (B : ℤ) ^ 2) :=
      mul_nonneg hs ht
    linarith [hmul]
  have hr_int : (16 * (r : ℤ)) ≤ 16 * ((A : ℤ) * B) ^ 2 := by
    have : (r : ℤ) ≤ (A : ℤ) ^ 2 * B ^ 2 := by exact_mod_cast hrd
    nlinarith
  have hfinal : (16 * (r : ℤ)) ≤ (((A : ℤ) + B) ^ 4) := le_trans hr_int key
  exact_mod_cast hfinal

/-- Bounded-divisor barrier: if `r ≤ A^2 d` and `d ≤ D`, then
`r ≤ D A^2`; hence work `Omega (sqrt r)` when `D` is fixed (e.g. `D = 6`). -/
theorem bounded_divisor_barrier (r d D A : ℕ) (h1 : r ≤ A ^ 2 * d) (hD : d ≤ D) :
    r ≤ D * A ^ 2 := by
  have h : A ^ 2 * d ≤ A ^ 2 * D := Nat.mul_le_mul_left (A ^ 2) hD
  have h' : r ≤ A ^ 2 * D := le_trans h1 h
  simpa [Nat.mul_comm] using h'

/-- `ECDLP.R1008.H2`: combined Cheon auxiliary-input floor and
bounded-divisor barrier. -/
theorem H2 (r d D A B : ℕ) (h1 : r ≤ A ^ 2 * d) (h2 : d ≤ B ^ 2)
    (hD : d ≤ D) :
    16 * r ≤ (A + B) ^ 4 ∧ r ≤ D * A ^ 2 :=
  ⟨cheon_floor r d A B h1 h2, bounded_divisor_barrier r d D A h1 hD⟩

end ECDLP.R1008
