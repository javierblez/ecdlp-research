import Mathlib

/-!
# R1005 — Hasse-Witt ordinary-curve forcing and sextic-twist sixth-power invariance

This module formalizes the two arithmetic reductions `ECDLP.R1005.H1` and
`ECDLP.R1005.H2` for the `j = 0` CM family
`E_b / F_p : y^2 = x^3 + b` over pseudo-Mersenne primes `p = 6m + 1`
(`m >= 1`, `b` nonzero mod `p`).

For such a prime, `(p - 1) / 2 = 3m`, and the Hasse-Witt coefficient is the
coefficient of `x^(p - 1) = x^(6m)` in `(x^3 + b)^3m`.  In the expansion
`(x^3 + b)^3m = sum_j binom(3m, j) x^(3j) b^(3m-j)`, the exponent `6m`
occurs at `j = 2m`, so the coefficient is
`binom(3m, 2m) b^m = binom(3m, m) b^m`.  Writing `C = binom(3m, m)`, the
Hasse-Witt invariant is `A_p(E_b) = C * b^m` mod `p`, and the Deuring
Hasse-Witt theorem identifies it with the Frobenius trace `t = p + 1 - #E_b(F_p)`
mod `p`.

`H1` is the prime-divisibility step: if `p` is prime, `p` does not divide `C`,
and `p` does not divide `b`, then `p` does not divide `C * b^m`; hence
`A_p(E_b)` is nonzero mod `p`, so `t` is nonzero mod `p`, so `E_b` is strictly
ordinary (the supersingular locus is exactly `t ≡ 0 mod p` for `p > 3`).

`H2` is the sextic-twist invariance: if `b^(6m) ≡ 1 mod p`, then
`(C * b^m)^6 ≡ C^6 mod p`.  For the six twists `E_(omega^j b)` with
`omega^6 = 1`, the hypothesis is twist-invariant and the conclusion gives
`A_p(E_(omega^j b))^6 = C^6` for every `j`, so the sixth power of the
Hasse-Witt invariant is independent of the sextic-twist representative.

The file uses only standard Lean/Mathlib axioms (`propext`,
`Classical.choice`, `Quot.sound`) and has no custom axioms.
-/

namespace ECDLP.R1005

/-- The Hasse-Witt value for the explicit binomial coefficient
`C = Nat.choose (3 * m) m`. -/
def hasseWittCoeff (m : ℕ) : ℕ := Nat.choose (3 * m) m

/-- The Hasse-Witt value `A_p(E_b) = C * b^m` mod `p`, with `C` explicit. -/
def hasseWittValue (C b m : ℕ) : ℕ := C * b ^ m

/-- H1: prime divisibility is prime.  If `p` is prime, `p` does not divide
`C`, and `p` does not divide `b`, then `p` does not divide `C * b^m`. -/
theorem H1 (p C b m : ℕ) (hp : Nat.Prime p) (hC : ¬ p ∣ C) (hb : ¬ p ∣ b) :
    ¬ p ∣ C * b ^ m := by
  induction m with
  | zero => simpa using hC
  | succ m ih =>
      intro h
      have h2 : C * b ^ (m + 1) = (C * b ^ m) * b := by ring
      have h3 : p ∣ (C * b ^ m) * b := by simpa [h2] using h
      rcases (hp.dvd_mul.mp h3) with hC' | hb'
      · exact ih hC'
      · exact hb hb'

/-- H2: sextic-twist sixth-power invariance.  If `b^(6m) ≡ 1 mod p`, then
`(C * b^m)^6 ≡ C^6 mod p`. -/
theorem H2 (p C b m : ℕ) (hp : Nat.Prime p) (h : b ^ (6 * m) ≡ 1 [MOD p]) :
    (C * b ^ m) ^ 6 ≡ C ^ 6 [MOD p] := by
  have hEq1 : (C * b ^ m) ^ 6 = C ^ 6 * (b ^ m) ^ 6 := by ring
  have hEq2 : (b ^ m) ^ 6 = b ^ (6 * m) := by rw [← pow_mul]; ring
  have h1 : (C * b ^ m) ^ 6 ≡ C ^ 6 * (b ^ m) ^ 6 [MOD p] := by rw [hEq1]
  have h2 : C ^ 6 * (b ^ m) ^ 6 ≡ C ^ 6 * b ^ (6 * m) [MOD p] := by rw [hEq2]
  have h3 : C ^ 6 * b ^ (6 * m) ≡ C ^ 6 * 1 [MOD p] :=
    Nat.ModEq.mul (Nat.ModEq.refl _) h
  have h4 : C ^ 6 * 1 ≡ C ^ 6 [MOD p] := by rw [mul_one]
  exact h1.trans (h2.trans (h3.trans h4))

/-- The binomial specialization of H1: the Hasse-Witt coefficient is nonzero
mod `p` when `p` is prime, `p` does not divide the binomial coefficient, and
`b` is nonzero mod `p`. -/
theorem H1_binomial (p b m : ℕ) (hp : Nat.Prime p)
    (hC : ¬ p ∣ hasseWittCoeff m) (hb : ¬ p ∣ b) :
    ¬ p ∣ hasseWittValue (hasseWittCoeff m) b m :=
  H1 p (hasseWittCoeff m) b m hp hC hb

/-- The binomial specialization of H2: for the Hasse-Witt value with
`C = binom(3m, m)`, the sixth power is `C^6` mod `p` whenever
`b^(6m) ≡ 1 mod p`. -/
theorem H2_binomial (p b m : ℕ) (hp : Nat.Prime p)
    (h : b ^ (6 * m) ≡ 1 [MOD p]) :
    hasseWittValue (hasseWittCoeff m) b m ^ 6 ≡ hasseWittCoeff m ^ 6 [MOD p] := by
  simpa [hasseWittValue] using H2 p (hasseWittCoeff m) b m hp h

/-- ZMod formulation of H1: the product is nonzero in the field `ZMod p`. -/
theorem H1_zmod (p C b m : ℕ) (hp : Nat.Prime p)
    (hC : (C : ZMod p) ≠ 0) (hb : (b : ZMod p) ≠ 0) :
    ((C * b ^ m : ℕ) : ZMod p) ≠ 0 := by
  haveI : Fact (Nat.Prime p) := ⟨hp⟩
  have hcast : ((C * b ^ m : ℕ) : ZMod p) = (C : ZMod p) * (b : ZMod p) ^ m := by
    push_cast
    ring
  rw [hcast]
  exact mul_ne_zero hC (pow_ne_zero m hb)

/-- ZMod formulation of H2. -/
theorem H2_zmod (p C b m : ℕ) (hp : Nat.Prime p)
    (h : (b : ZMod p) ^ (6 * m) = 1) :
    ((C * b ^ m : ℕ) : ZMod p) ^ 6 = (C : ZMod p) ^ 6 := by
  haveI : Fact (Nat.Prime p) := ⟨hp⟩
  have hcast : ((C * b ^ m : ℕ) : ZMod p) = (C : ZMod p) * (b : ZMod p) ^ m := by
    push_cast
    ring
  calc
    ((C * b ^ m : ℕ) : ZMod p) ^ 6
        = ((C : ZMod p) * (b : ZMod p) ^ m) ^ 6 := by rw [hcast]
    _ = (C : ZMod p) ^ 6 * ((b : ZMod p) ^ m) ^ 6 := by rw [mul_pow]
    _ = (C : ZMod p) ^ 6 * (b : ZMod p) ^ (m * 6) := by rw [pow_mul]
    _ = (C : ZMod p) ^ 6 * (b : ZMod p) ^ (6 * m) := by rw [Nat.mul_comm m 6]
    _ = (C : ZMod p) ^ 6 := by rw [h, mul_one]

/-- The combined R1005 statement: ordinary-curve forcing and sextic-twist
sixth-power invariance under the same hypotheses. -/
theorem main (p C b m : ℕ) (hp : Nat.Prime p) (hC : ¬ p ∣ C) (hb : ¬ p ∣ b)
    (h : b ^ (6 * m) ≡ 1 [MOD p]) :
    (¬ p ∣ C * b ^ m) ∧ ((C * b ^ m) ^ 6 ≡ C ^ 6 [MOD p]) :=
  ⟨H1 p C b m hp hC hb, H2 p C b m hp h⟩

/-- Main goal alias for the combined R1005 statement. -/
theorem main_goal (p C b m : ℕ) (hp : Nat.Prime p) (hC : ¬ p ∣ C) (hb : ¬ p ∣ b)
    (h : b ^ (6 * m) ≡ 1 [MOD p]) :
    (¬ p ∣ C * b ^ m) ∧ ((C * b ^ m) ^ 6 ≡ C ^ 6 [MOD p]) :=
  main p C b m hp hC hb h

end ECDLP.R1005
