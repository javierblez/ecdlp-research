import Mathlib

/-!
# T-7838: Legendre-Symbol Multiplicativity, Euler Power Criterion, and Quadratic Reciprocity

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, or syntax extensions) proving:

1. **Multiplicativity & basic values**:
   - `legendre_mul`: `legendreSym p (a * b) = legendreSym p a * legendreSym p b`.
   - `legendre_one`, `legendre_zero`, `legendre_pow`.
2. **Euler power criterion & square-symbol value**:
   - `legendre_euler_pow`: `(legendreSym p a : ZMod p) = (a : ZMod p) ^ (p / 2)`.
   - `legendre_sq_eq_one`: `(a : ZMod p) ≠ 0 → legendreSym p (a ^ 2) = 1`.
   - `legendre_eq_one_iff`: `legendreSym p a = 1 ↔ (a : ZMod p) ≠ 0 ∧ IsSquare (a : ZMod p)`.
   - `legendre_neg_one`: `p ≠ 2 → legendreSym p (-1) = (-1) ^ (p / 2)` (first supplementary law).
3. **Quadratic reciprocity & mod-4 corollaries**:
   - `legendre_quadratic_reciprocity`: for distinct odd primes `p, q`,
     `legendreSym q p * legendreSym p q = (-1) ^ (p / 2 * (q / 2))`.
   - `legendre_reciprocity_mod4_one`: when `p % 4 = 1` (or `q % 4 = 1`),
     `legendreSym q p = legendreSym p q`.
   - `legendre_reciprocity_mod4_three`: when `p % 4 = 3 ∧ q % 4 = 3`,
     `legendreSym q p = -legendreSym p q`.
-/

namespace LegendreReciprocity

section BasicAndEuler

variable (p : ℕ) [Fact (Nat.Prime p)]

/-- Multiplicativity of the Legendre symbol: `(a * b / p) = (a / p) * (b / p)`. -/
theorem legendre_mul (a b : ℤ) :
    legendreSym p (a * b) = legendreSym p a * legendreSym p b :=
  legendreSym.mul p a b

/-- Value at `1`: `(1 / p) = 1`. -/
theorem legendre_one : legendreSym p 1 = 1 :=
  legendreSym.at_one p

/-- Value at `0`: `(0 / p) = 0`. -/
theorem legendre_zero : legendreSym p 0 = 0 :=
  legendreSym.at_zero p

/-- Power law: `(a^k / p) = (a / p)^k`. -/
theorem legendre_pow (a : ℤ) (k : ℕ) :
    legendreSym p (a ^ k) = (legendreSym p a) ^ k := by
  induction k with
  | zero => simp [legendreSym.at_one]
  | succ k ih => rw [pow_succ, legendreSym.mul, ih, pow_succ]

/-- Euler's power criterion: `(legendreSym p a : ZMod p) = (a : ZMod p) ^ (p / 2)`. -/
theorem legendre_euler_pow (a : ℤ) :
    (legendreSym p a : ZMod p) = (a : ZMod p) ^ (p / 2) :=
  legendreSym.eq_pow p a

/-- Value on nonzero squares: for `(a : ZMod p) ≠ 0`, `legendreSym p (a ^ 2) = 1`. -/
theorem legendre_sq_eq_one {a : ℤ} (ha : (a : ZMod p) ≠ 0) :
    legendreSym p (a ^ 2) = 1 := by
  rw [legendre_pow, legendreSym.sq_one p ha]

/-- Characterization of `(a / p) = 1` in terms of nonzero squares in `ZMod p`. -/
theorem legendre_eq_one_iff {a : ℤ} (ha : (a : ZMod p) ≠ 0) :
    legendreSym p a = 1 ↔ IsSquare (a : ZMod p) :=
  legendreSym.eq_one_iff p ha

/-- First supplementary law: for odd prime `p`, `(-1 / p) = (-1) ^ (p / 2)`. -/
theorem legendre_neg_one (hp2 : p ≠ 2) :
    legendreSym p (-1) = (-1 : ℤ) ^ (p / 2) := by
  have hχ := legendreSym.at_neg_one hp2
  rw [hχ, ZMod.χ₄_nat_eq_if_mod_four]
  have hp_odd : p % 2 = 1 := (Nat.Prime.eq_two_or_odd Fact.out).resolve_left hp2
  have hmod : p % 4 = 1 ∨ p % 4 = 3 := by omega
  rcases hmod with h1 | h3
  · have hne : p % 2 ≠ 0 := by omega
    have heven : Even (p / 2) := ⟨p / 4, by omega⟩
    simp [hne, h1, Even.neg_one_pow heven]
  · have hne : p % 2 ≠ 0 := by omega
    have hodd : Odd (p / 2) := ⟨p / 4, by omega⟩
    simp [hne, h3, Odd.neg_one_pow hodd]

end BasicAndEuler

section QuadraticReciprocity

variable {p q : ℕ} [Fact (Nat.Prime p)] [Fact (Nat.Prime q)]

/-- Law of quadratic reciprocity for distinct odd primes `p, q`:
`(p / q) * (q / p) = (-1) ^ (p / 2 * (q / 2))`. -/
theorem legendre_quadratic_reciprocity (hp : p ≠ 2) (hq : q ≠ 2) (hpq : p ≠ q) :
    legendreSym q p * legendreSym p q = (-1 : ℤ) ^ (p / 2 * (q / 2)) := by
  have hrec := legendreSym.quadratic_reciprocity' hp hq
  have hqp : (q : ZMod p) ≠ 0 := by
    intro hc
    have hdvd : p ∣ q := (ZMod.natCast_eq_zero_iff q p).mp hc
    exact hpq (((Nat.prime_dvd_prime_iff_eq Fact.out Fact.out).mp hdvd))
  have hsq : legendreSym p q * legendreSym p q = 1 := by
    rw [← legendreSym.mul, ← sq]
    exact legendre_sq_eq_one p (by simpa using hqp)
  calc
    legendreSym q p * legendreSym p q
        = ((-1 : ℤ) ^ (p / 2 * (q / 2)) * legendreSym p q) * legendreSym p q := by rw [hrec]
    _ = (-1 : ℤ) ^ (p / 2 * (q / 2)) * (legendreSym p q * legendreSym p q) := by ring
    _ = (-1 : ℤ) ^ (p / 2 * (q / 2)) := by rw [hsq, mul_one]

/-- Reciprocity corollary when `p ≡ 1 [MOD 4]`: `(p / q) = (q / p)`. -/
theorem legendre_reciprocity_mod4_one (hp : p ≠ 2) (hq : q ≠ 2) (hp4 : p % 4 = 1) :
    legendreSym q p = legendreSym p q := by
  rw [legendreSym.quadratic_reciprocity' hp hq]
  have heven : Even (p / 2 * (q / 2)) := by
    refine Even.mul_right ?_ (q / 2)
    exact ⟨p / 4, by omega⟩
  rw [Even.neg_one_pow heven, one_mul]

/-- Reciprocity corollary when `p ≡ 3 [MOD 4]` and `q ≡ 3 [MOD 4]`: `(p / q) = -(q / p)`. -/
theorem legendre_reciprocity_mod4_three (hp : p ≠ 2) (hq : q ≠ 2)
    (hp4 : p % 4 = 3) (hq4 : q % 4 = 3) :
    legendreSym q p = -legendreSym p q := by
  rw [legendreSym.quadratic_reciprocity' hp hq]
  have hodd : Odd (p / 2 * (q / 2)) :=
    Odd.mul ⟨p / 4, by omega⟩ ⟨q / 4, by omega⟩
  rw [Odd.neg_one_pow hodd, neg_one_mul]

end QuadraticReciprocity

end LegendreReciprocity
