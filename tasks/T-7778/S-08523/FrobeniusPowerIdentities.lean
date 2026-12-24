import Mathlib.Algebra.CharP.Frobenius
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.ZMod.Basic

/-!
# Prime-Characteristic Frobenius Power Identities over Commutative Rings and `ZMod p`

This standalone Lean 4 + Mathlib module proves:
1. Single-step Frobenius sum and difference identities `(x + y)^p = x^p + y^p` and
   `(x - y)^p = x^p - y^p` over any commutative ring `R` of prime characteristic `p`
   (using Mathlib's `add_pow_char` and `sub_pow_char`).
2. Iterated Frobenius sum, difference, product, and finite-sum identities
   `(x ± y)^(p^n) = x^(p^n) ± y^(p^n)` and `(∑ i ∈ s, f i)^(p^n) = ∑ i ∈ s, (f i)^(p^n)`
   for every `n : ℕ` (using Mathlib's `add_pow_char_pow` and `sub_pow_char_pow`).
3. Explicit `p.Prime` (non-`Fact`) wrapper theorems and the `n`-fold Frobenius ring
   endomorphism `(x ↦ x^(p^n))`.
4. Specializations to `ZMod p`, including `(x ± y)^p = x^p ± y^p`,
   `(x ± y)^(p^n) = x^(p^n) ± y^(p^n)`, and the iterated Fermat identity `x^(p^n) = x`.
-/

namespace FrobeniusPowerIdentities

section CommRingFrobenius

variable {R : Type*} [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p]

/-- Single-step Frobenius sum identity `(x + y)^p = x^p + y^p` in prime characteristic `p`. -/
theorem commRing_add_pow_prime (x y : R) :
    (x + y) ^ p = x ^ p + y ^ p :=
  add_pow_char x y p

/-- Single-step Frobenius difference identity `(x - y)^p = x^p - y^p` in prime characteristic `p`. -/
theorem commRing_sub_pow_prime (x y : R) :
    (x - y) ^ p = x ^ p - y ^ p :=
  sub_pow_char x y

/-- Iterated Frobenius sum identity `(x + y)^(p^n) = x^(p^n) + y^(p^n)` for all `n : ℕ`. -/
theorem commRing_add_pow_prime_pow (n : ℕ) (x y : R) :
    (x + y) ^ (p ^ n) = x ^ (p ^ n) + y ^ (p ^ n) :=
  add_pow_char_pow x y p n

/-- Iterated Frobenius difference identity `(x - y)^(p^n) = x^(p^n) - y^(p^n)` for all `n : ℕ`. -/
theorem commRing_sub_pow_prime_pow (n : ℕ) (x y : R) :
    (x - y) ^ (p ^ n) = x ^ (p ^ n) - y ^ (p ^ n) :=
  sub_pow_char_pow x y n

/-- Iterated Frobenius negation identity `(-x)^(p^n) = -(x^(p^n))` in prime characteristic `p`. -/
theorem commRing_neg_pow_prime_pow (n : ℕ) (x : R) :
    (-x) ^ (p ^ n) = -(x ^ (p ^ n)) := by
  have h := commRing_sub_pow_prime_pow (R := R) p n 0 x
  have hzero : (0 : R) ^ (p ^ n) = 0 := zero_pow (pow_ne_zero n (Fact.out : p.Prime).ne_zero)
  simpa [hzero] using h

/-- Iterated Frobenius distributes over any finite sum in a commutative ring of characteristic `p`. -/
theorem commRing_sum_pow_prime_pow {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → R) (n : ℕ) :
    (∑ i ∈ s, f i) ^ (p ^ n) = ∑ i ∈ s, (f i) ^ (p ^ n) := by
  induction s using Finset.induction_on with
  | empty =>
    simp [zero_pow (pow_ne_zero n (Fact.out : p.Prime).ne_zero)]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, commRing_add_pow_prime_pow (R := R) p n, ih, Finset.sum_insert ha]

/-- Explicit ring endomorphism `x ↦ x^(p^n)` on a commutative ring of prime characteristic `p`. -/
def frobeniusPowHom (n : ℕ) : R →+* R where
  toFun := fun x => x ^ (p ^ n)
  map_one' := one_pow (p ^ n)
  map_mul' := fun x y => mul_pow x y (p ^ n)
  map_zero' := zero_pow (pow_ne_zero n (Fact.out : p.Prime).ne_zero)
  map_add' := fun x y => commRing_add_pow_prime_pow (R := R) p n x y

@[simp]
theorem frobeniusPowHom_apply (n : ℕ) (x : R) :
    frobeniusPowHom (R := R) p n x = x ^ (p ^ n) := rfl

/-- Evaluating the `n`-fold Frobenius endomorphism matches `iterateFrobenius`. -/
theorem frobeniusPowHom_eq_iterateFrobenius (n : ℕ) (x : R) :
    frobeniusPowHom (R := R) p n x = iterateFrobenius R p n x := by
  simp [frobeniusPowHom_apply, iterateFrobenius_def]

end CommRingFrobenius

section ExplicitPrimeWrappers

/-- Explicit `Nat.Prime p` wrapper bundling the single-step and iterated Frobenius identities. -/
theorem prime_char_frobenius_identities {R : Type*} [CommRing R] {p : ℕ}
    (hp : p.Prime) [CharP R p] (n : ℕ) (x y : R) :
    (x + y) ^ p = x ^ p + y ^ p ∧
    (x - y) ^ p = x ^ p - y ^ p ∧
    (x + y) ^ (p ^ n) = x ^ (p ^ n) + y ^ (p ^ n) ∧
    (x - y) ^ (p ^ n) = x ^ (p ^ n) - y ^ (p ^ n) := by
  have : Fact p.Prime := ⟨hp⟩
  exact ⟨commRing_add_pow_prime p x y,
         commRing_sub_pow_prime p x y,
         commRing_add_pow_prime_pow p n x y,
         commRing_sub_pow_prime_pow p n x y⟩

end ExplicitPrimeWrappers

section ZModSpecializations

variable {p : ℕ} [Fact p.Prime]

/-- `ZMod p` single-step Frobenius sum identity `(x + y)^p = x^p + y^p`. -/
theorem zmod_add_pow_prime (x y : ZMod p) :
    (x + y) ^ p = x ^ p + y ^ p :=
  commRing_add_pow_prime p x y

/-- `ZMod p` single-step Frobenius difference identity `(x - y)^p = x^p - y^p`. -/
theorem zmod_sub_pow_prime (x y : ZMod p) :
    (x - y) ^ p = x ^ p - y ^ p :=
  commRing_sub_pow_prime p x y

/-- `ZMod p` iterated Frobenius sum identity `(x + y)^(p^n) = x^(p^n) + y^(p^n)`. -/
theorem zmod_add_pow_prime_pow (n : ℕ) (x y : ZMod p) :
    (x + y) ^ (p ^ n) = x ^ (p ^ n) + y ^ (p ^ n) :=
  commRing_add_pow_prime_pow p n x y

/-- `ZMod p` iterated Frobenius difference identity `(x - y)^(p^n) = x^(p^n) - y^(p^n)`. -/
theorem zmod_sub_pow_prime_pow (n : ℕ) (x y : ZMod p) :
    (x - y) ^ (p ^ n) = x ^ (p ^ n) - y ^ (p ^ n) :=
  commRing_sub_pow_prime_pow p n x y

/-- Iterated Fermat identity in `ZMod p`: `x^(p^n) = x` for every `n : ℕ`. -/
theorem zmod_pow_prime_pow_eq_self (n : ℕ) (x : ZMod p) :
    x ^ (p ^ n) = x := by
  induction n with
  | zero =>
    simp
  | succ k ih =>
    rw [pow_succ, pow_mul, ih, ZMod.pow_card]

/-- Combined `ZMod p` summary: single-step, iterated sum/difference, and Fermat fixed-point laws. -/
theorem zmod_frobenius_complete (n : ℕ) (x y : ZMod p) :
    (x + y) ^ p = x ^ p + y ^ p ∧
    (x - y) ^ p = x ^ p - y ^ p ∧
    (x + y) ^ (p ^ n) = x ^ (p ^ n) + y ^ (p ^ n) ∧
    (x - y) ^ (p ^ n) = x ^ (p ^ n) - y ^ (p ^ n) ∧
    x ^ (p ^ n) = x :=
  ⟨zmod_add_pow_prime x y,
   zmod_sub_pow_prime x y,
   zmod_add_pow_prime_pow n x y,
   zmod_sub_pow_prime_pow n x y,
   zmod_pow_prime_pow_eq_self n x⟩

end ZModSpecializations

end FrobeniusPowerIdentities
