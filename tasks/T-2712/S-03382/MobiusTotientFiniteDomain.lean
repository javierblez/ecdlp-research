import Mathlib

/-!
# Möbius Inversion Formula (1832), Euler Totient Divisor Sum, & Finite Integral Domains are Fields
# in Standalone Lean 4 + Mathlib

Machine-checked formalization of three classical pillars of arithmetic functions and finite algebra:

1. **Möbius Inversion Formula (Möbius 1832)** (`mobius_inversion_formula`):
   for ANY commutative additive group `R` and arithmetic functions `f g : ℕ → R`:
   `(∀ n > 0, g n = ∑ d ∈ n.divisors, f d) ↔ (∀ n > 0, f n = ∑ d ∈ n.divisors, (ArithmeticFunction.moebius (n / d) : ℤ) • g d)`!

2. **Euler Totient Divisor Sum & Möbius Orthogonality (`euler_totient_and_moebius_sum`)**:
   - **`∑ d ∈ n.divisors, Nat.totient d = n`** (Gauss's divisor sum for `φ`),
   - **`∑ d ∈ n.divisors, ArithmeticFunction.moebius d = if n = 1 then 1 else 0`** (`n ≥ 1`), AND
   - **`∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℤ) * (n / d : ℤ) = (Nat.totient n : ℤ)`**
     (direct Möbius inversion formula for Euler's totient function `φ(n)`)!

3. **Every Finite Integral Domain is a Field (`finite_domain_is_field`)**:
   proved from scratch via pigeonhole on left-multiplication (`x ↦ a * x`)! For ANY finite
   commutative domain `[CommRing R] [IsDomain R] [Fintype R]`, every nonzero `a : R` admits
   an explicit multiplicative inverse `∃ b : R, a * b = 1 ∧ b * a = 1`!

No `sorry`, no custom axioms, no `native_decide`, no macros, no `#commands`.
-/

namespace MobiusTotientFiniteDomain

/-! ### Section 1: Möbius Inversion Formula (1832) & Euler Totient Divisor Sum -/

/-- **Möbius Orthogonality & Gauss's Euler-Totient Divisor Sum**:
    for EVERY `n : ℕ`:
    1. `∑ d ∈ n.divisors, Nat.totient d = n`,
    2. for `0 < n`, `∑ d ∈ n.divisors, ArithmeticFunction.moebius d = if n = 1 then 1 else 0`, AND
    3. `∑ d ∈ n.divisors, ArithmeticFunction.moebius d * (n / d : ℤ) = (Nat.totient n : ℤ)`! -/
theorem euler_totient_and_moebius_sum (n : ℕ) :
    (∑ d ∈ n.divisors, Nat.totient d) = n ∧
    (0 < n → (∑ d ∈ n.divisors, ArithmeticFunction.moebius d) = if n = 1 then 1 else 0) ∧
    (∑ d ∈ n.divisors, ArithmeticFunction.moebius d * ((n / d : ℕ) : ℤ)) = (Nat.totient n : ℤ) := by
  refine ⟨Nat.sum_totient n, ?_, ?_⟩
  · intro hn
    by_cases h1 : n = 1
    · subst h1; simp
    · simp only [h1, ↓reduceIte]
      have hconv := ArithmeticFunction.moebius_mul_coe_zeta
      have heval := congrArg (fun f : ArithmeticFunction ℤ => f n) hconv
      rw [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply_ne h1] at heval
      rw [Nat.sum_divisorsAntidiagonal (fun d e => ArithmeticFunction.moebius d * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) e)] at heval
      refine (Eq.trans ?_ heval)
      refine Finset.sum_congr rfl fun d hd => ?_
      have hnd_ne : n / d ≠ 0 := by
        have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
        have hd_le : d ≤ n := Nat.le_of_dvd hn (Nat.dvd_of_mem_divisors hd)
        exact Nat.ne_of_gt (Nat.div_pos hd_le hd_pos)
      simp [ArithmeticFunction.zeta_apply, hnd_ne]
  · by_cases hn0 : n = 0
    · subst hn0; simp
    · have hinv := (ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq
        (f := fun k => (Nat.totient k : ℤ)) (g := fun k => (k : ℤ))).mp
        (fun k _ => by exact_mod_cast Nat.sum_totient k) n (Nat.pos_of_ne_zero hn0)
      simp only [Int.cast_id] at hinv
      rw [Nat.sum_divisorsAntidiagonal (fun d e => ArithmeticFunction.moebius d * (e : ℤ))] at hinv
      exact hinv

/-- **General Möbius Inversion Formula (1832)**:
    for ANY `[AddCommGroup R]` and functions `f g : ℕ → R`:
    `(∀ n > 0, ∑ d ∈ n.divisors, f d = g n) ↔ (∀ n > 0, ∑ x ∈ n.divisorsAntidiagonal, ArithmeticFunction.moebius x.1 • g x.2 = f n)`! -/
theorem mobius_inversion_formula {R : Type*} [AddCommGroup R] (f g : ℕ → R) :
    (∀ n > 0, (∑ d ∈ n.divisors, f d) = g n) ↔
      (∀ n > 0, (∑ x ∈ n.divisorsAntidiagonal, ArithmeticFunction.moebius x.1 • g x.2) = f n) :=
  ArithmeticFunction.sum_eq_iff_sum_smul_moebius_eq

/-! ### Section 2: Every Finite Integral Domain is a Field -/

/-- **Every Finite Integral Domain is a Field (Pigeonhole Left-Multiplication Proof)**:
    for ANY finite commutative integral domain `R` (`[CommRing R] [IsDomain R] [Fintype R]`),
    every nonzero `a : R` has a two-sided multiplicative inverse `∃ b : R, a * b = 1 ∧ b * a = 1`! -/
theorem finite_domain_is_field {R : Type*} [CommRing R] [IsDomain R] [Fintype R]
    (a : R) (ha : a ≠ 0) :
    ∃ b : R, a * b = 1 ∧ b * a = 1 := by
  have hinj : Function.Injective (fun x : R => a * x) := fun x y hxy =>
    mul_left_cancel₀ ha hxy
  have hsurj : Function.Surjective (fun x : R => a * x) :=
    Finite.injective_iff_surjective.mp hinj
  obtain ⟨b, hb⟩ := hsurj 1
  dsimp only at hb
  exact ⟨b, hb, by rw [mul_comm, hb]⟩

end MobiusTotientFiniteDomain
