import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

namespace B37G_1

open Finset

def lucasU {R : Type*} [CommRing R] (t p : R) : ℕ → R
  | 0 => 0
  | 1 => 1
  | k + 2 => t * lucasU t p (k + 1) - p * lucasU t p k

def trSeq {R : Type*} [CommRing R] (t p : R) : ℕ → R
  | 0 => 2
  | 1 => t
  | k + 2 => t * trSeq t p (k + 1) - p * trSeq t p k

/-- Hasse-Weil Zeta Function Rational Generating-Function Telescoping Identities (Both Inverse
    `1/(1 - t*T + p*T^2)` and Logarithmic Derivative `(t - 2*p*T)/(1 - t*T + p*T^2)`) over ANY
    `CommRing R` and ALL `n : ℕ`. -/
theorem hasse_weil_zeta_generating_function_telescoping {R : Type*} [CommRing R] (t p T : R) :
    (∀ n : ℕ,
      (1 - t * T + p * T ^ 2) * ∑ k ∈ range (n + 1), lucasU t p (k + 1) * T ^ k =
      1 - lucasU t p (n + 2) * T ^ (n + 1) + p * lucasU t p (n + 1) * T ^ (n + 2)) ∧
    (∀ n : ℕ,
      (1 - t * T + p * T ^ 2) * ∑ k ∈ range (n + 1), trSeq t p (k + 1) * T ^ k =
      t - 2 * p * T - trSeq t p (n + 2) * T ^ (n + 1) + p * trSeq t p (n + 1) * T ^ (n + 2)) := by
  constructor
  · intro n
    induction n with
    | zero =>
      simp only [Nat.zero_add, range_one, sum_singleton, pow_zero, mul_one, lucasU]
      ring
    | succ m ih =>
      rw [sum_range_succ, mul_add, ih]
      have hrec : lucasU t p (m + 3) = t * lucasU t p (m + 2) - p * lucasU t p (m + 1) := rfl
      rw [hrec]; ring
  · intro n
    induction n with
    | zero =>
      simp only [Nat.zero_add, range_one, sum_singleton, pow_zero, mul_one, trSeq]
      ring
    | succ m ih =>
      rw [sum_range_succ, mul_add, ih]
      have hrec : trSeq t p (m + 3) = t * trSeq t p (m + 2) - p * trSeq t p (m + 1) := rfl
      rw [hrec]; ring

end B37G_1
