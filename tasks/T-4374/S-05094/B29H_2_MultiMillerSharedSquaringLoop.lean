import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace B29H_2

open Finset

def singleMiller {M : Type*} [CommMonoid M] (ld la : ℕ → M) : M → ℕ → List Bool → M
  | acc, _, [] => acc
  | acc, k, b :: bs =>
      let acc' := acc ^ 2 * ld k * (if b then la k else 1)
      singleMiller ld la acc' (k + 1) bs

/-- Shared-squaring multi-Miller loop computing `∏_{i ∈ S} f_{u, Q_i}(P_i)` with ONE squaring per bit! -/
def multiMiller {ι M : Type*} [CommMonoid M] (S : Finset ι) (ld la : ℕ → ι → M) :
    M → ℕ → List Bool → M
  | acc, _, [] => acc
  | acc, k, b :: bs =>
      let acc' := acc ^ 2 * (∏ i ∈ S, ld k i) * (if b then ∏ i ∈ S, la k i else 1)
      multiMiller S ld la acc' (k + 1) bs

/-- Arbitrary-`Finset` Shared-Squaring Multi-Miller-Loop Invariant Theorem (used in `blst`, `gnark`,
    `arkworks`, Groth16 & KZG batch verifiers) over ANY `CommMonoid M` and `bits : List Bool`. -/
theorem multi_miller_shared_squaring_invariant {ι M : Type*} [CommMonoid M]
    (S : Finset ι) (ld la : ℕ → ι → M) (a : ι → M) (step : ℕ) (bits : List Bool) :
    (multiMiller S ld la (∏ i ∈ S, a i) step bits =
      ∏ i ∈ S, singleMiller (fun k => ld k i) (fun k => la k i) (a i) step bits) ∧
    (multiMiller S ld la 1 0 bits =
      ∏ i ∈ S, singleMiller (fun k => ld k i) (fun k => la k i) 1 0 bits) := by
  have hinv : ∀ (L : List Bool) (k : ℕ) (f : ι → M),
      multiMiller S ld la (∏ i ∈ S, f i) k L =
        ∏ i ∈ S, singleMiller (fun t => ld t i) (fun t => la t i) (f i) k L := by
    intro L
    induction L with
    | nil =>
      intro k f; simp [multiMiller, singleMiller]
    | cons b bs ih =>
      intro k f
      simp only [multiMiller, singleMiller]
      have hstep : (∏ i ∈ S, f i) ^ 2 * (∏ i ∈ S, ld k i) * (if b then ∏ i ∈ S, la k i else 1) =
          ∏ i ∈ S, (f i ^ 2 * ld k i * (if b then la k i else 1)) := by
        cases b
        · simp only [Bool.false_eq_true, ↓reduceIte, mul_one]
          rw [← prod_pow, ← prod_mul_distrib]
        · simp only [↓reduceIte]
          rw [← prod_pow, ← prod_mul_distrib, ← prod_mul_distrib]
      rw [hstep]
      exact ih (k + 1) (fun i => f i ^ 2 * ld k i * (if b then la k i else 1))
  refine ⟨hinv bits step a, ?_⟩
  simpa [prod_const_one] using hinv bits 0 (fun _ => 1)

end B29H_2
