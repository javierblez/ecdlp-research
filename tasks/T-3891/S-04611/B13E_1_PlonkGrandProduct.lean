import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Range
import Mathlib.Tactic.Ring

namespace B13E_1

open Finset

/-- Plonk (Gabizon-Williamson-Ciobotaru 2019) grand-product permutation accumulator telescoping
    theorem over ANY `CommRing R`: if `Z 0 = 1` and `Z (k + 1) * den k = Z k * num k` for all
    `k < n`, then `Z n * ∏_{i < n} den i = ∏_{i < n} num i`. -/
theorem plonk_grand_product_telescope {R : Type*} [CommRing R] (Z num den : ℕ → R)
    (h0 : Z 0 = 1) :
    ∀ n : ℕ, (∀ k < n, Z (k + 1) * den k = Z k * num k) →
      Z n * (∏ i ∈ range n, den i) = ∏ i ∈ range n, num i
  | 0, _ => by simp [h0]
  | n + 1, hstep => by
    have ih := plonk_grand_product_telescope Z num den h0 n
      (fun k hk => hstep k (Nat.lt_succ_of_lt hk))
    have hlast := hstep n (Nat.lt_succ_self n)
    rw [Finset.prod_range_succ, Finset.prod_range_succ]
    calc Z (n + 1) * ((∏ i ∈ range n, den i) * den n)
        = (Z (n + 1) * den n) * (∏ i ∈ range n, den i) := by ring
      _ = (Z n * num n) * (∏ i ∈ range n, den i) := by rw [hlast]
      _ = (Z n * (∏ i ∈ range n, den i)) * num n := by ring
      _ = (∏ i ∈ range n, num i) * num n := by rw [ih]

/-- Cyclic boundary soundness: closing the Plonk accumulator with `Z n = 1` forces exact
    grand-product equality `∏_{i < n} num i = ∏_{i < n} den i` (certifying wire copy constraints). -/
theorem plonk_permutation_closure {R : Type*} [CommRing R] (Z num den : ℕ → R) (n : ℕ)
    (h0 : Z 0 = 1) (hn : Z n = 1)
    (hstep : ∀ k < n, Z (k + 1) * den k = Z k * num k) :
    ∏ i ∈ range n, num i = ∏ i ∈ range n, den i := by
  have h := plonk_grand_product_telescope Z num den h0 n hstep
  rw [hn, one_mul] at h
  exact h.symm

end B13E_1
