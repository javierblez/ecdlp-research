import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

/-!
# T-3369: MOV/Tate Pairing Embedding-Degree Cyclotomic Divisibility & Bilinear Transfer
Formalizes:
1. `bilinear_ecdlp_transfer`: if `g = ePQ` and `e_ab = g ^ (a * b)`, then
   `(g ^ a) ^ b = e_ab` and `(g ^ b) ^ a = e_ab` in any `Monoid M`.
2. `cyclotomic_factor_k2`, `cyclotomic_factor_k6`, `cyclotomic_factor_k12`:
   exact algebraic cyclotomic factorizations of `p^k - 1` for `k ∈ {2, 6, 12}` over any `CommRing R`.
3. `final_exp_subgroup_order`: `(u ^ e) ^ r = u ^ (e * r)` in any `Monoid M`.
-/

theorem bilinear_ecdlp_transfer {M : Type*} [Monoid M] (g : M) (a b : ℕ) :
    (g ^ a) ^ b = g ^ (a * b) ∧ (g ^ b) ^ a = g ^ (a * b) := by
  constructor
  · rw [← pow_mul]
  · rw [← pow_mul, Nat.mul_comm]

theorem cyclotomic_factor_k2 {R : Type*} [CommRing R] (p : R) :
    p ^ 2 - 1 = (p - 1) * (p + 1) := by
  ring

theorem cyclotomic_factor_k6 {R : Type*} [CommRing R] (p : R) :
    p ^ 6 - 1 = (p - 1) * (p + 1) * (p ^ 2 + p + 1) * (p ^ 2 - p + 1) := by
  ring

theorem cyclotomic_factor_k12 {R : Type*} [CommRing R] (p : R) :
    p ^ 12 - 1 = (p ^ 6 - 1) * (p ^ 2 + 1) * (p ^ 4 - p ^ 2 + 1) := by
  ring

theorem final_exp_subgroup_order {M : Type*} [Monoid M] (u : M) (e r : ℕ) :
    (u ^ e) ^ r = u ^ (e * r) := by
  rw [← pow_mul]
