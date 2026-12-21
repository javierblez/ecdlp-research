import Mathlib.Algebra.Group.Basic

/-!
# R164_j0.2: Miller-Loop Squaring-Accumulation Final-Exponentiation Commutation
Proves over any `CommMonoid M` that `(f ^ 2 * l) ^ e = (f ^ e) ^ 2 * (l ^ e)`,
establishing that final exponentiation commutes with each Miller doubling step.
-/

theorem miller_doubling_final_exp {M : Type*} [CommMonoid M] (f l : M) (e : ℕ) :
    (f ^ 2 * l) ^ e = (f ^ e) ^ 2 * (l ^ e) := by
  rw [mul_pow, ← pow_mul, Nat.mul_comm 2 e, pow_mul]
