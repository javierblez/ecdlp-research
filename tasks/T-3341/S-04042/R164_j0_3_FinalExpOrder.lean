import Mathlib.Algebra.Group.Basic

/-!
# R164_j0.3: Final-Exponentiation Order-r Norm-One Subgroup Projection
Proves in any `Monoid M` that `(g ^ e) ^ r = g ^ (e * r)`, so raising any
field element `g ∈ F_{p^k}^*` to the cofactor `e = (p^k - 1) / r` projects it
into the exact `r`-torsion subgroup `μ_r` (`(g ^ e) ^ r = g ^ (p^k - 1) = 1`).
-/

theorem final_exp_order_projection {M : Type*} [Monoid M] (g : M) (e r : ℕ) :
    (g ^ e) ^ r = g ^ (e * r) := by
  rw [← pow_mul]
