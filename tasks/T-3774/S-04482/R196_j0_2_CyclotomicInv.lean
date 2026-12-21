import Mathlib.Algebra.Group.Defs
import Mathlib.Tactic.Ring

namespace R196_j0_2

/-- Cyclotomic Phi_12 factorization of p^6 + 1:
    p^6 + 1 = (p^2 + 1) * (p^4 - p^2 + 1). -/
theorem phi12_factor_p6_add_one (p : ℤ) :
    p ^ 6 + 1 = (p ^ 2 + 1) * (p ^ 4 - p ^ 2 + 1) := by
  ring

/-- Frobenius p^6-th power acts as group inversion on the cyclotomic subgroup
    G_Phi6(Fp12): if f^(p^6) * f = 1 in a CommGroup, then f^(p^6) = f⁻¹. -/
theorem cyclotomic_frobenius_inv {G : Type*} [CommGroup G] (f : G) (q : ℕ)
    (hcyc : f ^ q * f = 1) : f ^ q = f⁻¹ :=
  eq_inv_of_mul_eq_one_left hcyc

end R196_j0_2
