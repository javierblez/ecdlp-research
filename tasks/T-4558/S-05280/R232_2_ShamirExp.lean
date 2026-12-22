import Mathlib.Tactic

namespace ShamirLagrangeExp

theorem shamir_3of3_exp_lagrange {G : Type*} [AddCommGroup G]
    (s a1 a2 : ℤ) (G0 : G) :
    (3 : ℤ) • ((s + a1 + a2) • G0) - (3 : ℤ) • ((s + 2 * a1 + 4 * a2) • G0) +
    (s + 3 * a1 + 9 * a2) • G0 = s • G0 := by
  rw [← mul_zsmul, ← mul_zsmul, sub_eq_add_neg, ← neg_zsmul, ← add_zsmul, ← add_zsmul]
  congr 1
  ring

end ShamirLagrangeExp
