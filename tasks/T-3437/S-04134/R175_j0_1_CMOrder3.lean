import Mathlib.Algebra.Group.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

namespace R175_j0_1

/-- On a j=0 elliptic curve, the CM endomorphism phi acting as multiplication by lambda
    with lambda^2 + lambda + 1 ≡ 0 (mod n) satisfies phi(phi(P)) + phi(P) + P = 0,
    hence phi^3(P) = P (order-3 automorphism). -/
theorem j0_cm_order_three {G : Type*} [AddCommGroup G] (P : G) (lam : ℤ)
    (hchar : (lam ^ 2 + lam + 1) • P = 0) :
    (lam ^ 3) • P = P := by
  have hdiff : (lam ^ 3 - 1) • P = 0 := by
    have h1 : (lam ^ 3 - 1) • P = (lam - 1) • ((lam ^ 2 + lam + 1) • P) := by
      rw [← mul_zsmul]
      congr 1
      ring
    rw [h1, hchar, zsmul_zero]
  calc (lam ^ 3) • P = (lam ^ 3 - 1) • P + P := by
        rw [sub_zsmul, one_zsmul]; abel
    _ = 0 + P := by rw [hdiff]
    _ = P := zero_add P

end R175_j0_1
