import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

namespace B05E_1

/-- Exact 2-of-n Shamir Lagrange reconstruction at `0` in cleared-denominator form:
    for `f(x) = s + c1 * x`, `(x2 - x1) * s = x2 * f(x1) - x1 * f(x2)`. -/
theorem shamir_2ofn_lagrange {R : Type*} [CommRing R] (s c1 x1 x2 : R) :
    (x2 - x1) * s = x2 * (s + c1 * x1) - x1 * (s + c1 * x2) := by
  ring

/-- Exact 3-of-n Shamir Lagrange reconstruction at `0` in Vandermonde-cleared form:
    for `f(x) = s + c1 * x + c2 * x^2`,
    `(x2 - x1)*(x3 - x1)*(x3 - x2) * s = x2*x3*(x3 - x2)*f(x1) - x1*x3*(x3 - x1)*f(x2) + x1*x2*(x2 - x1)*f(x3)`. -/
theorem shamir_3ofn_lagrange {R : Type*} [CommRing R] (s c1 c2 x1 x2 x3 : R) :
    let f : R → R := fun x => s + c1 * x + c2 * x ^ 2
    (x2 - x1) * (x3 - x1) * (x3 - x2) * s =
      x2 * x3 * (x3 - x2) * f x1 -
      x1 * x3 * (x3 - x1) * f x2 +
      x1 * x2 * (x2 - x1) * f x3 := by
  dsimp only
  ring

/-- Feldman Verifiable Secret Sharing (VSS) degree-2 check over any `AddCommGroup G`:
    if `C0 = s•P`, `C1 = c1•P`, `C2 = c2•P`, then share `y = s + c1*x + c2*x^2` satisfies
    `y•P = C0 + x•C1 + (x^2)•C2`. -/
theorem feldman_vss_verify {G : Type*} [AddCommGroup G]
    (P C0 C1 C2 : G) (s c1 c2 x : ℤ)
    (h0 : C0 = s • P) (h1 : C1 = c1 • P) (h2 : C2 = c2 • P) :
    (s + c1 * x + c2 * x ^ 2) • P = C0 + x • C1 + (x ^ 2) • C2 := by
  rw [h0, h1, h2, add_zsmul, add_zsmul, ← mul_zsmul, ← mul_zsmul]
  have hm1 : c1 * x = x * c1 := Int.mul_comm c1 x
  have hm2 : c2 * x ^ 2 = x ^ 2 * c2 := Int.mul_comm c2 (x ^ 2)
  rw [hm1, hm2]

end B05E_1
