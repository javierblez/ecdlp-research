import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

namespace B15G_1

/-- Computational Diffie-Hellman (CDH) worst-case to average-case random self-reducibility over
    ANY `AddCommGroup G`: blinding `(A, B) ↦ (r•A + u•P, s•B + v•P)` and subtracting known terms
    `(r*v)•A + (s*u)•B + (u*v)•P` from the oracle output `Z' = ((r*a + u)*(s*b + v))•P` recovers
    exact `(r*s) • ((a*b) • P)`. -/
theorem cdh_random_self_reduction {G : Type*} [AddCommGroup G]
    (P A B : G) (a b r s u v : ℤ)
    (hA : A = a • P) (hB : B = b • P) :
    r • A + u • P = (r * a + u) • P ∧
    s • B + v • P = (s * b + v) • P ∧
    ((r * a + u) * (s * b + v)) • P - (r * v) • A - (s * u) • B - (u * v) • P =
      (r * s) • ((a * b) • P) := by
  refine ⟨by rw [hA, ← mul_zsmul, ← add_zsmul], by rw [hB, ← mul_zsmul, ← add_zsmul], ?_⟩
  rw [hA, hB, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul]
  have hsub : ((r * a + u) * (s * b + v)) • P - (r * v * a) • P - (s * u * b) • P - (u * v) • P =
      ((r * a + u) * (s * b + v) - r * v * a - s * u * b - u * v) • P := by
    rw [sub_zsmul, sub_zsmul, sub_zsmul]; abel
  rw [hsub]
  congr 1
  ring

end B15G_1
