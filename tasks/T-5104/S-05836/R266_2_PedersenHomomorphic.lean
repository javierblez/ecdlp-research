import Mathlib.Tactic

namespace ECDLP.R266

/-- Pedersen commitment additive & scalar homomorphism:
    `C(m1, r1) + C(m2, r2) = C(m1 + m2, r1 + r2)` and `a • C(m1, r1) = C(a*m1, a*r1)`. -/
theorem pedersen_homomorphic {G : Type*} [AddCommGroup G]
    (P H : G) (m1 r1 m2 r2 a : ℤ) :
    ((m1 • P + r1 • H) + (m2 • P + r2 • H) = (m1 + m2) • P + (r1 + r2) • H) ∧
    (a • (m1 • P + r1 • H) = (a * m1) • P + (a * r1) • H) := by
  refine ⟨?_, ?_⟩
  · rw [add_zsmul, add_zsmul]; abel
  · rw [smul_add, mul_zsmul, mul_zsmul]

end ECDLP.R266
