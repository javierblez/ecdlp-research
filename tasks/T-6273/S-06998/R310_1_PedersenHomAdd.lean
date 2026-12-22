import Mathlib.Tactic

namespace ECDLP.R310

/-- Pedersen commitment additive and scalar homomorphisms. -/
theorem pedersen_hom_add {G : Type*} [AddCommGroup G]
    (G0 H0 C1 C2 : G) (v1 r1 v2 r2 u : ℤ)
    (h1 : C1 = v1 • G0 + r1 • H0) (h2 : C2 = v2 • G0 + r2 • H0) :
    (C1 + C2 = (v1 + v2) • G0 + (r1 + r2) • H0) ∧
    (u • C1 = (u * v1) • G0 + (u * r1) • H0) := by
  subst h1 h2
  constructor
  · rw [add_zsmul, add_zsmul]; abel
  · rw [smul_add, ← mul_zsmul, ← mul_zsmul]

end ECDLP.R310
