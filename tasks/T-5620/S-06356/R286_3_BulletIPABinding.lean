import Mathlib.Tactic

namespace ECDLP.R286

/-- Pedersen commitment binding reduction to ECDLP: two distinct openings yield `(a1 - a1') • G1 = (a2' - a2) • G2`. -/
theorem bullet_pedersen_binding {G : Type*} [AddCommGroup G]
    (G1 G2 : G) (a1 a2 a1' a2' : ℤ)
    (h : a1 • G1 + a2 • G2 = a1' • G1 + a2' • G2) :
    (a1 - a1') • G1 = (a2' - a2) • G2 := by
  rw [sub_zsmul, sub_zsmul]
  apply sub_eq_zero.mp
  calc a1 • G1 + -(a1' • G1) - (a2' • G2 + -(a2 • G2))
      = (a1 • G1 + a2 • G2) - (a1' • G1 + a2' • G2) := by abel
    _ = 0 := sub_eq_zero.mpr h

end ECDLP.R286
