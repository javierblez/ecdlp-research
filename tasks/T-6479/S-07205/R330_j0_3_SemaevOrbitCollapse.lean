import Mathlib.Tactic

namespace ECDLP.R330J0

/-- `G_6` endomorphism orbit closure on 4-point Semaev relations `P1 + P2 + P3 + P4 = 0`. -/
theorem j0_semaev_orbit_closure {G : Type*} [AddCommGroup G] (φ : G →+ G) (P1 P2 P3 P4 : G)
    (h : P1 + P2 + P3 + P4 = 0) : φ P1 + φ P2 + φ P3 + φ P4 = 0 := by
  rw [← map_add, ← map_add, ← map_add, h, map_zero]

end ECDLP.R330J0
