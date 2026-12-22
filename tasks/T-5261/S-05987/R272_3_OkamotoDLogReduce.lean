import Mathlib.Tactic

namespace ECDLP.R272

/-- Okamoto representation-collision reduction to ECDLP:
    if `x1 • G1 + x2 • G2 = y1 • G1 + y2 • G2`, then `(x1 - y1) • G1 = (y2 - x2) • G2`. -/
theorem okamoto_rep_collision_dlog {G : Type*} [AddCommGroup G]
    (G1 G2 : G) (x1 x2 y1 y2 : ℤ)
    (hrep : x1 • G1 + x2 • G2 = y1 • G1 + y2 • G2) :
    (x1 - y1) • G1 = (y2 - x2) • G2 := by
  rw [sub_zsmul, sub_zsmul]
  have hsub : (x1 • G1 + x2 • G2) - (y1 • G1 + y2 • G2) = 0 := sub_eq_zero.mpr hrep
  have hre : (x1 • G1 + -(y1 • G1)) - (y2 • G2 + -(x2 • G2)) =
      (x1 • G1 + x2 • G2) - (y1 • G1 + y2 • G2) := by abel
  exact sub_eq_zero.mp (hre.trans hsub)

end ECDLP.R272
