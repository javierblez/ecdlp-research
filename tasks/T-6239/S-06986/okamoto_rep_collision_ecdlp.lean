import Mathlib.Tactic

/-- Two representations of one point give the collision relation
`(x1 - y1) • G1 = (y2 - x2) • G2`. -/
theorem okamoto_rep_collision_ecdlp {G : Type*} [AddCommGroup G]
    (G1 G2 Y : G) (x1 x2 y1 y2 : ℤ)
    (hx : Y = x1 • G1 + x2 • G2)
    (hy : Y = y1 • G1 + y2 • G2) :
    (x1 - y1) • G1 = (y2 - x2) • G2 := by
  have hrep : x1 • G1 + x2 • G2 = y1 • G1 + y2 • G2 := hx.symm.trans hy
  have hdiff : x1 • G1 - y1 • G1 = y2 • G2 - x2 • G2 := by
    calc
      x1 • G1 - y1 • G1
          = (x1 • G1 + x2 • G2) - (y1 • G1 + x2 • G2) := by abel
      _ = (y1 • G1 + y2 • G2) - (y1 • G1 + x2 • G2) := by rw [hrep]
      _ = y2 • G2 - x2 • G2 := by abel
  rw [sub_zsmul, sub_zsmul]
  simpa [sub_eq_add_neg] using hdiff
