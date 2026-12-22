import Mathlib.Tactic

namespace KangarooTamePos

theorem kangaroo_tame_pos {G : Type*} [AddCommGroup G] (b dT : ℤ) (G0 : G) :
    (b + dT) • G0 = b • G0 + dT • G0 := by
  rw [add_zsmul]

end KangarooTamePos
