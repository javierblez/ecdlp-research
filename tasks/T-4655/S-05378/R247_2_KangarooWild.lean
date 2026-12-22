import Mathlib.Tactic

namespace KangarooWildPos

theorem kangaroo_wild_pos {G : Type*} [AddCommGroup G] (x dW : ℤ) (G0 : G) :
    x • G0 + dW • G0 = (x + dW) • G0 := by
  rw [add_zsmul]

end KangarooWildPos
