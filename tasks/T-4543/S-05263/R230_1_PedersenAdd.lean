import Mathlib.Tactic

namespace PedersenHomAdd

theorem pedersen_hom_add {G : Type*} [AddCommGroup G]
    (m1 r1 m2 r2 : ℤ) (G0 H0 : G) :
    (m1 • G0 + r1 • H0) + (m2 • G0 + r2 • H0) =
    (m1 + m2) • G0 + (r1 + r2) • H0 := by
  rw [add_zsmul, add_zsmul]
  abel

end PedersenHomAdd
