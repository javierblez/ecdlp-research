import Mathlib.Tactic

namespace ECDLP.R310

/-- Pedersen commitment binding-to-ECDLP reduction: distinct openings yield `(v1 - v2)•G0 = (r2 - r1)•H0`. -/
theorem pedersen_binding_ecdlp {G : Type*} [AddCommGroup G]
    (G0 H0 : G) (v1 r1 v2 r2 : ℤ)
    (h : v1 • G0 + r1 • H0 = v2 • G0 + r2 • H0) :
    (v1 - v2) • G0 = (r2 - r1) • H0 := by
  have hsub : (v1 • G0 + r1 • H0) - (v2 • G0 + r1 • H0) = (v2 • G0 + r2 • H0) - (v2 • G0 + r1 • H0) := by
    rw [h]
  calc (v1 - v2) • G0 = (v1 • G0 + r1 • H0) - (v2 • G0 + r1 • H0) := by rw [sub_zsmul]; abel
    _ = (v2 • G0 + r2 • H0) - (v2 • G0 + r1 • H0) := hsub
    _ = (r2 - r1) • H0 := by rw [sub_zsmul]; abel

end ECDLP.R310
