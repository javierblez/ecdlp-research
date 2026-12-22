import Mathlib.Tactic

namespace ECDLP.R300

/-- KZG single-point evaluation opening equation `C - y • G1 = (tau - z) • W` over any `AddCommGroup`. -/
theorem kzg_group_open {G : Type*} [AddCommGroup G]
    (G1 C W : G) (f_tau y tau z q_tau : ℤ)
    (hC : C = f_tau • G1) (hW : W = q_tau • G1)
    (hf : f_tau - y = (tau - z) * q_tau) :
    C - y • G1 = (tau - z) • W := by
  subst hC hW
  rw [← mul_zsmul, ← hf, sub_zsmul]
  abel

end ECDLP.R300
