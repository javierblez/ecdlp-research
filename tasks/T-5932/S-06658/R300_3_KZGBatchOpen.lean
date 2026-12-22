import Mathlib.Tactic

namespace ECDLP.R300

/-- KZG random-linear-combination multi-polynomial batch opening equation. -/
theorem kzg_batch_open {G : Type*} [AddCommGroup G]
    (G1 C1 C2 W1 W2 : G) (y1 y2 tau z gam : ℤ)
    (h1 : C1 - y1 • G1 = (tau - z) • W1)
    (h2 : C2 - y2 • G1 = (tau - z) • W2) :
    (C1 + gam • C2) - (y1 + gam * y2) • G1 = (tau - z) • (W1 + gam • W2) := by
  rw [smul_add, ← h1, ← mul_zsmul, mul_comm (tau - z) gam, mul_zsmul, ← h2,
      add_zsmul, smul_sub, ← mul_zsmul]
  abel

end ECDLP.R300
