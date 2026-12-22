import Mathlib.Tactic

namespace ECDLP.R306

/-- Feldman Verifiable Secret Sharing (VSS) degree-2 commitment verification equation. -/
theorem feldman_vss_verify {G : Type*} [AddCommGroup G]
    (G0 C0 C1 C2 : G) (a0 a1 a2 i si : ℤ)
    (h0 : C0 = a0 • G0) (h1 : C1 = a1 • G0) (h2 : C2 = a2 • G0)
    (hsi : si = a0 + a1 * i + a2 * i ^ 2) :
    si • G0 = C0 + i • C1 + (i ^ 2) • C2 := by
  subst h0 h1 h2 hsi
  rw [← mul_zsmul, ← mul_zsmul, ← add_zsmul, ← add_zsmul]
  congr 1; ring

end ECDLP.R306
