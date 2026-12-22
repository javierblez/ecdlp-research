import Mathlib.Tactic

namespace ECDLP.R266

/-- Pedersen commitment binding reduction to ECDLP:
    if `m1 • P + r1 • H = m2 • P + r2 • H`, then `(m1 - m2) • P = (r2 - r1) • H`. -/
theorem pedersen_bind_dlog {G : Type*} [AddCommGroup G]
    (P H : G) (m1 r1 m2 r2 : ℤ)
    (hcoll : m1 • P + r1 • H = m2 • P + r2 • H) :
    (m1 - m2) • P = (r2 - r1) • H := by
  rw [sub_zsmul, sub_zsmul]
  have hsub : (m1 • P + r1 • H) - (m2 • P + r2 • H) = 0 := sub_eq_zero.mpr hcoll
  have hre : (m1 • P + -(m2 • P)) - (r2 • H + -(r1 • H)) =
      (m1 • P + r1 • H) - (m2 • P + r2 • H) := by abel
  exact sub_eq_zero.mp (hre.trans hsub)

end ECDLP.R266
