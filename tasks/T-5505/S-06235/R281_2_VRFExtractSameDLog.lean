import Mathlib.Tactic

namespace ECDLP.R281

/-- Special soundness of EC-VRF DLEQ: two transcripts extract the shared discrete log relation. -/
theorem vrf_dleq_extract {G : Type*} [AddCommGroup G]
    (P H Y Gam U V : G) (s1 s2 c1 c2 : ℤ)
    (h1 : s1 • P + c1 • Y = U) (h2 : s2 • P + c2 • Y = U)
    (h3 : s1 • H + c1 • Gam = V) (h4 : s2 • H + c2 • Gam = V) :
    (c1 - c2) • Y = (s2 - s1) • P ∧ (c1 - c2) • Gam = (s2 - s1) • H := by
  constructor
  · have h : s1 • P + c1 • Y = s2 • P + c2 • Y := h1.trans h2.symm
    rw [sub_zsmul, sub_zsmul]
    apply sub_eq_zero.mp
    calc c1 • Y + -(c2 • Y) - (s2 • P + -(s1 • P))
        = (s1 • P + c1 • Y) - (s2 • P + c2 • Y) := by abel
      _ = 0 := sub_eq_zero.mpr h
  · have h : s1 • H + c1 • Gam = s2 • H + c2 • Gam := h3.trans h4.symm
    rw [sub_zsmul, sub_zsmul]
    apply sub_eq_zero.mp
    calc c1 • Gam + -(c2 • Gam) - (s2 • H + -(s1 • H))
        = (s1 • H + c1 • Gam) - (s2 • H + c2 • Gam) := by abel
      _ = 0 := sub_eq_zero.mpr h

end ECDLP.R281
