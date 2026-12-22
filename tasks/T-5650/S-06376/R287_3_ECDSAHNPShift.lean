import Mathlib.Tactic

namespace ECDLP.R287

/-- Known-MSB ECDSA Hidden Number Problem (HNP) lattice shift `s * l = (h - s * B * m) + r * d`. -/
theorem ecdsa_hnp_shift {R : Type*} [CommRing R]
    (s k h r d B m l : R)
    (hk : k = B * m + l)
    (hs : s * k = h + r * d) :
    s * l = (h - s * B * m) + r * d := by
  linear_combination hs - s * hk

end ECDLP.R287
