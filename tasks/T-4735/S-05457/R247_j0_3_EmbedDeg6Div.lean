import Mathlib.Tactic

namespace ECDLP.R247J0

/-- Embedding-degree-6 divisibility criterion for j=0 pairing-friendly curves (e.g., BW6-761):
    if `r` divides `#E(F_p) = p + 1 - t` (`p + 1 - t = c * r`) and `r` divides `Phi_6(t - 1) = t^2 - 3*t + 3`
    (`t^2 - 3*t + 3 = d * r`), then `r` divides `Phi_6(p) = p^2 - p + 1`. -/
theorem j0_embed_deg6_div {R : Type*} [CommRing R]
    (p t r c d : R)
    (hord : p + 1 - t = c * r)
    (hphi : t ^ 2 - 3 * t + 3 = d * r) :
    p ^ 2 - p + 1 = (c * (p + t - 2) + d) * r := by
  linear_combination (p + t - 2) * hord + hphi

end ECDLP.R247J0
