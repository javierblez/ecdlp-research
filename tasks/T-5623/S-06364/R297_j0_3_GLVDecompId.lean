import Mathlib.Tactic

namespace ECDLP.R297J0

/-- Exact 2D GLV Babai scalar decomposition identity `k1 + k2 * lam = k - c1*(a1 + b1*lam) - c2*(a2 + b2*lam)`. -/
theorem j0_glv_decomp_id {R : Type*} [CommRing R]
    (k lam a1 b1 a2 b2 c1 c2 : R) :
    (k - c1 * a1 - c2 * a2) + (-c1 * b1 - c2 * b2) * lam =
      k - c1 * (a1 + b1 * lam) - c2 * (a2 + b2 * lam) := by
  ring

end ECDLP.R297J0
