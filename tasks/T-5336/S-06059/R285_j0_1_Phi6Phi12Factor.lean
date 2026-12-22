import Mathlib.Tactic

namespace ECDLP.R285J0

/-- Exact cyclotomic factorizations of `x^6 - 1` and `x^12 - 1` exposing `Phi_6(x) = x^2 - x + 1`
    and `Phi_12(x) = x^4 - x^2 + 1` for j=0 pairing-friendly curves. -/
theorem j0_phi6_phi12_factor {R : Type*} [CommRing R]
    (x : R) :
    (x ^ 6 - 1 = (x - 1) * (x + 1) * (x ^ 2 + x + 1) * (x ^ 2 - x + 1)) ∧
    (x ^ 12 - 1 = (x ^ 6 - 1) * (x ^ 2 + 1) * (x ^ 4 - x ^ 2 + 1)) := by
  exact ⟨by ring, by ring⟩

end ECDLP.R285J0
