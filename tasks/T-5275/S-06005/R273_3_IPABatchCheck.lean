import Mathlib.Tactic

namespace ECDLP.R273

/-- Recursive 4-to-1 IPA scalar expansion into tensor-product challenge weights. -/
theorem ipa_recursive_tensor {R : Type*} [CommRing R]
    (a1 a2 a3 a4 u1 v1 u2 v2 : R) :
    u2 * (u1 * a1 + v1 * a2) + v2 * (u1 * a3 + v1 * a4) =
      (u2 * u1) * a1 + (u2 * v1) * a2 + (v2 * u1) * a3 + (v2 * v1) * a4 := by
  ring

end ECDLP.R273
