import Mathlib.Tactic

namespace ECDLP.R305

/-- Deterministic EdDSA fault-injection private-key and nonce extraction from a single faulted challenge. -/
theorem eddsa_fault_extract (a r h1 h2 S1 S2 : ℤ)
    (hS1 : S1 = r + h1 * a) (hS2 : S2 = r + h2 * a) :
    (S1 - S2 = (h1 - h2) * a) ∧ ((h1 - h2) * r = h1 * S2 - h2 * S1) := by
  constructor
  · linear_combination hS1 - hS2
  · linear_combination h2 * hS1 - h1 * hS2

end ECDLP.R305
