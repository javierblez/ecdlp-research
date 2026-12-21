import Mathlib

namespace T0001_R120_3

/-- BSGS vs Pollard-rho memory-ratio comparison:
If BSGS uses table size `S` covering `r ≤ S * S` (so `S ≥ √r`) while Pollard-rho
uses `M` distinguished-point memory with `M < S`, then BSGS exceeds Pollard-rho
memory by at least `S - M ≥ 1` and `r ≤ S * S`. -/
theorem bsgs_vs_rho_memory_gap (r S M : ℕ) (hr : r ≤ S * S) (hMS : M < S) :
    r ≤ S * S ∧ 1 ≤ S - M := by
  omega

end T0001_R120_3
