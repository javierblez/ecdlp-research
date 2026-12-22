import Mathlib.Tactic

namespace ECDLP.R276

/-- Multiplicative OPRF key rotation: `delta • (k • H) = (delta * k) • H`. -/
theorem oprf_key_rotate {G : Type*} [AddCommGroup G]
    (H Y : G) (k delta : ℤ)
    (hY : Y = k • H) :
    delta • Y = (delta * k) • H := by
  rw [hY, ← mul_zsmul]

end ECDLP.R276
