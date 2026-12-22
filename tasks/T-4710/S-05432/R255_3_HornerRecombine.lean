import Mathlib.Tactic

namespace ECDLP.R255

/-- Two-window Pippenger Horner recombination:
    combining low-window bucket sum `W_lo` and high-window bucket sum `W_hi`
    via `W_lo + B • W_hi` weights high-window buckets by `B, 2*B, 3*B`. -/
theorem pippenger_horner_recombine {G : Type*} [AddCommGroup G]
    (B1_lo B2_lo B3_lo B1_hi B2_hi B3_hi W_lo W_hi : G) (B : ℤ)
    (hlo : W_lo = (1 : ℤ) • B1_lo + (2 : ℤ) • B2_lo + (3 : ℤ) • B3_lo)
    (hhi : W_hi = (1 : ℤ) • B1_hi + (2 : ℤ) • B2_hi + (3 : ℤ) • B3_hi) :
    W_lo + B • W_hi =
      (1 : ℤ) • B1_lo + (2 : ℤ) • B2_lo + (3 : ℤ) • B3_lo +
      B • B1_hi + (2 * B) • B2_hi + (3 * B) • B3_hi := by
  rw [hlo, hhi]
  module

end ECDLP.R255
