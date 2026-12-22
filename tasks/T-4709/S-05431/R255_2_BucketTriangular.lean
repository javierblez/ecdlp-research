import Mathlib.Tactic

namespace ECDLP.R255

/-- Pippenger bucket running-sum (triangular accumulation) identity for 3 buckets:
    with `S3 = B3`, `S2 = S3 + B2`, `S1 = S2 + B1`,
    the sum `S1 + S2 + S3` equals `1 • B1 + 2 • B2 + 3 • B3`. -/
theorem pippenger_bucket_triangular {G : Type*} [AddCommGroup G]
    (B1 B2 B3 S1 S2 S3 : G)
    (h3 : S3 = B3)
    (h2 : S2 = S3 + B2)
    (h1 : S1 = S2 + B1) :
    S1 + S2 + S3 = (1 : ℤ) • B1 + (2 : ℤ) • B2 + (3 : ℤ) • B3 := by
  rw [h1, h2, h3]
  module

end ECDLP.R255
