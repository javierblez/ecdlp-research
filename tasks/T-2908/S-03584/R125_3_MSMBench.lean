import Mathlib

namespace T0001_R125_3

/-- Pippenger bucket running-sum identity in any `AddCommGroup`:
Given three buckets `B1, B2, B3`, computing `S3 = B3`, `S2 = S3 + B2`, `S1 = S2 + B1`,
and summing `S3 + S2 + S1` yields `1 • B1 + 2 • B2 + 3 • B3` with only `4` additions
instead of weighted scalar multiplications. -/
theorem pippenger_running_sum_3 {G : Type*} [AddCommGroup G] (B1 B2 B3 : G) :
    B3 + (B3 + B2) + (B3 + B2 + B1) = (1 : ℤ) • B1 + (2 : ℤ) • B2 + (3 : ℤ) • B3 := by
  have h1 : (1 : ℤ) • B1 = B1 := one_zsmul B1
  have h2 : (2 : ℤ) • B2 = B2 + B2 := two_zsmul B2
  have h3 : (3 : ℤ) • B3 = B3 + B3 + B3 := by
    change (2 + 1 : ℤ) • B3 = _
    rw [add_zsmul, two_zsmul, one_zsmul]
  rw [h1, h2, h3]
  abel

end T0001_R125_3
