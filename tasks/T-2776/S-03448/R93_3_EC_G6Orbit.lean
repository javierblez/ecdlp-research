import Mathlib

namespace R93_3_EC_G6Orbit

/-- Exact orbit-partition divisibility: if `r` is prime and `r % 3 = 1` with `r > 2`,
then `6 ∣ (r - 1)`, so the `r - 1` non-identity points partition into `(r - 1) / 6` exact `G_6` orbits. -/
theorem six_dvd_r_sub_one (r : ℕ) (hr : r.Prime) (hgt2 : 2 < r) (hmod3 : r % 3 = 1) :
    6 ∣ r - 1 := by
  have hodd : r % 2 = 1 := by
    have hne2 : r ≠ 2 := by omega
    rcases hr.eq_two_or_odd with rfl | h
    · exact absurd rfl hne2
    · exact h
  omega

end R93_3_EC_G6Orbit
