import Mathlib.Tactic

namespace ECDLP.R339J0

/-- Prime-field Weil-descent obstruction: degree `n = 1` admits no proper subfield divisor (`d | 1 -> d = 1`). -/
theorem j0_prime_field_no_subfield (d : ℕ) (hd : d ∣ 1) : d = 1 :=
  Nat.dvd_one.mp hd

end ECDLP.R339J0
