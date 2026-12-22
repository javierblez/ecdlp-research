import Mathlib.Tactic

namespace ECDLP.R257

/-- Formal-group quadratic-term vanishing modulo p^2 in Smart's anomalous attack:
    for `t1 = p * u1` and `t2 = p * u2` in the kernel of reduction `E_1(Z / p^2 Z)`,
    any quadratic formal-group correction `c11*t1*t2 + c20*t1^2 + c02*t2^2` is divisible by `p^2`. -/
theorem smart_formal_group_mod_p2 {R : Type*} [CommRing R]
    (p u1 u2 t1 t2 c11 c20 c02 : R)
    (ht1 : t1 = p * u1)
    (ht2 : t2 = p * u2) :
    t1 + t2 + (c11 * t1 * t2 + c20 * t1 ^ 2 + c02 * t2 ^ 2) =
      p * (u1 + u2) + p ^ 2 * (c11 * u1 * u2 + c20 * u1 ^ 2 + c02 * u2 ^ 2) := by
  rw [ht1, ht2]
  ring

end ECDLP.R257
