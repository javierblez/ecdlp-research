import Mathlib

/-!
# T-7328: MOV embedding-degree barrier (cyclotomic factor Phi_3)

For integers `p r`, if `r` divides `p^2 + p + 1 = Phi_3(p)`, then `r`
divides `p^3 - 1`.  The proof is the exact factorisation
`(p^2 + p + 1) * (p - 1) = p^3 - 1`.
-/

namespace ECDLP
namespace R322

/-- The exact integer factorisation of the third cyclotomic polynomial. -/
theorem phi3_factor (p : ℤ) :
    (p ^ 2 + p + 1) * (p - 1) = p ^ 3 - 1 := by
  ring

/-- `ECDLP.R322.H2`: divisibility by `Phi_3(p) = p^2 + p + 1` implies
divisibility of `p^3 - 1`. -/
theorem H2 (p r : ℤ) (h : r ∣ p ^ 2 + p + 1) : r ∣ p ^ 3 - 1 := by
  have hmul : r ∣ (p ^ 2 + p + 1) * (p - 1) :=
    dvd_mul_of_dvd_left h (p - 1)
  have hfactor : (p ^ 2 + p + 1) * (p - 1) = p ^ 3 - 1 :=
    phi3_factor p
  rwa [hfactor] at hmul

end R322
end ECDLP
