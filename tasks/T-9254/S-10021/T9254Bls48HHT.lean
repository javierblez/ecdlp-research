import Mathlib.Tactic

/-!
# T-9254 (`ECDLP.R419J0.H2`): BLS48 Hayashida-Hayasaka-Teruya hard-part factorization

Standalone Lean 4 + Mathlib formalization over arbitrary commutative rings.

For `r(u) = u^16 - u^8 + 1`, assuming `3 p = (u - 1)^2 r(u) + 3 u`, we prove
`3 (p^16 - p^8 + 1) = r(u) ((u - 1)^2 (p+u)(p^2+u^2)(p^4+u^4)(p^8+u^8-1) + 3)`.
-/

namespace ECDLP.R419J0

/-- BLS48 subgroup-order polynomial `r(u) = u^16 - u^8 + 1`. -/
def blsR {R : Type*} [CommRing R] (u : R) : R :=
  u ^ 16 - u ^ 8 + 1

/-- **`ECDLP.R419J0.H2`**: BLS48 `k = 48` HHT hard-part factorization.
Assuming `3 p = (u - 1)^2 r(u) + 3 u`, the degree-16 cyclotomic
factor `p^16 - p^8 + 1` factors as prescribed. -/
theorem H2 {R : Type*} [CommRing R] (p u : R)
    (h : 3 * p = (u - 1) ^ 2 * blsR u + 3 * u) :
    3 * (p ^ 16 - p ^ 8 + 1) =
      blsR u *
        ((u - 1) ^ 2 * (p + u) * (p ^ 2 + u ^ 2) *
          (p ^ 4 + u ^ 4) * (p ^ 8 + u ^ 8 - 1) + 3) := by
  let T : R := (p + u) * (p ^ 2 + u ^ 2) * (p ^ 4 + u ^ 4) *
    (p ^ 8 + u ^ 8 - 1)
  have hT : (p ^ 16 - p ^ 8 + 1) - blsR u = (p - u) * T := by
    simp only [T, blsR]
    ring
  have hpu : 3 * (p - u) = (u - 1) ^ 2 * blsR u := by
    linear_combination h
  linear_combination 3 * hT + T * hpu

end ECDLP.R419J0
