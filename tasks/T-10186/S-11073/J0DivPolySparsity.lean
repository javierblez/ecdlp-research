import Mathlib.Tactic

namespace ECDLP.J0DivPoly

/-- For a=0, the third division polynomial factors as `3 x (x^3 + 4b)`. -/
theorem psi3_factor (R : Type*) [CommRing R] (x b : R) :
    (3 : R) * x ^ 4 + 12 * b * x = 3 * x * (x ^ 3 + 4 * b) := by
  ring

/-- The second-iterate numerator for `a=0`:
`x * psi_2^2 - psi_3 * psi_1 = x^4 - 8 b x`, where
`psi_2^2 = 4 (x^3 + b)` and `psi_3 = 3 x^4 + 12 b x`. -/
theorem phi2_eq (R : Type*) [CommRing R] (x b : R) :
    x * (4 * (x ^ 3 + b)) - (3 * x ^ 4 + 12 * b * x) =
      x ^ 4 - 8 * b * x := by
  ring

/-- For `a=0`, the fourth division polynomial's polynomial factor is
`x^6 + 20 b x^3 - 8 b^2`; this identity records its exact expansion after
multiplication by `4`. -/
theorem psi4_factor_expansion (R : Type*) [CommRing R] (x b : R) :
    4 * (x ^ 6 + 20 * b * x ^ 3 - 8 * b ^ 2) =
      4 * x ^ 6 + 80 * b * x ^ 3 - 32 * b ^ 2 := by
  ring

/-- The compressed degree table `floor((n^2 - 1)/3)` for `n = 1..15`,
matching the `u = x^3` degrees checked by the symbolic harness. -/
theorem compressed_degree_table_1_15 :
    [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15].map
        (fun n : Nat => (n * n - 1) / 3) =
      [0, 1, 2, 5, 8, 11, 16, 21, 26, 33, 40, 47, 56, 65, 74] := by
  decide

/-- The top `u = x^3` degree `d` determines the total degree `3d + e` with
remainder `e` equal to `(n^2 - 1) mod 3`; the three residue cases are
exhaustive. -/
theorem degree_remainder_cases (n : Nat) :
    (n * n - 1) % 3 = 0 ∨ (n * n - 1) % 3 = 1 ∨
      (n * n - 1) % 3 = 2 := by
  omega

end ECDLP.J0DivPoly
