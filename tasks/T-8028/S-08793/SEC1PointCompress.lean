import Mathlib

/-!
# T-8028 companion: SEC1 point compression algebra on `p = 3 (mod 4)` j=0 curves

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, or custom syntax) for the square-root and
CM invariants used by the SEC1 compression/decompression verifier:

1. `p3mod4_sqrt_qr`: for prime `p = 4m+3`, if `a^(2m+1) = 1`, then
   `(a^(m+1))^2 = a`;
2. `p3mod4_sqrt_nqr`: if `a^(2m+1) = -1`, then `(a^(m+1))^2 = -a`;
3. `sec1_parity_and_square`: bundles `(a^(m+1))^2 = a * a^(2m+1)`, the
   positive-branch square root, and the negative-branch twist value `-a`;
4. `j0_cm_rhs_invariant`: `(ω x)^3 + b = x^3 + b` whenever `ω^3 = 1`;
5. `sec1_twist_rhs`: if `x^3 + b` is a non-residue (`a^(2m+1) = -1`),
   then `y = (x^3+b)^(m+1)` satisfies `y^2 = -(x^3+b)` (the quadratic-twist
   point value);
6. `p3mod4_minus_one_nonsquare`: for prime `p = 4m+3`,
   `legendreSym p (-1) = -1`.
-/

namespace SEC1PointCompress

section P3Mod4

variable {p : ℕ} [Fact p.Prime]

/-- `p = 4m+3` square-root exponent identity:
`y = a^(m+1) -> y^2 = a * a^(2m+1)`. -/
theorem p3mod4_sqrt_mul_pow (m : ℕ) (a : ZMod p) :
    (a ^ (m + 1)) ^ 2 = a * a ^ (2 * m + 1) := by
  rw [sq, ← pow_add]
  rw [show m + 1 + (m + 1) = 1 + (2 * m + 1) by omega, pow_add, pow_one]

/-- **Positive branch**: for prime `p = 4m+3` and
`a^(2m+1) = 1`, `(a^(m+1))^2 = a`. -/
theorem p3mod4_sqrt_qr (m : ℕ) (a : ZMod p)
    (h : a ^ (2 * m + 1) = 1) :
    (a ^ (m + 1)) ^ 2 = a := by
  rw [p3mod4_sqrt_mul_pow m a, h, mul_one]

/-- **Negative branch / twist**: for prime `p = 4m+3` and
`a^(2m+1) = -1`, `(a^(m+1))^2 = -a`. -/
theorem p3mod4_sqrt_nqr (m : ℕ) (a : ZMod p)
    (h : a ^ (2 * m + 1) = -1) :
    (a ^ (m + 1)) ^ 2 = -a := by
  rw [p3mod4_sqrt_mul_pow m a, h]
  ring

/-- Bundled SEC1 parity/square-root algebra: the candidate root
`y = a^(m+1)` has `y^2 = a * a^(2m+1)`, is an actual square root when
`a^(2m+1)=1`, and satisfies `y^2=-a` when `a^(2m+1)=-1`. -/
theorem sec1_parity_and_square (m : ℕ) (a : ZMod p) :
    (a ^ (m + 1)) ^ 2 = a * a ^ (2 * m + 1) ∧
    (a ^ (2 * m + 1) = 1 -> (a ^ (m + 1)) ^ 2 = a) ∧
    (a ^ (2 * m + 1) = -1 -> (a ^ (m + 1)) ^ 2 = -a) := by
  refine ⟨p3mod4_sqrt_mul_pow m a, ?_, ?_⟩
  · intro h
    exact p3mod4_sqrt_qr m a h
  · intro h
    exact p3mod4_sqrt_nqr m a h

/-- If `x^3 + b = a` and `a^(2m+1) = -1`, then the decompression candidate
`y = a^(m+1)` satisfies `y^2 = -(x^3 + b)` (quadratic-twist relation). -/
theorem sec1_twist_rhs (m : ℕ) (x b : ZMod p)
    (h : (x ^ 3 + b) ^ (2 * m + 1) = -1) :
    ((x ^ 3 + b) ^ (m + 1)) ^ 2 = -(x ^ 3 + b) :=
  p3mod4_sqrt_nqr m (x ^ 3 + b) h

/-- For prime `p = 4m+3`, `-1` is a quadratic non-residue:
`legendreSym p (-1) = -1`. -/
theorem p3mod4_minus_one_nonsquare (m : ℕ) (hp : p = 4 * m + 3) :
    legendreSym p (-1) = -1 := by
  have hp2 : p ≠ 2 := by omega
  have hp4 : p % 4 = 3 := by omega
  rw [legendreSym.at_neg_one hp2, ZMod.χ₄_nat_three_mod_four hp4]

end P3Mod4

section CMInvariance

variable {R : Type*} [CommRing R]

/-- **CM invariance of the j=0 RHS**: multiplying `x` by a cube root of
unity `ω` leaves `x^3 + b` unchanged, hence preserves SEC1 y-parity. -/
theorem j0_cm_rhs_invariant (ω x b : R) (hω : ω ^ 3 = 1) :
    (ω * x) ^ 3 + b = x ^ 3 + b := by
  rw [mul_pow, hω, one_mul]

end CMInvariance

end SEC1PointCompress
