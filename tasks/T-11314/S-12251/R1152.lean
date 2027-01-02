import Mathlib.Tactic

/-!
# R1152 Step 1: Distinguished-Point Collision Extraction Modulo `r`
(`ECDLP.R1152.H1`)

Target setting: general prime-field elliptic curves
`E/F_p : y^2 = x^3 + a x + b` (`p > 3`, `4a^3 + 27b^2 ≠ 0 mod p`) with
prime-order subgroup `<P>` of order `r` and target `Q = [n]P`.

Two pseudorandom-walk trails `[a1]P + [b1]Q` and `[a2]P + [b2]Q` collide
at a distinguished point when their group elements agree, i.e. the scalar
coefficient difference satisfies `r ∣ (a2 + b2 n) - (a1 + b1 n)` (equivalently
`r ∣ (a1 + b1 n) - (a2 + b2 n)`).  If the coefficient difference `b2 - b1`
is invertible modulo `r` with inverse `Delta_inv`, `H1` extracts
`r ∣ (a1 - a2) * Delta_inv - n`, the unique discrete logarithm modulo `r`.

The theorem is pure integer divisibility and applies to every prime-order
subgroup of every admissible curve.  Evidence status: **proved** algebraic
extraction step (Lean 4, zero `sorry`, standard axioms only).
-/

namespace ECDLP
namespace R1152

/-- `ECDLP.R1152.H1`: distinguished-point collision extraction modulo `r`. -/
theorem H1 (r a1 b1 a2 b2 n Delta_inv : Int)
    (hcol : r ∣ (a1 + b1 * n) - (a2 + b2 * n))
    (hinv : r ∣ (b2 - b1) * Delta_inv - 1) :
    r ∣ (a1 - a2) * Delta_inv - n := by
  have hrel : r ∣ (a1 - a2) - (b2 - b1) * n := by
    have hid : (a1 - a2) - (b2 - b1) * n =
        (a1 + b1 * n) - (a2 + b2 * n) := by ring
    rwa [hid]
  have hrel_mul : r ∣ ((a1 - a2) - (b2 - b1) * n) * Delta_inv :=
    dvd_mul_of_dvd_left hrel Delta_inv
  have hinv_mul : r ∣ ((b2 - b1) * Delta_inv - 1) * n :=
    dvd_mul_of_dvd_left hinv n
  have hsum := dvd_add hrel_mul hinv_mul
  have hid : (a1 - a2) * Delta_inv - n =
      ((a1 - a2) - (b2 - b1) * n) * Delta_inv +
        ((b2 - b1) * Delta_inv - 1) * n := by ring
  rwa [hid]

/-- Alias `main` for `ECDLP.R1152.H1`. -/
theorem main (r a1 b1 a2 b2 n Delta_inv : Int)
    (hcol : r ∣ (a1 + b1 * n) - (a2 + b2 * n))
    (hinv : r ∣ (b2 - b1) * Delta_inv - 1) :
    r ∣ (a1 - a2) * Delta_inv - n :=
  H1 r a1 b1 a2 b2 n Delta_inv hcol hinv

end R1152
end ECDLP
