import Mathlib.Tactic

/-!
# R1145 Step 1: Pedersen opening-collision extraction modulo `r`
(`ECDLP.R1145.H1`)

## Setup

Let `E/F_p : y^2 = x^3 + a x + b` (`p > 3`,
`4 a^3 + 27 b^2 != 0 (mod p)`) have a prime-order subgroup `<P>` of
prime order `r`, and let `Q = [n] P`.  A Pedersen commitment to scalar
`m` with blinding scalar `rho` is

  `C(m, rho) = [m] P + [rho] Q = [m + rho * n] P`.

Suppose two openings `(m_1, rho_1)` and `(m_2, rho_2)` collide:

  `r | ((m_1 + rho_1 * n) - (m_2 + rho_2 * n))`.

Because `r` is prime and `rho_1 - rho_2 != 0 (mod r)`, the blinding
difference `rho_1 - rho_2` is a unit in `ZMod r`, so there exists
`Delta_inv` with

  `r | ((rho_1 - rho_2) * Delta_inv - 1)`.

## Proved extraction

`H1` proves that any such collision extracts the witness:

* `r | ((m_2 - m_1) - (rho_1 - rho_2) * n)` (cancellation identity);
* `r | ((m_2 - m_1) * Delta_inv - n)` (divide by invertible blinding
  difference).

The ExtInt divisibility proof works for every integer modulus `r` and thus
applies in particular to every admissible prime-order subgroup of every
short-Weierstrass curve over a prime field.

Evidence label: **proved** algebraic reduction step (Lean 4, zero `sorry`,
standard axioms only).
-/

namespace ECDLP
namespace R1145

/-- Prime-field curve and prime-order subgroup parameters
`E/F_p : y^2 = x^3 + a x + b`. -/
structure CurveParams where
  p : Nat
  a : Nat
  b : Nat
  r : Nat
  p_prime : Nat.Prime p
  p_gt_three : 3 < p
  disc_nonzero : (4 * a ^ 3 + 27 * b ^ 2) % p ≠ 0
  r_prime : Nat.Prime r

/-- Scalar form of the Pedersen commitment
`C(m, rho) = [m]P + [rho]Q = [m + rho*n]P` when `Q = [n]P`. -/
def commitmentScalar (m rho n : Int) : Int :=
  m + rho * n

/-- `ECDLP.R1145.H1`: Pedersen opening-collision extraction modulo `r`. -/
theorem H1 (r n m1 rho1 m2 rho2 dinv : Int)
    (h1 : r ∣ (m1 + rho1 * n) - (m2 + rho2 * n))
    (h2 : r ∣ (rho1 - rho2) * dinv - 1) :
    r ∣ (m2 - m1) - (rho1 - rho2) * n ∧
      r ∣ (m2 - m1) * dinv - n := by
  have hdiff : r ∣ (m2 - m1) - (rho1 - rho2) * n := by
    have heq :
        (m2 - m1) - (rho1 - rho2) * n =
          -((m1 + rho1 * n) - (m2 + rho2 * n)) := by
      ring
    rw [heq]
    exact dvd_neg.mpr h1
  refine ⟨hdiff, ?_⟩
  have hid :
      (m2 - m1) * dinv - n =
        ((m2 - m1) - (rho1 - rho2) * n) * dinv +
          n * ((rho1 - rho2) * dinv - 1) := by
    ring
  rw [hid]
  exact dvd_add (dvd_mul_of_dvd_left hdiff dinv)
    (dvd_mul_of_dvd_right h2 n)

/-- Alias `main` for `ECDLP.R1145.H1`. -/
theorem main (r n m1 rho1 m2 rho2 dinv : Int)
    (h1 : r ∣ (m1 + rho1 * n) - (m2 + rho2 * n))
    (h2 : r ∣ (rho1 - rho2) * dinv - 1) :
    r ∣ (m2 - m1) - (rho1 - rho2) * n ∧
      r ∣ (m2 - m1) * dinv - n :=
  H1 r n m1 rho1 m2 rho2 dinv h1 h2

end R1145
end ECDLP
