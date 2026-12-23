/-
T-7424 (Montgomery-Ladder.1, reduction R968).

Formalization of the x-only differential addition factorization for a
Montgomery curve B y^2 = x^3 + A x^2 + x over an arbitrary commutative ring.

Given projective x-coordinates (X_P : Z_P), (X_Q : Z_Q) and (X_{P-Q} : Z_{P-Q}),
the differential addition intermediates are

    u = (X_P - Z_P) * (X_Q + Z_Q),
    v = (X_P + Z_P) * (X_Q - Z_Q).

The theorem `ECDLP.R323.H1` proves the two exact factorization identities

    (u + v)^2 = 4 * (X_P * X_Q - Z_P * Z_Q)^2,
    (u - v)^2 = 4 * (X_P * Z_Q - Z_P * X_Q)^2.

Both identities hold in any commutative ring and are proved by `ring`.
-/

import Mathlib

namespace ECDLP
namespace R323

variable {R : Type*} [CommRing R]

/-- First x-only differential addition intermediate. -/
def u (XP ZP XQ ZQ : R) : R :=
  (XP - ZP) * (XQ + ZQ)

/-- Second x-only differential addition intermediate. -/
def v (XP ZP XQ ZQ : R) : R :=
  (XP + ZP) * (XQ - ZQ)

/-- `ECDLP.R323.H1`: exact factorization of `(u + v)^2` and `(u - v)^2`
over any commutative ring. -/
theorem H1 (XP ZP XQ ZQ : R) :
    (u XP ZP XQ ZQ + v XP ZP XQ ZQ) ^ 2 =
      4 * (XP * XQ - ZP * ZQ) ^ 2 ∧
    (u XP ZP XQ ZQ - v XP ZP XQ ZQ) ^ 2 =
      4 * (XP * ZQ - ZP * XQ) ^ 2 := by
  constructor <;> simp [u, v] <;> ring

end R323
end ECDLP
