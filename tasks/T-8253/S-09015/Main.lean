import Mathlib.Tactic

/-!
Renes--Costello--Batina Algorithm 1: exception-free doubling consistency

We formalize the specialization of the complete projective addition law
(Algorithm 1 of Renes--Costello--Batina, EUROCRYPT 2016) to the diagonal
inputs `P + P` on the short Weierstrass curve
`Y^2 Z = X^3 + a X Z^2 + b Z^3`.  No exceptional branch is used: the two
proved identities hold for every projective triple `(X : Y : Z)` on the curve
over an arbitrary commutative ring.
-/

namespace ECDLP.R361

/-- RCB Algorithm 1 evaluated on `P = Q = (X : Y : Z)` with `b3 = 3 b`.
The conclusion states the two doubling consistency identities. -/
theorem H3 (R : Type*) [CommRing R] (a b X Y Z : R)
    (h : Y ^ 2 * Z = X ^ 3 + a * X * Z ^ 2 + b * Z ^ 3) :
    let t0 : R := X * X
    let t1 : R := Y * Y
    let t2 : R := Z * Z
    let t3 : R := (X + Y) * (X + Y) - (t0 + t1)
    let t4 : R := (X + Z) * (X + Z) - (t0 + t2)
    let t5 : R := (Y + Z) * (Y + Z) - (t1 + t2)
    let b3 : R := 3 * b
    let Z3a : R := a * t4 + b3 * t2
    let X3a : R := t1 - Z3a
    let Z3b : R := t1 + Z3a
    let t1' : R := t0 + t0 + t0 + a * t2
    let t4' : R := b3 * t4 + a * (t0 - a * t2)
    let t0' : R := t1' * t4'
    let t0'' : R := t5 * t4'
    let X3 : R := t3 * X3a - t0''
    let Z3 : R := t5 * Z3b + t3 * t1'
    Z3 = 8 * Y ^ 3 * Z ∧
      X3 * Z = 2 * Y * ((X ^ 2 - a * Z ^ 2) ^ 2 - 8 * b * X * Z ^ 3) := by
  dsimp only
  constructor
  · linear_combination (-6 * Y) * h
  · linear_combination (2 * X * Y) * h

end ECDLP.R361
