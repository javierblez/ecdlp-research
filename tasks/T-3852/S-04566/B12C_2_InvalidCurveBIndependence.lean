import Mathlib.Tactic.Ring

namespace B12C_2

/-- Standard short-Weierstrass Jacobian doubling `(X, Y, Z) ↦ (X', Y', Z')` — notice that the
    curve constant `b` NEVER appears in the formula. -/
def jacDbl {R : Type*} [CommRing R] (a X Y Z : R) : R × R × R :=
  let M := 3 * X ^ 2 + a * Z ^ 4
  let S := 4 * X * Y ^ 2
  let Xp := M ^ 2 - 2 * S
  let Yp := M * (S - Xp) - 8 * Y ^ 4
  let Zp := 2 * Y * Z
  (Xp, Yp, Zp)

/-- Biehl-Meyer-Müller (CRYPTO 2000) invalid-curve attack root-cause theorem: for ANY unvalidated
    attacker-supplied affine point `(x, y) ∈ R^2` (even completely off the victim's true curve `b`),
    defining the induced curve constant `b' = y^2 - x^3 - a*x`, the victim's `b`-free doubling
    formula maps `(x, y, 1)` EXACTLY onto the attacker's induced invalid curve `Y'^2 = X'^3 + a*X'*Z'^4 + b'*Z'^6`. -/
theorem invalid_curve_affine_closure {R : Type*} [CommRing R] (a x y : R) :
    let b' := y ^ 2 - x ^ 3 - a * x
    let res := jacDbl a x y 1
    res.2.1 ^ 2 = res.1 ^ 3 + a * res.1 * res.2.2 ^ 4 + b' * res.2.2 ^ 6 := by
  unfold jacDbl
  dsimp only
  ring

/-- Projective continuation of the invalid-curve orbit: once a Jacobian state `(X, Y, Z)` lies on
    ANY attacker-chosen invalid curve `b'` (`Y^2 = X^3 + a*X*Z^4 + b'*Z^6`), every subsequent
    doubling stays locked on `b'` forever (leaking `d mod m` via weak-order curves `b'`). -/
theorem invalid_curve_projective_lock {R : Type*} [CommRing R] (a b' X Y Z : R)
    (h : Y ^ 2 = X ^ 3 + a * X * Z ^ 4 + b' * Z ^ 6) :
    let res := jacDbl a X Y Z
    res.2.1 ^ 2 = res.1 ^ 3 + a * res.1 * res.2.2 ^ 4 + b' * res.2.2 ^ 6 := by
  unfold jacDbl
  dsimp only
  have hb' : b' * Z ^ 6 = Y ^ 2 - X ^ 3 - a * X * Z ^ 4 := by
    have := congrArg (· - (X ^ 3 + a * X * Z ^ 4)) h
    calc b' * Z ^ 6 = (X ^ 3 + a * X * Z ^ 4 + b' * Z ^ 6) - (X ^ 3 + a * X * Z ^ 4) := by ring
      _ = Y ^ 2 - (X ^ 3 + a * X * Z ^ 4) := this.symm
      _ = Y ^ 2 - X ^ 3 - a * X * Z ^ 4 := by ring
  calc
    ((3 * X ^ 2 + a * Z ^ 4) * (4 * X * Y ^ 2 - ((3 * X ^ 2 + a * Z ^ 4) ^ 2 - 2 * (4 * X * Y ^ 2))) -
        8 * Y ^ 4) ^ 2
        = ((3 * X ^ 2 + a * Z ^ 4) ^ 2 - 2 * (4 * X * Y ^ 2)) ^ 3 +
          a * ((3 * X ^ 2 + a * Z ^ 4) ^ 2 - 2 * (4 * X * Y ^ 2)) * (2 * Y * Z) ^ 4 +
          64 * Y ^ 6 * (Y ^ 2 - X ^ 3 - a * X * Z ^ 4) := by ring
    _ = ((3 * X ^ 2 + a * Z ^ 4) ^ 2 - 2 * (4 * X * Y ^ 2)) ^ 3 +
        a * ((3 * X ^ 2 + a * Z ^ 4) ^ 2 - 2 * (4 * X * Y ^ 2)) * (2 * Y * Z) ^ 4 +
        64 * Y ^ 6 * (b' * Z ^ 6) := by rw [← hb']
    _ = ((3 * X ^ 2 + a * Z ^ 4) ^ 2 - 2 * (4 * X * Y ^ 2)) ^ 3 +
        a * ((3 * X ^ 2 + a * Z ^ 4) ^ 2 - 2 * (4 * X * Y ^ 2)) * (2 * Y * Z) ^ 4 +
        b' * (2 * Y * Z) ^ 6 := by ring

end B12C_2
