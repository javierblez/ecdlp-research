import Mathlib.Tactic.Ring

namespace B16C_2

def psi3 {R : Type*} [CommRing R] (a b x0 : R) : R :=
  3 * x0 ^ 4 + 6 * a * x0 ^ 2 + 12 * b * x0 - a ^ 2

/-- Exact cleared-denominator defect factorization of the general `(a, b)` Vélu 3-isogeny
    over ANY `CommRing R`: on `y^2 = x^3 + a*x + b`,
    `Yp^2 - (Xp^3 + a'*Xp*D^4 + b'*D^6) = ψ_3(a, b, x0) * D^2 * (-6*D^3 + 2*t*D + 3*u)`.
    In particular, the defect vanishes identically whenever `x0` is ANY 3-torsion abscissa. -/
theorem general_velu3_defect_and_closure {R : Type*} [CommRing R] (a b x y x0 : R)
    (hpt : y ^ 2 = x ^ 3 + a * x + b) :
    let t := 2 * (3 * x0 ^ 2 + a)
    let u := 4 * (x0 ^ 3 + a * x0 + b)
    let w := u + x0 * t
    let a' := a - 5 * t
    let b' := b - 7 * w
    let D := x - x0
    let Xp := x * D ^ 2 + t * D + u
    let Yp := y * (D ^ 3 - t * D - 2 * u)
    (Yp ^ 2 - (Xp ^ 3 + a' * Xp * D ^ 4 + b' * D ^ 6) =
      psi3 a b x0 * D ^ 2 * (-6 * D ^ 3 + 2 * t * D + 3 * u)) ∧
    (psi3 a b x0 = 0 → Yp ^ 2 = Xp ^ 3 + a' * Xp * D ^ 4 + b' * D ^ 6) := by
  dsimp only
  have hdef :
      (y * ((x - x0) ^ 3 - 2 * (3 * x0 ^ 2 + a) * (x - x0) - 2 * (4 * (x0 ^ 3 + a * x0 + b)))) ^ 2 -
      ((x * (x - x0) ^ 2 + 2 * (3 * x0 ^ 2 + a) * (x - x0) + 4 * (x0 ^ 3 + a * x0 + b)) ^ 3 +
       (a - 5 * (2 * (3 * x0 ^ 2 + a))) *
        (x * (x - x0) ^ 2 + 2 * (3 * x0 ^ 2 + a) * (x - x0) + 4 * (x0 ^ 3 + a * x0 + b)) * (x - x0) ^ 4 +
       (b - 7 * (4 * (x0 ^ 3 + a * x0 + b) + x0 * (2 * (3 * x0 ^ 2 + a)))) * (x - x0) ^ 6) =
      psi3 a b x0 * (x - x0) ^ 2 *
        (-6 * (x - x0) ^ 3 + 2 * (2 * (3 * x0 ^ 2 + a)) * (x - x0) + 3 * (4 * (x0 ^ 3 + a * x0 + b))) := by
    have hsq :
        (y * ((x - x0) ^ 3 - 2 * (3 * x0 ^ 2 + a) * (x - x0) - 2 * (4 * (x0 ^ 3 + a * x0 + b)))) ^ 2 =
        y ^ 2 * ((x - x0) ^ 3 - 2 * (3 * x0 ^ 2 + a) * (x - x0) - 2 * (4 * (x0 ^ 3 + a * x0 + b))) ^ 2 := by
      ring
    rw [hsq, hpt]
    unfold psi3
    ring
  refine ⟨hdef, fun htor => ?_⟩
  rw [htor] at hdef
  have hzero :
      (y * ((x - x0) ^ 3 - 2 * (3 * x0 ^ 2 + a) * (x - x0) - 2 * (4 * (x0 ^ 3 + a * x0 + b)))) ^ 2 -
      ((x * (x - x0) ^ 2 + 2 * (3 * x0 ^ 2 + a) * (x - x0) + 4 * (x0 ^ 3 + a * x0 + b)) ^ 3 +
       (a - 5 * (2 * (3 * x0 ^ 2 + a))) *
        (x * (x - x0) ^ 2 + 2 * (3 * x0 ^ 2 + a) * (x - x0) + 4 * (x0 ^ 3 + a * x0 + b)) * (x - x0) ^ 4 +
       (b - 7 * (4 * (x0 ^ 3 + a * x0 + b) + x0 * (2 * (3 * x0 ^ 2 + a)))) * (x - x0) ^ 6) = 0 := by
    rw [hdef]; ring
  exact sub_eq_zero.mp hzero

end B16C_2
