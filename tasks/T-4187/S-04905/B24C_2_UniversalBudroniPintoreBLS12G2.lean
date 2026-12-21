import Mathlib.Tactic.Ring

namespace B24C_2

def rBLS12 {R : Type*} [CommRing R] (u : R) : R := u ^ 4 - u ^ 2 + 1
def pBLS12_3 {R : Type*} [CommRing R] (u : R) : R := (u - 1) ^ 2 * rBLS12 u + 3 * u
def yBLS12_3 {R : Type*} [CommRing R] (u : R) : R := (u - 1) * (2 * u ^ 2 - 1)
def H2_BLS12 {R : Type*} [CommRing R] (u : R) : R :=
  u ^ 8 - 4 * u ^ 7 + 5 * u ^ 6 - 4 * u ^ 4 + 6 * u ^ 3 - 4 * u ^ 2 - 4 * u + 13

/-- Universal Budroni-Pintore (2018) / Wahby-Boneh (2019) `BLS12` `G_2` Sextic-Twist Exact Order &
    Fast Cofactor-Clearing Theorem over ANY `CommRing R`:
    1. `F_{p^2}` Cornacchia: `4 * (3*p)^2 = (3*t_2)^2 + 3 * (3*y_2)^2`.
    2. Exact `G_2` order: `18 * #E'(F_{p^2}) = 2 * (p3^2 + 9) - 3 * (t2_3 - 3 * y2_3) = 2 * r * H2(u)`.
    3. Fast cofactor clearing (`h_2 = h_1 * p + (u^3 - u^2 - u + 4)/3`):
       `H2(u) = (u - 1)^2 * (3 * p) + 3 * (u^3 - u^2 - u + 4)` identically! -/
theorem universal_budroni_pintore_bls12_g2 {R : Type*} [CommRing R] (u : R) :
    let p3 := pBLS12_3 u
    let t := u + 1
    let y3 := yBLS12_3 u
    let t2_3 := 3 * t ^ 2 - 2 * p3
    let y2_3 := t * y3
    (4 * p3 ^ 2 = t2_3 ^ 2 + 3 * y2_3 ^ 2) ∧
    (2 * (p3 ^ 2 + 9) - 3 * (t2_3 - 3 * y2_3) = 2 * rBLS12 u * H2_BLS12 u) ∧
    (H2_BLS12 u = (u - 1) ^ 2 * p3 + 3 * (u ^ 3 - u ^ 2 - u + 4)) := by
  unfold pBLS12_3 yBLS12_3 rBLS12 H2_BLS12
  exact ⟨by ring, by ring, by ring⟩

end B24C_2
