import Mathlib.Tactic.Ring

namespace B24C_1

def pBN {R : Type*} [CommRing R] (u : R) : R := 36 * u ^ 4 + 36 * u ^ 3 + 24 * u ^ 2 + 6 * u + 1
def rBN {R : Type*} [CommRing R] (u : R) : R := 36 * u ^ 4 + 36 * u ^ 3 + 18 * u ^ 2 + 6 * u + 1
def tBN {R : Type*} [CommRing R] (u : R) : R := 6 * u ^ 2 + 1
def yBN {R : Type*} [CommRing R] (u : R) : R := 6 * u ^ 2 + 4 * u + 1

/-- Universal Barreto-Naehrig `F_{p^2}` `G_2` Sextic-Twist Exact Order Factorization Theorem over
    ANY `CommRing R`:
    1. `4 * p_BN^2 = t_2^2 + 3 * y_2^2` (`t_2 = t^2 - 2*p`, `y_2 = t*y`).
    2. `2 * (p_BN^2 + 1) - (t_2 + 3 * y_2) = 2 * r_BN * (2 * p_BN - r_BN)` (proving `#E'(F_{p^2}) = r*(2p - r)`!).
    3. `2 * p_BN - r_BN = r_BN + 12 * u^2 = 36*u^4 + 36*u^3 + 30*u^2 + 6*u + 1`. -/
theorem universal_bn_g2_sextic_twist_order {R : Type*} [CommRing R] (u : R) :
    let p := pBN u; let r := rBN u; let t := tBN u; let y := yBN u
    let t2 := t ^ 2 - 2 * p
    let y2 := t * y
    (4 * p ^ 2 = t2 ^ 2 + 3 * y2 ^ 2) ∧
    (2 * (p ^ 2 + 1) - (t2 + 3 * y2) = 2 * r * (2 * p - r)) ∧
    (2 * p - r = r + 12 * u ^ 2) := by
  unfold pBN rBN tBN yBN
  exact ⟨by ring, by ring, by ring⟩

end B24C_1
