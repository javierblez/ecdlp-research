import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

namespace B26H_1

def pBN {R : Type*} [CommRing R] (u : R) : R :=
  36 * u ^ 4 + 36 * u ^ 3 + 24 * u ^ 2 + 6 * u + 1

def rBN {R : Type*} [CommRing R] (u : R) : R :=
  36 * u ^ 4 + 36 * u ^ 3 + 18 * u ^ 2 + 6 * u + 1

/-- Universal `BN` (`k = 12, j = 0`) Hard-Part Final Exponentiation Theorem over ANY `CommRing R`:
    1. Scott-Benger-Charlemagne-Dominguez-Kachisa (2009): exact `1 * (p^4 - p^2 + 1) / r` base-`p` digits.
    2. Fuentes-Castañeda–Knapp–Rodríguez-Henríquez (SAC 2011): optimal `2*u*(6*u^2 + 3*u + 1) * (p^4 - p^2 + 1) / r`
       shared-`S` (`S = 12*u^3 + 6*u^2 + 4*u`) decomposition requiring only 3 cyclotomic `u`-exponentiations! -/
theorem universal_bn_final_exp_scott_and_fuentes {R : Type*} [CommRing R] (u : R) :
    let p := pBN u
    let r := rBN u
    let d0 := -36 * u ^ 3 - 30 * u ^ 2 - 18 * u - 2
    let d1 := -36 * u ^ 3 - 18 * u ^ 2 - 12 * u + 1
    let d2 := 6 * u ^ 2 + 1
    let S := 12 * u ^ 3 + 6 * u ^ 2 + 4 * u
    let lam0 := S + 6 * u ^ 2 + 2 * u + 1
    let lam1 := S
    let lam2 := S + 2 * u
    let lam3 := S - 1
    (r * (d0 + d1 * p + d2 * p ^ 2 + p ^ 3) = p ^ 4 - p ^ 2 + 1) ∧
    (r * (lam0 + lam1 * p + lam2 * p ^ 2 + lam3 * p ^ 3) =
      2 * u * (6 * u ^ 2 + 3 * u + 1) * (p ^ 4 - p ^ 2 + 1)) := by
  dsimp only [pBN, rBN]
  constructor <;> ring

end B26H_1
