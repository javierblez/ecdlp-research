import Mathlib.Tactic.Ring

namespace B11D_2

/-- Multiplication in `F_{p^2} = R[u]/(u^2 + 1)`. -/
def fp2Mul {R : Type*} [CommRing R] (a b : R × R) : R × R :=
  (a.1 * b.1 - a.2 * b.2, a.1 * b.2 + a.2 * b.1)

/-- Concrete Ethereum EIP-196 `BN254` `G1` generator `(1, 2)` on `y^2 = x^3 + 3` and its exact
    Jacobian doubling `[2](1, 2, 1) = (-23, -11, 4)` satisfying `Y'^2 = X'^3 + 3*Z'^6` over every `CommRing R`. -/
theorem bn254_G1_and_double {R : Type*} [CommRing R] :
    let x : R := 1
    let y : R := 2
    let M : R := 3 * x ^ 2
    let S : R := 4 * x * y ^ 2
    let Xp : R := M ^ 2 - 2 * S
    let Yp : R := M * (S - Xp) - 8 * y ^ 4
    let Zp : R := 2 * y
    (y ^ 2 = x ^ 3 + 3) ∧
    (Xp = -23 ∧ Yp = -11 ∧ Zp = 4) ∧
    (Yp ^ 2 = Xp ^ 3 + 3 * Zp ^ 6) := by
  dsimp only
  refine ⟨by ring, ⟨by ring, by ring, by ring⟩, by ring⟩

/-- Exact `BN254` D-type `G2` sextic twist `y^2 = x^3 + 3/(9 + u)` over `R[u]/(u^2 + 1)`:
    `N(9 + u) = 82`, `(9 + u)*(9 - u) = 82`, and `(9 + u)*(27 - 3u) = 82 * 3`, certifying
    `b' = 3 / (9 + u) = (27 - 3u) / 82` identically over any `CommRing R`. -/
theorem bn254_G2_sextic_twist_const {R : Type*} [CommRing R] :
    fp2Mul ((9 : R), (1 : R)) ((9 : R), (-1 : R)) = (82, 0) ∧
    fp2Mul ((9 : R), (1 : R)) ((27 : R), (-3 : R)) = (82 * 3, 0) := by
  unfold fp2Mul
  exact ⟨Prod.ext (by ring) (by ring), Prod.ext (by ring) (by ring)⟩

end B11D_2
