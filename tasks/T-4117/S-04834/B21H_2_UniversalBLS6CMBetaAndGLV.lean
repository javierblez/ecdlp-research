import Mathlib.Tactic.Ring

namespace B21H_2

def rBLS6 {R : Type*} [CommRing R] (u : R) : R := u ^ 2 - u + 1
def pBLS6_3 {R : Type*} [CommRing R] (u : R) : R := (u - 1) ^ 2 * rBLS6 u + 3 * u
def betaBLS6_3 {R : Type*} [CommRing R] (u : R) : R := (u - 1) ^ 2 * (u - 2)

/-- Universal `BLS6` (`k = 6, j = 0`) Closed-Form CM Cube Root, Cornacchia, `Φ_6(p)` Divisibility,
    and Optimal GLV Short Lattice Basis Theorem over ANY `CommRing R`:
    1. Cornacchia: `12 * (3*p_6) = 9*(u + 1)^2 + 3*((u - 1)*(2*u - 1))^2`.
    2. Closed-form CM base-field cube root `3*β = (u - 1)^2*(u - 2)`:
       `(3*β)^2 + 3*(3*β) + 9 = (u^2 - 5*u + 7) * (3*p_6)` identically!
    3. Exact `k = 6` cyclotomic divisibility: `r_6 ∣ ((3*p_6)^2 - 3*(3*p_6) + 9)`.
    4. Scalar cube root `-u` and optimal GLV short basis `v1 = (u, 1), v2 = (1, 1 - u)`. -/
theorem universal_bls6_cm_and_glv {R : Type*} [CommRing R] (u : R) :
    (12 * pBLS6_3 u = 9 * (u + 1) ^ 2 + 3 * ((u - 1) * (2 * u - 1)) ^ 2) ∧
    (betaBLS6_3 u ^ 2 + 3 * betaBLS6_3 u + 9 = (u ^ 2 - 5 * u + 7) * pBLS6_3 u) ∧
    (rBLS6 u ∣ (pBLS6_3 u ^ 2 - 3 * pBLS6_3 u + 9)) ∧
    ((-u) ^ 2 + (-u) + 1 = rBLS6 u) ∧
    (u * (1 - u) - 1 * 1 = -rBLS6 u ∧ u + (-u) * 1 = 0 ∧ 1 + (-u) * (1 - u) = rBLS6 u) := by
  refine ⟨by unfold pBLS6_3 rBLS6; ring, by unfold betaBLS6_3 pBLS6_3 rBLS6; ring, ?_,
    by unfold rBLS6; ring, ⟨by unfold rBLS6; ring, by ring, by unfold rBLS6; ring⟩⟩
  refine ⟨(u - 1) ^ 4 * rBLS6 u + 3 * (u - 1) ^ 2 * (2 * u - 1) + 9, ?_⟩
  unfold pBLS6_3 rBLS6; ring

end B21H_2
