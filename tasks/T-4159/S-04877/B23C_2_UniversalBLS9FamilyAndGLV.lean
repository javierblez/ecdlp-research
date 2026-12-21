import Mathlib.Tactic.Ring

namespace B23C_2

def rBLS9 {R : Type*} [CommRing R] (u : R) : R := u ^ 6 + u ^ 3 + 1
def pBLS9_3 {R : Type*} [CommRing R] (u : R) : R := (u - 1) ^ 2 * rBLS9 u + 3 * u

/-- Universal `BLS9` (`k = 9, j = 0, D = 3`) Cornacchia, Order, `Φ_9(p)` Divisibility, and Optimal
    GLV Short Basis Theorem over ANY `CommRing R`:
    1. Cornacchia: `4 * (3*p_9) = 3*(u + 1)^2 + ((u - 1)*(2*u^3 + 1))^2` (i.e. `4*p = t^2 + 3*y^2`).
    2. Order: `3*p_9 + 3 - 3*(u + 1) = (u - 1)^2 * r_9`.
    3. `k = 9` cyclotomic divisibility: `r_9 ∣ ((3*p_9)^6 + 27*(3*p_9)^3 + 729)`.
    4. Scalar CM cube root `u^3` and optimal GLV basis `v1 = (-u^3, 1), v2 = (1, 1 + u^3)`. -/
theorem universal_bls9_family_and_glv {R : Type*} [CommRing R] (u : R) :
    (4 * pBLS9_3 u = 3 * (u + 1) ^ 2 + ((u - 1) * (2 * u ^ 3 + 1)) ^ 2) ∧
    (pBLS9_3 u + 3 - 3 * (u + 1) = (u - 1) ^ 2 * rBLS9 u) ∧
    (rBLS9 u ∣ (pBLS9_3 u ^ 6 + 27 * pBLS9_3 u ^ 3 + 729)) ∧
    ((u ^ 3) ^ 2 + u ^ 3 + 1 = rBLS9 u) ∧
    ((-u ^ 3) * (1 + u ^ 3) - 1 * 1 = -rBLS9 u ∧ (-u ^ 3) + u ^ 3 * 1 = 0 ∧ 1 + u ^ 3 * (1 + u ^ 3) = rBLS9 u) := by
  refine ⟨by unfold pBLS9_3 rBLS9; ring, by unfold pBLS9_3 rBLS9; ring, ?_,
    by unfold rBLS9; ring, ⟨by unfold rBLS9; ring, by ring, by unfold rBLS9; ring⟩⟩
  set r := rBLS9 u
  set A := (u - 1) ^ 2
  have hp : pBLS9_3 u = A * r + 3 * u := rfl
  have hphi : (3 * u) ^ 6 + 27 * (3 * u) ^ 3 + 729 = 729 * r := by unfold r rBLS9; ring
  refine ⟨A ^ 6 * r ^ 5 + 18 * u * A ^ 5 * r ^ 4 + 135 * u ^ 2 * A ^ 4 * r ^ 3 +
    540 * u ^ 3 * A ^ 3 * r ^ 2 + 1215 * u ^ 4 * A ^ 2 * r + 1458 * u ^ 5 * A +
    27 * (A ^ 3 * r ^ 2 + 9 * u * A ^ 2 * r + 27 * u ^ 2 * A) + 729, ?_⟩
  calc pBLS9_3 u ^ 6 + 27 * pBLS9_3 u ^ 3 + 729
      = (A * r + 3 * u) ^ 6 + 27 * (A * r + 3 * u) ^ 3 + 729 := by rw [hp]
    _ = r * (A ^ 6 * r ^ 5 + 18 * u * A ^ 5 * r ^ 4 + 135 * u ^ 2 * A ^ 4 * r ^ 3 +
          540 * u ^ 3 * A ^ 3 * r ^ 2 + 1215 * u ^ 4 * A ^ 2 * r + 1458 * u ^ 5 * A +
          27 * (A ^ 3 * r ^ 2 + 9 * u * A ^ 2 * r + 27 * u ^ 2 * A)) +
        ((3 * u) ^ 6 + 27 * (3 * u) ^ 3 + 729) := by ring
    _ = r * (A ^ 6 * r ^ 5 + 18 * u * A ^ 5 * r ^ 4 + 135 * u ^ 2 * A ^ 4 * r ^ 3 +
          540 * u ^ 3 * A ^ 3 * r ^ 2 + 1215 * u ^ 4 * A ^ 2 * r + 1458 * u ^ 5 * A +
          27 * (A ^ 3 * r ^ 2 + 9 * u * A ^ 2 * r + 27 * u ^ 2 * A)) + 729 * r := by rw [hphi]
    _ = r * (A ^ 6 * r ^ 5 + 18 * u * A ^ 5 * r ^ 4 + 135 * u ^ 2 * A ^ 4 * r ^ 3 +
          540 * u ^ 3 * A ^ 3 * r ^ 2 + 1215 * u ^ 4 * A ^ 2 * r + 1458 * u ^ 5 * A +
          27 * (A ^ 3 * r ^ 2 + 9 * u * A ^ 2 * r + 27 * u ^ 2 * A) + 729) := by ring

end B23C_2
