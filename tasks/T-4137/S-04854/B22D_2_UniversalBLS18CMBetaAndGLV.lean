import Mathlib.Tactic.Ring

namespace B22D_2

def rBLS18 {R : Type*} [CommRing R] (u : R) : R := u ^ 6 - u ^ 3 + 1
def pBLS18_3 {R : Type*} [CommRing R] (u : R) : R := (u - 1) ^ 2 * rBLS18 u + 3 * u
def betaBLS18_3 {R : Type*} [CommRing R] (u : R) : R :=
  u ^ 7 - 3 * u ^ 6 + 4 * u ^ 5 - 5 * u ^ 4 + 4 * u ^ 3 - 2 * u ^ 2 + 3 * u - 2

/-- Universal `BLS18` (`k = 18, j = 0`) Cornacchia, Closed-Form Degree-7 CM Cube Root, `Φ_18(p)`
    Divisibility, and Optimal GLV Short Basis Theorem over ANY `CommRing R`. -/
theorem universal_bls18_cm_and_glv {R : Type*} [CommRing R] (u : R) :
    (12 * pBLS18_3 u = 9 * (u + 1) ^ 2 + 3 * ((u - 1) * (2 * u ^ 3 - 1)) ^ 2) ∧
    (betaBLS18_3 u ^ 2 + 3 * betaBLS18_3 u + 9 =
      (u ^ 6 - 4 * u ^ 5 + 8 * u ^ 4 - 13 * u ^ 3 + 14 * u ^ 2 - 10 * u + 7) * pBLS18_3 u) ∧
    (rBLS18 u ∣ (pBLS18_3 u ^ 6 - 27 * pBLS18_3 u ^ 3 + 729)) ∧
    ((-u ^ 3) ^ 2 + (-u ^ 3) + 1 = rBLS18 u) ∧
    (u ^ 3 * (1 - u ^ 3) - 1 * 1 = -rBLS18 u ∧ u ^ 3 + (-u ^ 3) * 1 = 0 ∧ 1 + (-u ^ 3) * (1 - u ^ 3) = rBLS18 u) := by
  refine ⟨by unfold pBLS18_3 rBLS18; ring, by unfold betaBLS18_3 pBLS18_3 rBLS18; ring, ?_,
    by unfold rBLS18; ring, ⟨by unfold rBLS18; ring, by ring, by unfold rBLS18; ring⟩⟩
  set r := rBLS18 u
  set A := (u - 1) ^ 2
  have hp : pBLS18_3 u = A * r + 3 * u := rfl
  have hphi : (3 * u) ^ 6 - 27 * (3 * u) ^ 3 + 729 = 729 * r := by unfold r rBLS18; ring
  refine ⟨A ^ 6 * r ^ 5 + 18 * u * A ^ 5 * r ^ 4 + 135 * u ^ 2 * A ^ 4 * r ^ 3 +
    540 * u ^ 3 * A ^ 3 * r ^ 2 + 1215 * u ^ 4 * A ^ 2 * r + 1458 * u ^ 5 * A -
    27 * (A ^ 3 * r ^ 2 + 9 * u * A ^ 2 * r + 27 * u ^ 2 * A) + 729, ?_⟩
  calc pBLS18_3 u ^ 6 - 27 * pBLS18_3 u ^ 3 + 729
      = (A * r + 3 * u) ^ 6 - 27 * (A * r + 3 * u) ^ 3 + 729 := by rw [hp]
    _ = r * (A ^ 6 * r ^ 5 + 18 * u * A ^ 5 * r ^ 4 + 135 * u ^ 2 * A ^ 4 * r ^ 3 +
          540 * u ^ 3 * A ^ 3 * r ^ 2 + 1215 * u ^ 4 * A ^ 2 * r + 1458 * u ^ 5 * A -
          27 * (A ^ 3 * r ^ 2 + 9 * u * A ^ 2 * r + 27 * u ^ 2 * A)) +
        ((3 * u) ^ 6 - 27 * (3 * u) ^ 3 + 729) := by ring
    _ = r * (A ^ 6 * r ^ 5 + 18 * u * A ^ 5 * r ^ 4 + 135 * u ^ 2 * A ^ 4 * r ^ 3 +
          540 * u ^ 3 * A ^ 3 * r ^ 2 + 1215 * u ^ 4 * A ^ 2 * r + 1458 * u ^ 5 * A -
          27 * (A ^ 3 * r ^ 2 + 9 * u * A ^ 2 * r + 27 * u ^ 2 * A)) + 729 * r := by rw [hphi]
    _ = r * (A ^ 6 * r ^ 5 + 18 * u * A ^ 5 * r ^ 4 + 135 * u ^ 2 * A ^ 4 * r ^ 3 +
          540 * u ^ 3 * A ^ 3 * r ^ 2 + 1215 * u ^ 4 * A ^ 2 * r + 1458 * u ^ 5 * A -
          27 * (A ^ 3 * r ^ 2 + 9 * u * A ^ 2 * r + 27 * u ^ 2 * A) + 729) := by ring

end B22D_2
