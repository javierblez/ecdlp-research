import Mathlib.Tactic.Ring

namespace B24H_1

def eAdd {R : Type*} [CommRing R] (x y : R × R) : R × R := (x.1 + y.1, x.2 + y.2)
def eNeg {R : Type*} [CommRing R] (x : R × R) : R × R := (-x.1, -x.2)
def eMul {R : Type*} [CommRing R] (x y : R × R) : R × R :=
  (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1 - x.2 * y.2)
def eNorm {R : Type*} [CommRing R] (x : R × R) : R := x.1 ^ 2 - x.1 * x.2 + x.2 ^ 2

/-- Eisenstein `G_3` & `G_6` Unit-Orbit Sum-Zero, Product-Power, and Constant-Norm Theorem over ANY `CommRing R`:
    1. `α + ω*α + ω^2*α = 0`.
    2. `α * (ω*α) * (ω^2*α) = α^3`.
    3. All 6 `G_6`-associates have identical norm `eNorm α`.
    4. Product of all 6 `G_6`-associates equals `-α^6`! -/
theorem eisenstein_g3_g6_orbit_laws {R : Type*} [CommRing R] (α : R × R) :
    let α1 := eMul (0, 1) α
    let α2 := eMul (-1, -1) α
    let α3 := eMul (eMul α α) α
    let α6 := eMul α3 α3
    (eAdd (eAdd α α1) α2 = (0, 0)) ∧
    (eMul (eMul α α1) α2 = α3) ∧
    (eNorm α1 = eNorm α ∧ eNorm α2 = eNorm α ∧ eNorm (eNeg α) = eNorm α ∧
     eNorm (eNeg α1) = eNorm α ∧ eNorm (eNeg α2) = eNorm α) ∧
    (eMul (eMul (eMul α α1) α2) (eMul (eMul (eNeg α) (eNeg α1)) (eNeg α2)) = eNeg α6) := by
  dsimp only
  refine ⟨?_, ?_, ⟨by unfold eNorm eMul; ring, by unfold eNorm eMul; ring,
    by unfold eNorm eNeg; ring, by unfold eNorm eNeg eMul; ring, by unfold eNorm eNeg eMul; ring⟩, ?_⟩
  · unfold eAdd eMul; apply Prod.ext <;> ring
  · unfold eMul; apply Prod.ext <;> ring
  · unfold eMul eNeg; apply Prod.ext <;> ring

end B24H_1
