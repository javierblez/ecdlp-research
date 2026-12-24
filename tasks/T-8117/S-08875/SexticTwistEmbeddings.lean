import Mathlib.Tactic

/-!
# T-8117: D-type and M-type sextic twist embeddings for `j = 0` pairing curves

Standalone Lean 4 + Mathlib formalization in namespace `ECDLP.R384J0` proving:
1. `ECDLP.R384J0.H1`: over any commutative ring `R`,
   - D-type exact polynomial identity modulo `w^6 - xi`:
     `(y' * w^3)^2 - ((x' * w^2)^3 + b) = (y'^2 - x'^3) * (w^6 - xi) + (xi * y'^2 - (xi * x'^3 + b))`,
   - M-type exact polynomial identity modulo `u^6 * xi - 1`:
     `(y' * u^3)^2 - ((x' * u^2)^3 + b) = u^6 * (y'^2 - (x'^3 + b * xi)) + b * (u^6 * xi - 1)`,
   - D-type and M-type curve-membership corollaries mapping `E'_D` and `E'_M` onto `E : y^2 = x^3 + b`.
2. `ECDLP.R384J0.sextic_twist_preserves_chord_addition`: proves that the scaling map
   `ψ(x, y) = (x * t^2, y * t^3)` preserves affine chord-and-tangent slopes (`λ ↦ λ * t`)
   and group addition coordinates `(x3, y3) ↦ (x3 * t^2, y3 * t^3)` as well as doubling
   tangent slopes (`2 * y * λ = 3 * x^2`).
3. `ECDLP.R384J0.sextic_twist_inverse_and_negation`: proves negation preservation
   `ψ(x', -y') = (x' * t^2, -(y' * t^3))` and exact inverse round-trip whenever `w * u = 1`.
4. `ECDLP.R384J0.sextic_twist_j0_automorphism_comm`: proves `ψ` commutes with the `j = 0`
   cube-root endomorphism `(x, y) ↦ (β * x, y)`.
-/

namespace ECDLP.R384J0

/-- **T-8117 target theorem `ECDLP.R384J0.H1`**:
Exact polynomial identities and modular curve-membership theorems for D-type
(`E'_D : xi * y'^2 = xi * x'^3 + b`, map `(x' * w^2, y' * w^3)` mod `w^6 - xi`)
and M-type (`E'_M : y'^2 = x'^3 + b * xi`, map `(x' * u^2, y' * u^3)` mod `u^6 * xi - 1`)
sextic twist embeddings onto `E : y^2 = x^3 + b`. -/
theorem H1 {R : Type*} [CommRing R] (x' y' b xi w u : R) :
    (y' * w ^ 3) ^ 2 - ((x' * w ^ 2) ^ 3 + b) =
      (y' ^ 2 - x' ^ 3) * (w ^ 6 - xi) + (xi * y' ^ 2 - (xi * x' ^ 3 + b)) ∧
    (y' * u ^ 3) ^ 2 - ((x' * u ^ 2) ^ 3 + b) =
      u ^ 6 * (y' ^ 2 - (x' ^ 3 + b * xi)) + b * (u ^ 6 * xi - 1) ∧
    (xi * y' ^ 2 = xi * x' ^ 3 + b → w ^ 6 = xi →
      (y' * w ^ 3) ^ 2 = (x' * w ^ 2) ^ 3 + b) ∧
    (y' ^ 2 = x' ^ 3 + b * xi → u ^ 6 * xi = 1 →
      (y' * u ^ 3) ^ 2 = (x' * u ^ 2) ^ 3 + b) := by
  refine ⟨by ring, by ring, ?_, ?_⟩
  · intro hD hw
    have hid : (y' * w ^ 3) ^ 2 - ((x' * w ^ 2) ^ 3 + b) =
        (y' ^ 2 - x' ^ 3) * (w ^ 6 - xi) + (xi * y' ^ 2 - (xi * x' ^ 3 + b)) := by ring
    rw [hw, hD] at hid
    linear_combination hid
  · intro hM hu
    have hid : (y' * u ^ 3) ^ 2 - ((x' * u ^ 2) ^ 3 + b) =
        u ^ 6 * (y' ^ 2 - (x' ^ 3 + b * xi)) + b * (u ^ 6 * xi - 1) := by ring
    rw [hM, hu] at hid
    linear_combination hid

/-- Group-homomorphism compatibility of the sextic twist embedding `ψ(x, y) = (x * t^2, y * t^3)`:
preserves both affine chord slopes (`y2 - y1 = lam * (x2 - x1)`) and doubling tangent slopes
(`2 * y1 * lam = 3 * x1^2`), scaling `lam ↦ lam * t`, and maps the resulting affine sum
`(x3, y3) = (lam^2 - x1 - x2, lam * (x1 - x3) - y1)` to `(x3 * t^2, y3 * t^3)`. -/
theorem sextic_twist_preserves_chord_addition {R : Type*} [CommRing R]
    (x1 y1 x2 y2 lam t : R) :
    let x3 : R := lam ^ 2 - x1 - x2
    let y3 : R := lam * (x1 - x3) - y1
    let lam' : R := lam * t
    (y2 - y1 = lam * (x2 - x1) →
      y2 * t ^ 3 - y1 * t ^ 3 = lam' * (x2 * t ^ 2 - x1 * t ^ 2)) ∧
    (2 * y1 * lam = 3 * x1 ^ 2 →
      2 * (y1 * t ^ 3) * lam' = 3 * (x1 * t ^ 2) ^ 2) ∧
    lam' ^ 2 - x1 * t ^ 2 - x2 * t ^ 2 = x3 * t ^ 2 ∧
    lam' * (x1 * t ^ 2 - x3 * t ^ 2) - y1 * t ^ 3 = y3 * t ^ 3 := by
  dsimp only
  refine ⟨?_, ?_, by ring, by ring⟩
  · intro hchord
    calc
      y2 * t ^ 3 - y1 * t ^ 3 = (y2 - y1) * t ^ 3 := by ring
      _ = (lam * (x2 - x1)) * t ^ 3 := by rw [hchord]
      _ = lam * t * (x2 * t ^ 2 - x1 * t ^ 2) := by ring
  · intro htan
    calc
      2 * (y1 * t ^ 3) * (lam * t) = (2 * y1 * lam) * t ^ 4 := by ring
      _ = (3 * x1 ^ 2) * t ^ 4 := by rw [htan]
      _ = 3 * (x1 * t ^ 2) ^ 2 := by ring

/-- Negation preservation and exact inverse round-trip for sextic twist embeddings:
when `w * u = 1`, `(x' * w^2) * u^2 = x'` and `(y' * w^3) * u^3 = y'`. -/
theorem sextic_twist_inverse_and_negation {R : Type*} [CommRing R]
    (x' y' w u : R) (hinv : w * u = 1) :
    (-y') * w ^ 3 = -(y' * w ^ 3) ∧
    (x' * w ^ 2) * u ^ 2 = x' ∧
    (y' * w ^ 3) * u ^ 3 = y' := by
  refine ⟨by ring, ?_, ?_⟩
  · calc
      (x' * w ^ 2) * u ^ 2 = x' * (w * u) ^ 2 := by ring
      _ = x' * 1 ^ 2 := by rw [hinv]
      _ = x' := by ring
  · calc
      (y' * w ^ 3) * u ^ 3 = y' * (w * u) ^ 3 := by ring
      _ = y' * 1 ^ 3 := by rw [hinv]
      _ = y' := by ring

/-- Equivariance of `ψ(x, y) = (x * t^2, y * t^3)` with the `j = 0` order-3 endomorphism
`φ(x, y) = (β * x, y)`. -/
theorem sextic_twist_j0_automorphism_comm {R : Type*} [CommRing R] (x' y' β t : R) :
    ((β * x') * t ^ 2, y' * t ^ 3) = (β * (x' * t ^ 2), y' * t ^ 3) := by
  congr 1
  ring

end ECDLP.R384J0
