import Mathlib.Tactic

namespace ECDLP.R400

/-!
# Kronecker Congruence and Fricke `X₀(2)` Parametrization of `Φ₂(X, Y)` (`ECDLP.R400.H2`)

Over an arbitrary commutative ring `[CommRing R]` (and `[Field K]` for affine
rational evaluations), we machine-check:
1. The exact integral Kronecker congruence
   `Φ₂(X, Y) - (X² - Y)(X - Y²) = 2 · Q(X, Y)` where `Q(X, Y) ∈ ℤ[X, Y]`.
2. The degree-4 homogenization `Φ₂ʰᵒᵐ(X, Y, Z)` of `Φ₂(X, Y)` and exact vanishing
   of the Fricke `X₀(2)` parametrization
   `Φ₂ʰᵒᵐ((τ + 16)³ τ, (τ + 256)³, τ²) = 0`.
3. The affine `[Field K]` corollary `Φ₂(j₁(τ), j₂(τ)) = 0` for `τ ≠ 0`, where
   `j₁(τ) = (τ + 16)³ / τ` and `j₂(τ) = (τ + 256)³ / τ²`, together with the
   Fricke involution `w₂(τ) = 4096 / τ` swapping `(j₁, j₂)`.
4. Exact CM specializations at `τ ∈ {-16, -64, 8, 64}` yielding the pairs
   `(0, 54000)`, `(1728, 1728)`, `(1728, 287496)`, and `(8000, 8000)`.
-/

/-- The classical level-2 modular polynomial `Φ₂(X, Y)`. -/
def phi2 {R : Type*} [CommRing R] (X Y : R) : R :=
  X ^ 3 + Y ^ 3 - X ^ 2 * Y ^ 2
    + 1488 * (X ^ 2 * Y + X * Y ^ 2)
    - 162000 * (X ^ 2 + Y ^ 2)
    + 40773375 * X * Y
    + 8748000000 * (X + Y)
    - 157464000000000

/-- Degree-4 homogenization `Φ₂ʰᵒᵐ(X, Y, Z) = Z⁴ Φ₂(X/Z, Y/Z)` of `Φ₂(X, Y)`. -/
def phi2Hom {R : Type*} [CommRing R] (X Y Z : R) : R :=
  (X ^ 3 + Y ^ 3) * Z
    - X ^ 2 * Y ^ 2
    + 1488 * (X ^ 2 * Y + X * Y ^ 2) * Z
    - 162000 * (X ^ 2 + Y ^ 2) * Z ^ 2
    + 40773375 * X * Y * Z ^ 2
    + 8748000000 * (X + Y) * Z ^ 3
    - 157464000000000 * Z ^ 4

/-- Explicit integral quotient polynomial for the Kronecker congruence mod 2. -/
def phi2KroneckerQuot {R : Type*} [CommRing R] (X Y : R) : R :=
  744 * (X ^ 2 * Y + X * Y ^ 2)
    - 81000 * (X ^ 2 + Y ^ 2)
    + 20386688 * X * Y
    + 4374000000 * (X + Y)
    - 78732000000000

/-- Exact integral Kronecker congruence:
    `Φ₂(X, Y) - (X² - Y)(X - Y²) = 2 · phi2KroneckerQuot X Y` over any `[CommRing R]`. -/
theorem phi2_kronecker_congruence {R : Type*} [CommRing R] (X Y : R) :
    phi2 X Y - (X ^ 2 - Y) * (X - Y ^ 2) = 2 * phi2KroneckerQuot X Y := by
  unfold phi2 phi2KroneckerQuot
  ring

/-- Homogenization scaling identity: `phi2Hom X Y 1 = phi2 X Y`. -/
theorem phi2Hom_one {R : Type*} [CommRing R] (X Y : R) :
    phi2Hom X Y 1 = phi2 X Y := by
  unfold phi2Hom phi2
  ring

/-- Degree-4 homogeneity of `phi2Hom`: `phi2Hom (s*X) (s*Y) (s*Z) = s⁴ * phi2Hom X Y Z`. -/
theorem phi2Hom_scale {R : Type*} [CommRing R] (s X Y Z : R) :
    phi2Hom (s * X) (s * Y) (s * Z) = s ^ 4 * phi2Hom X Y Z := by
  unfold phi2Hom
  ring

/-- Exact vanishing of `Φ₂ʰᵒᵐ` on the Fricke `X₀(2)` parametrization
    `(X, Y, Z) = ((τ + 16)³ τ, (τ + 256)³, τ²)` over any `[CommRing R]`. -/
theorem phi2Hom_x0_2 {R : Type*} [CommRing R] (t : R) :
    phi2Hom ((t + 16) ^ 3 * t) ((t + 256) ^ 3) (t ^ 2) = 0 := by
  unfold phi2Hom
  ring

/-- Exact affine `X₀(2)` parametrization over any `[Field K]`:
    for `τ ≠ 0`, `Φ₂((τ + 16)³ / τ, (τ + 256)³ / τ²) = 0`. -/
theorem phi2_x0_2_field {K : Type*} [Field K] {t : K} (ht : t ≠ 0) :
    phi2 ((t + 16) ^ 3 / t) ((t + 256) ^ 3 / t ^ 2) = 0 := by
  have hhom := phi2Hom_x0_2 t
  have ht8 : t ^ 8 ≠ 0 := pow_ne_zero 8 ht
  have hrel :
      t ^ 8 * phi2 ((t + 16) ^ 3 / t) ((t + 256) ^ 3 / t ^ 2) =
        phi2Hom ((t + 16) ^ 3 * t) ((t + 256) ^ 3) (t ^ 2) := by
    unfold phi2 phi2Hom
    field_simp [ht]
  rw [hhom] at hrel
  exact (mul_eq_zero.mp hrel).resolve_left ht8

/-- Fricke involution `w₂(τ) = 4096 / τ` swaps `j₁` and `j₂` over any `[Field K]`
    (when `4096 ≠ 0` and `τ ≠ 0`). -/
theorem x0_2_fricke_involution {K : Type*} [Field K] {t : K}
    (ht : t ≠ 0) (h2 : (2 : K) ≠ 0) :
    (((4096 / t) + 16) ^ 3 / (4096 / t) = (t + 256) ^ 3 / t ^ 2)
      ∧ (((4096 / t) + 256) ^ 3 / (4096 / t) ^ 2 = (t + 16) ^ 3 / t) := by
  have h4096 : (4096 : K) ≠ 0 := by
    have : (4096 : K) = (2 : K) ^ 12 := by norm_num
    rw [this]
    exact pow_ne_zero 12 h2
  constructor <;> (field_simp [ht, h4096]; ring)

/-- Exact cleared-denominator CM specializations of `(j₁(τ), j₂(τ))` over any `[CommRing R]`
    at `τ ∈ {-16, -64, 8, 64}` giving `(0, 54000)`, `(1728, 1728)`, `(1728, 287496)`,
    and `(8000, 8000)`. -/
theorem x0_2_cm_specializations_ring {R : Type*} [CommRing R] :
    (((-16 : R) + 16) ^ 3 = 0 * (-16 : R) ∧ ((-16 : R) + 256) ^ 3 = 54000 * (-16 : R) ^ 2)
      ∧ (((-64 : R) + 16) ^ 3 = 1728 * (-64 : R) ∧ ((-64 : R) + 256) ^ 3 = 1728 * (-64 : R) ^ 2)
      ∧ (((8 : R) + 16) ^ 3 = 1728 * (8 : R) ∧ ((8 : R) + 256) ^ 3 = 287496 * (8 : R) ^ 2)
      ∧ (((64 : R) + 16) ^ 3 = 8000 * (64 : R) ∧ ((64 : R) + 256) ^ 3 = 8000 * (64 : R) ^ 2) := by
  refine ⟨⟨by ring, by ring⟩, ⟨by ring, by ring⟩, ⟨by ring, by ring⟩, ⟨by ring, by ring⟩⟩

/-- Bundled milestone theorem `ECDLP.R400.H2`: integral Kronecker congruence mod 2 and
    exact vanishing of `Φ₂ʰᵒᵐ` on the Fricke `X₀(2)` parametrization over any `[CommRing R]`. -/
theorem ecdlp_r400_h2 {R : Type*} [CommRing R] (X Y t : R) :
    phi2 X Y - (X ^ 2 - Y) * (X - Y ^ 2) = 2 * phi2KroneckerQuot X Y
      ∧ phi2Hom ((t + 16) ^ 3 * t) ((t + 256) ^ 3) (t ^ 2) = 0 := by
  exact ⟨phi2_kronecker_congruence X Y, phi2Hom_x0_2 t⟩

end ECDLP.R400
