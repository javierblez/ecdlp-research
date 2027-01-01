import Mathlib.Tactic

namespace ECDLP.R1022

variable {R : Type*} [CommRing R]

/-- Cleared-denominator x-coordinate numerator for affine chord addition. -/
def Nx (y1 y2 x1 x2 : R) : R :=
  (y2 - y1) ^ 2 - (x1 + x2) * (x2 - x1) ^ 2

/-- Cleared-denominator x-coordinate denominator. -/
def Dx (x1 x2 : R) : R :=
  (x2 - x1) ^ 2

/-- Cleared-denominator y-coordinate numerator for affine chord addition. -/
def Ny (y1 y2 x1 x2 : R) : R :=
  (y2 - y1) * (x1 * (x2 - x1) ^ 2 - Nx y1 y2 x1 x2) - y1 * (x2 - x1) ^ 3

/-- Cleared-denominator y-coordinate denominator. -/
def Dy (x1 x2 : R) : R :=
  (x2 - x1) ^ 3

/-- From `β^2 + β + 1 = 0` one obtains `β^3 = 1`. -/
theorem beta_cube_eq_one {R : Type*} [CommRing R] (β : R)
    (h : β ^ 2 + β + 1 = 0) : β ^ 3 = 1 := by
  have h' : (β - 1) * (β ^ 2 + β + 1) = β ^ 3 - 1 := by ring
  rw [h] at h'
  have : β ^ 3 - 1 = 0 := by simpa using h'.symm
  exact sub_eq_zero.mp this

/-- The cleared x-numerator is exactly φ-invariant under
`(x1, x2) ↦ (β*x1, β*x2)` when `β^2 + β + 1 = 0`. -/
theorem Nx_phi_invariant {R : Type*} [CommRing R] (β : R)
    (hβ : β ^ 2 + β + 1 = 0) (y1 y2 x1 x2 : R) :
    Nx y1 y2 (β * x1) (β * x2) = Nx y1 y2 x1 x2 := by
  have hβ3 : β ^ 3 = 1 := beta_cube_eq_one β hβ
  unfold Nx
  have hdiff : (β * x2 - β * x1) ^ 2 = β ^ 2 * (x2 - x1) ^ 2 := by ring
  have hsum : (β * x1 + β * x2) * (β * x2 - β * x1) ^ 2
      = (x1 + x2) * (x2 - x1) ^ 2 := by
    rw [show β * x1 + β * x2 = β * (x1 + x2) by ring, hdiff]
    rw [show β * (x1 + x2) * (β ^ 2 * (x2 - x1) ^ 2)
        = β ^ 3 * ((x1 + x2) * (x2 - x1) ^ 2) by ring, hβ3]
    ring
  rw [hsum]

/-- The cleared x-denominator scales by exactly `β^2`. -/
theorem Dx_phi_scaling {R : Type*} [CommRing R] (β : R)
    (hβ : β ^ 2 + β + 1 = 0) (x1 x2 : R) :
    Dx (β * x1) (β * x2) = β ^ 2 * Dx x1 x2 := by
  unfold Dx
  rw [show β * x2 - β * x1 = β * (x2 - x1) by ring]
  ring

/-- The cleared y-numerator is exactly φ-invariant. -/
theorem Ny_phi_invariant {R : Type*} [CommRing R] (β : R)
    (hβ : β ^ 2 + β + 1 = 0) (y1 y2 x1 x2 : R) :
    Ny y1 y2 (β * x1) (β * x2) = Ny y1 y2 x1 x2 := by
  have hβ3 : β ^ 3 = 1 := beta_cube_eq_one β hβ
  have hinner : β * x1 * (β * x2 - β * x1) ^ 2
      = x1 * (x2 - x1) ^ 2 := by
    rw [show β * x2 - β * x1 = β * (x2 - x1) by ring]
    rw [show β * x1 * (β * (x2 - x1)) ^ 2
        = β ^ 3 * (x1 * (x2 - x1) ^ 2) by ring, hβ3]
    ring
  have hcube : (β * x2 - β * x1) ^ 3 = (x2 - x1) ^ 3 := by
    rw [show β * x2 - β * x1 = β * (x2 - x1) by ring]
    rw [show (β * (x2 - x1)) ^ 3 = β ^ 3 * (x2 - x1) ^ 3 by ring, hβ3]
    ring
  unfold Ny
  rw [hinner, hcube, Nx_phi_invariant β hβ y1 y2 x1 x2]

/-- The cleared y-denominator is exactly φ-invariant. -/
theorem Dy_phi_invariant {R : Type*} [CommRing R] (β : R)
    (hβ : β ^ 2 + β + 1 = 0) (x1 x2 : R) :
    Dy (β * x1) (β * x2) = Dy x1 x2 := by
  have hβ3 : β ^ 3 = 1 := beta_cube_eq_one β hβ
  unfold Dy
  rw [show β * x2 - β * x1 = β * (x2 - x1) by ring]
  rw [show (β * (x2 - x1)) ^ 3 = β ^ 3 * (x2 - x1) ^ 3 by ring, hβ3]
  ring

variable {K : Type*} [Field K]

/-- x-coordinate of affine chord addition as a rational function. -/
def chordX (y1 y2 x1 x2 : K) : K :=
  Nx y1 y2 x1 x2 / Dx x1 x2

/-- y-coordinate of affine chord addition as a rational function. -/
def chordY (y1 y2 x1 x2 : K) : K :=
  Ny y1 y2 x1 x2 / Dy x1 x2

/-- The rational x-coordinate is φ-equivariant: `x3(φP1, φP2) = β * x3(P1, P2)`. -/
theorem chordX_phi (β : K) (hβ : β ^ 2 + β + 1 = 0) (hβ0 : β ≠ 0)
    (y1 y2 x1 x2 : K) :
    chordX y1 y2 (β * x1) (β * x2) = β * chordX y1 y2 x1 x2 := by
  unfold chordX
  rw [Nx_phi_invariant β hβ y1 y2 x1 x2,
      Dx_phi_scaling β hβ x1 x2]
  have hβ3 : β ^ 3 = 1 := beta_cube_eq_one β hβ
  field_simp [hβ0]
  rw [hβ3]
  ring

/-- The rational y-coordinate is φ-invariant:
`y3(φP1, φP2) = y3(P1, P2)`. -/
theorem chordY_phi (β : K) (hβ : β ^ 2 + β + 1 = 0)
    (y1 y2 x1 x2 : K) :
    chordY y1 y2 (β * x1) (β * x2) = chordY y1 y2 x1 x2 := by
  unfold chordY
  rw [Ny_phi_invariant β hβ y1 y2 x1 x2,
      Dy_phi_invariant β hβ x1 x2]

/-- The full `a = 0` affine chord-addition φ-equivariance statement
`(ECDLP.R1022.H1)`, including the cleared-denominator identities and the
induced rational x-equivariance and y-invariance. -/
def chord_phi_equivariance (K : Type*) [Field K] : Prop :=
  (∀ (β : K), β ^ 2 + β + 1 = 0 → ∀ (y1 y2 x1 x2 : K),
    Nx y1 y2 (β * x1) (β * x2) = Nx y1 y2 x1 x2) ∧
  (∀ (β : K), β ^ 2 + β + 1 = 0 → ∀ (x1 x2 : K),
    Dx (β * x1) (β * x2) = β ^ 2 * Dx x1 x2) ∧
  (∀ (β : K), β ^ 2 + β + 1 = 0 → ∀ (y1 y2 x1 x2 : K),
    Ny y1 y2 (β * x1) (β * x2) = Ny y1 y2 x1 x2) ∧
  (∀ (β : K), β ^ 2 + β + 1 = 0 → ∀ (x1 x2 : K),
    Dy (β * x1) (β * x2) = Dy x1 x2) ∧
  (∀ (β : K), β ^ 2 + β + 1 = 0 → β ≠ 0 → ∀ (y1 y2 x1 x2 : K),
    chordX y1 y2 (β * x1) (β * x2) = β * chordX y1 y2 x1 x2) ∧
  (∀ (β : K), β ^ 2 + β + 1 = 0 → ∀ (y1 y2 x1 x2 : K),
    chordY y1 y2 (β * x1) (β * x2) = chordY y1 y2 x1 x2)

/-- Machine-checked proof of `ECDLP.R1022.H1`: exact φ-invariance of
`N_x3`, `N_y3`, `D_y3`, exact `β^2`-scaling of `D_x3`, and the induced
rational x-equivariance / y-invariance. Zero `sorry`, zero custom axioms. -/
theorem H1_proof (K : Type*) [Field K] : chord_phi_equivariance K := by
  constructor
  · intro β hβ y1 y2 x1 x2
    exact Nx_phi_invariant β hβ y1 y2 x1 x2
  constructor
  · intro β hβ x1 x2
    exact Dx_phi_scaling β hβ x1 x2
  constructor
  · intro β hβ y1 y2 x1 x2
    exact Ny_phi_invariant β hβ y1 y2 x1 x2
  constructor
  · intro β hβ x1 x2
    exact Dy_phi_invariant β hβ x1 x2
  constructor
  · intro β hβ hβ0 y1 y2 x1 x2
    exact chordX_phi β hβ hβ0 y1 y2 x1 x2
  · intro β hβ y1 y2 x1 x2
    exact chordY_phi β hβ y1 y2 x1 x2

end ECDLP.R1022