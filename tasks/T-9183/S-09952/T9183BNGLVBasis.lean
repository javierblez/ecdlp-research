import Mathlib.Tactic

/-!
# T-9183 (`ECDLP.R417J0.H3`): Barreto-Naehrig `j = 0` GLV eigenvalue `λ(u)` and closed-form `ℤ[ω]` short basis

Standalone zero-sorry Lean 4 + Mathlib formalization over arbitrary commutative rings `[CommRing R]`.
-/

namespace ECDLP.R417J0

section BNGLVBasis

/-- Barreto-Naehrig prime group-order polynomial `r(u) = 36u^4 + 36u^3 + 18u^2 + 6u + 1`. -/
def bnR3 {R : Type*} [CommRing R] (u : R) : R :=
  36 * u ^ 4 + 36 * u ^ 3 + 18 * u ^ 2 + 6 * u + 1

/-- Barreto-Naehrig GLV endomorphism eigenvalue `λ(u) = 36u^3 + 18u^2 + 6u + 1`. -/
def bnLam {R : Type*} [CommRing R] (u : R) : R :=
  36 * u ^ 3 + 18 * u ^ 2 + 6 * u + 1

/-- First coordinate of GLV short basis vector `v₁`: `6u^2 + 2u`. -/
def glvV1a {R : Type*} [CommRing R] (u : R) : R :=
  6 * u ^ 2 + 2 * u

/-- Second coordinate of GLV short basis vector `v₁`: `6u^2 + 4u + 1`. -/
def glvV1b {R : Type*} [CommRing R] (u : R) : R :=
  6 * u ^ 2 + 4 * u + 1

/-- First coordinate of GLV short basis vector `v₂`: `6u^2 + 4u + 1`. -/
def glvV2a {R : Type*} [CommRing R] (u : R) : R :=
  6 * u ^ 2 + 4 * u + 1

/-- Second coordinate of GLV short basis vector `v₂`: `2u + 1`. -/
def glvV2b {R : Type*} [CommRing R] (u : R) : R :=
  2 * u + 1

/-- Eisenstein `ℤ[ω]` norm `N(a + bω) = a^2 - a*b + b^2` (for `ω^2 + ω + 1 = 0`). -/
def eisenNormGLV {R : Type*} [CommRing R] (a b : R) : R :=
  a ^ 2 - a * b + b ^ 2

/-- Eigenvalue cyclotomic identity: `λ(u)^2 + λ(u) + 1 = 3*(12u^2 + 1)*r(u)`. -/
theorem bn_glv_eigenvalue_eq {R : Type*} [CommRing R] (u : R) :
    bnLam u ^ 2 + bnLam u + 1 = 3 * (12 * u ^ 2 + 1) * bnR3 u := by
  unfold bnLam bnR3
  ring

/-- Exact lattice membership for `v₁`: `(6u^2 + 2u) + (6u^2 + 4u + 1)*λ(u) = (6u + 1)*r(u)`. -/
theorem bn_glv_v1_mem {R : Type*} [CommRing R] (u : R) :
    glvV1a u + glvV1b u * bnLam u = (6 * u + 1) * bnR3 u := by
  unfold glvV1a glvV1b bnLam bnR3
  ring

/-- Exact lattice membership for `v₂`: `(6u^2 + 4u + 1) + (2u + 1)*λ(u) = 2*r(u)`. -/
theorem bn_glv_v2_mem {R : Type*} [CommRing R] (u : R) :
    glvV2a u + glvV2b u * bnLam u = 2 * bnR3 u := by
  unfold glvV2a glvV2b bnLam bnR3
  ring

/-- Exact oriented determinants of the 2D GLV short basis `{v₁, v₂}`:
    `det(v₂, v₁) = r(u)` and `det(v₁, v₂) = -r(u)`. -/
theorem bn_glv_basis_det {R : Type*} [CommRing R] (u : R) :
    glvV2a u * glvV1b u - glvV2b u * glvV1a u = bnR3 u ∧
    glvV1a u * glvV2b u - glvV1b u * glvV2a u = -bnR3 u := by
  unfold glvV1a glvV1b glvV2a glvV2b bnR3
  exact ⟨by ring, by ring⟩

/-- Exact `ℤ[ω]`-norm of both short basis vectors `v₁` and `v₂` equals `r(u)`
    (since `v₂` is the Eisenstein unit associate `(-ω)*v₁`, and `v₁ - v₂` also has norm `r(u)`). -/
theorem bn_glv_basis_norms {R : Type*} [CommRing R] (u : R) :
    eisenNormGLV (glvV1a u) (glvV1b u) = bnR3 u ∧
    eisenNormGLV (glvV2a u) (glvV2b u) = bnR3 u ∧
    eisenNormGLV (glvV1a u - glvV2a u) (glvV1b u - glvV2b u) = bnR3 u := by
  unfold eisenNormGLV glvV1a glvV1b glvV2a glvV2b bnR3
  exact ⟨by ring, by ring, by ring⟩

/-- Universal GLV scalar-decomposition congruence identity:
    for any `k, b₁, b₂ ∈ R`, letting `k₁ = k - b₁*v₁a - b₂*v₂a` and `k₂ = -b₁*v₁b - b₂*v₂b`,
    we have `k₁ + k₂*λ(u) = k - (b₁*(6u + 1) + 2*b₂)*r(u)`. -/
theorem bn_glv_decomp_identity {R : Type*} [CommRing R] (u k b1 b2 : R) :
    (k - b1 * glvV1a u - b2 * glvV2a u) +
      (-b1 * glvV1b u - b2 * glvV2b u) * bnLam u =
    k - (b1 * (6 * u + 1) + 2 * b2) * bnR3 u := by
  have hv1 := bn_glv_v1_mem u
  have hv2 := bn_glv_v2_mem u
  linear_combination -b1 * hv1 - b2 * hv2

/-- Exact `ℤ` divisibility corollaries for `λ(u)` and lattice basis vectors `v₁, v₂`. -/
theorem bn_glv_dvd_int (u : ℤ) :
    bnR3 u ∣ (bnLam u ^ 2 + bnLam u + 1) ∧
    bnR3 u ∣ (glvV1a u + glvV1b u * bnLam u) ∧
    bnR3 u ∣ (glvV2a u + glvV2b u * bnLam u) := by
  refine ⟨⟨3 * (12 * u ^ 2 + 1), ?_⟩, ⟨6 * u + 1, ?_⟩, ⟨2, ?_⟩⟩
  · linear_combination bn_glv_eigenvalue_eq u
  · linear_combination bn_glv_v1_mem u
  · linear_combination bn_glv_v2_mem u

/--
**`ECDLP.R417J0.H3`**: Bundled universal Barreto-Naehrig GLV eigenvalue and closed-form
`ℤ[ω]` short-basis theorem over an arbitrary commutative ring `[CommRing R]`.
-/
theorem H3 {R : Type*} [CommRing R] (u : R) :
    bnLam u ^ 2 + bnLam u + 1 = 3 * (12 * u ^ 2 + 1) * bnR3 u ∧
    glvV1a u + glvV1b u * bnLam u = (6 * u + 1) * bnR3 u ∧
    glvV2a u + glvV2b u * bnLam u = 2 * bnR3 u ∧
    glvV2a u * glvV1b u - glvV2b u * glvV1a u = bnR3 u ∧
    eisenNormGLV (glvV1a u) (glvV1b u) = bnR3 u ∧
    eisenNormGLV (glvV2a u) (glvV2b u) = bnR3 u := by
  refine ⟨bn_glv_eigenvalue_eq u, bn_glv_v1_mem u, bn_glv_v2_mem u,
    (bn_glv_basis_det u).1, (bn_glv_basis_norms u).1, (bn_glv_basis_norms u).2.1⟩

end BNGLVBasis

end ECDLP.R417J0
