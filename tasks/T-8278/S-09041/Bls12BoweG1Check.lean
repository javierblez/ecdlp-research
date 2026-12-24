import Mathlib.Tactic

/-!
# T-8278: Bowe's BLS12 G₁ Fast Subgroup Check Eigenvalues & Eisenstein Norm

Standalone Lean 4 + Mathlib formalization in namespace `ECDLP.R396J0`:
1. `H1` — over any commutative ring `R`, for `r(z) = z^4 - z^2 + 1`, proves:
   - `(-z^2)^2 + (-z^2) + 1 = r(z)`
   - `(z^2 - 1)^2 + (z^2 - 1) + 1 = r(z)`
   - `N(z^2, 1) = (z^2)^2 - z^2 + 1 = r(z)`.
2. `bowe_endomorphism_norm` — in any commutative ring with `φ^2 + φ + 1 = 0`, proves
   `(z^2 + φ) * (z^2 + φ^2) = z^4 - z^2 + 1` and `(z^2 + φ) * (z^2 - 1 - φ) = z^4 - z^2 + 1`.
3. `bowe_check_soundness` — in any additive commutative group `G` with an additive
   endomorphism `phi : G →+ G` satisfying `∀ P, phi (phi P) + phi P + P = 0`, proves
   unconditionally that `(z^2 : ℤ) • P + phi P = 0 → (z^4 - z^2 + 1 : ℤ) • P = 0`,
   establishing `ker([z^2] + φ) ⊆ E[r(z)]` (zero false positives).
4. `bowe_check_completeness` — if `phi P = (-z^2 : ℤ) • P`, then `(z^2 : ℤ) • P + phi P = 0`.
-/

namespace ECDLP.R396J0

/-- BLS12 subgroup-order polynomial `r(z) = z^4 - z^2 + 1`. -/
def bls12R {R : Type*} [CommRing R] (z : R) : R :=
  z ^ 4 - z ^ 2 + 1

/-- Eisenstein norm `N(u, v) = u^2 - u*v + v^2`. -/
def eisNorm {R : Type*} [CommRing R] (u v : R) : R :=
  u ^ 2 - u * v + v ^ 2

/-- **T-8278 target theorem `ECDLP.R396J0.H1`**: exact CM eigenvalue identities
`(-z^2)^2 + (-z^2) + 1 = r(z)`, `(z^2 - 1)^2 + (z^2 - 1) + 1 = r(z)`, and
Eisenstein norm `N(z^2, 1) = r(z)` over any commutative ring. -/
theorem H1 {R : Type*} [CommRing R] (z : R) :
    (-z ^ 2) ^ 2 + (-z ^ 2) + 1 = bls12R z ∧
    (z ^ 2 - 1) ^ 2 + (z ^ 2 - 1) + 1 = bls12R z ∧
    eisNorm (z ^ 2) 1 = bls12R z := by
  dsimp only [bls12R, eisNorm]
  refine ⟨by ring, by ring, by ring⟩

/-- Endomorphism-ring norm factorization: whenever `φ^2 + φ + 1 = 0`,
`(z^2 + φ) * (z^2 + φ^2) = r(z)` and `(z^2 + φ) * (z^2 - 1 - φ) = r(z)`. -/
theorem bowe_endomorphism_norm {R : Type*} [CommRing R] (z phi : R)
    (hphi : phi ^ 2 + phi + 1 = 0) :
    (z ^ 2 + phi) * (z ^ 2 + phi ^ 2) = bls12R z ∧
    (z ^ 2 + phi) * (z ^ 2 - 1 - phi) = bls12R z := by
  dsimp only [bls12R]
  constructor
  · linear_combination (z ^ 2 + phi - 1) * hphi
  · linear_combination (-1) * hphi

/-- Unconditional soundness of Bowe's fast `G_1` subgroup check in any additive
commutative group `G` with `φ^2 + φ + 1 = 0`: every point in `ker([z^2] + φ)` is
annihilated by `[r(z)]` (`ker([z^2] + φ) ⊆ E[r(z)]`). -/
theorem bowe_check_soundness {G : Type*} [AddCommGroup G]
    (phi : G →+ G) (hchar : ∀ Q : G, phi (phi Q) + phi Q + Q = 0)
    (z : ℤ) (P : G)
    (hcheck : (z ^ 2 : ℤ) • P + phi P = 0) :
    (bls12R z) • P = 0 := by
  have hphiP : phi P = (-(z ^ 2)) • P := by
    have h1 : phi P = -((z ^ 2) • P) := eq_neg_of_add_eq_zero_right hcheck
    simpa [neg_zsmul] using h1
  have hphi2P : phi (phi P) = (z ^ 4) • P := by
    rw [hphiP, map_zsmul, hphiP, smul_smul]
    congr 1
    ring
  have h0 := hchar P
  rw [hphi2P, hphiP] at h0
  dsimp only [bls12R]
  calc
    (z ^ 4 - z ^ 2 + 1) • P = (z ^ 4 + -(z ^ 2) + 1) • P := by rw [sub_eq_add_neg]
    _ = (z ^ 4) • P + (-(z ^ 2)) • P + (1 : ℤ) • P := by rw [add_zsmul, add_zsmul]
    _ = (z ^ 4) • P + (-(z ^ 2)) • P + P := by rw [one_zsmul]
    _ = 0 := h0

/-- Completeness of Bowe's fast `G_1` subgroup check: every point on which `φ` acts
with eigenvalue `-z^2` satisfies `[z^2] P + φ(P) = 0`. -/
theorem bowe_check_completeness {G : Type*} [AddCommGroup G]
    (phi : G →+ G) (z : ℤ) (P : G)
    (heig : phi P = (-(z ^ 2)) • P) :
    (z ^ 2 : ℤ) • P + phi P = 0 := by
  rw [heig, ← add_zsmul]
  have : z ^ 2 + -(z ^ 2) = 0 := by ring
  rw [this, zero_zsmul]

end ECDLP.R396J0
