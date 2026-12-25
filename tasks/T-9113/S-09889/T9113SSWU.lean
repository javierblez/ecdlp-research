import Mathlib.Tactic

/-!
# T-9113 (`ECDLP.R389.H1`): SSWU Homogenized Twist-Pairing & Closed Form

Machine-checked Lean 4 formalization over arbitrary `[CommRing R]` (and field-level
corollaries over `[Field K]`) of the Simplified Shallue–van de Woestijne–Ulas (SSWU,
RFC 9380 §6.6.2) homogenized identities:
- `G(X_2, W) = Z^3 * u^6 * G(X_1, W)`
- `G(X_1, W) = -B * (B^2 * (D + 1)^3 + A^3 * D^2)`
where `G(X, W) = X^3 + A*X*W^2 + B*W^3`, `D = Z^2*u^4 + Z*u^2`,
`X_1 = -B*(D + 1)`, `X_2 = Z*u^2*X_1`, and `W = A*D`.
-/

namespace ECDLP.R389

/-- Homogenized short-Weierstrass cubic `G(X, W) = X^3 + A*X*W^2 + B*W^3`. -/
def G {R : Type*} [CommRing R] (A B X W : R) : R :=
  X ^ 3 + A * X * W ^ 2 + B * W ^ 3

/-- SSWU auxiliary polynomial `D = Z^2 * u^4 + Z * u^2`. -/
def sswuD {R : Type*} [CommRing R] (Z u : R) : R :=
  Z ^ 2 * u ^ 4 + Z * u ^ 2

/-- SSWU first homogenized candidate `X_1 = -B * (D + 1)`. -/
def sswuX1 {R : Type*} [CommRing R] (B Z u : R) : R :=
  -B * (sswuD Z u + 1)

/-- SSWU second homogenized candidate `X_2 = Z * u^2 * X_1`. -/
def sswuX2 {R : Type*} [CommRing R] (B Z u : R) : R :=
  Z * u ^ 2 * sswuX1 B Z u

/-- SSWU shared denominator `W = A * D`. -/
def sswuW {R : Type*} [CommRing R] (A Z u : R) : R :=
  A * sswuD Z u

/-- **`ECDLP.R389.H1`**: Over any commutative ring `R`, the homogenized SSWU candidates
`X_1 = -B(D + 1)`, `X_2 = Z u^2 X_1`, `W = A D` (`D = Z^2 u^4 + Z u^2`) satisfy:
1. Twist-pairing identity: `G(X_2, W) = Z^3 * u^6 * G(X_1, W)`;
2. Closed-form factorization: `G(X_1, W) = -B * (B^2 * (D + 1)^3 + A^3 * D^2)`. -/
theorem H1 {R : Type*} [CommRing R] (A B Z u : R) :
    let D := sswuD Z u
    let X1 := sswuX1 B Z u
    let X2 := sswuX2 B Z u
    let W := sswuW A Z u
    G A B X2 W = Z ^ 3 * u ^ 6 * G A B X1 W ∧
    G A B X1 W = -B * (B ^ 2 * (D + 1) ^ 3 + A ^ 3 * D ^ 2) := by
  dsimp only [G, sswuD, sswuX1, sswuX2, sswuW]
  exact ⟨by ring, by ring⟩

/-- Even symmetry in `u`: all SSWU homogenized quantities depend only on `u^2`. -/
theorem H1_even_symmetry {R : Type*} [CommRing R] (A B Z u : R) :
    sswuD Z (-u) = sswuD Z u ∧
    sswuX1 B Z (-u) = sswuX1 B Z u ∧
    sswuX2 B Z (-u) = sswuX2 B Z u ∧
    sswuW A Z (-u) = sswuW A Z u := by
  dsimp only [sswuD, sswuX1, sswuX2, sswuW]
  exact ⟨by ring, by ring, by ring, by ring⟩

/-- Product twist-pairing corollary over any commutative ring:
`G(X_1, W) * G(X_2, W) = Z * (Z * u^3 * G(X_1, W))^2`. -/
theorem H1_product_twist {R : Type*} [CommRing R] (A B Z u : R) :
    G A B (sswuX1 B Z u) (sswuW A Z u) * G A B (sswuX2 B Z u) (sswuW A Z u) =
      Z * (Z * u ^ 3 * G A B (sswuX1 B Z u) (sswuW A Z u)) ^ 2 := by
  have h := (H1 A B Z u).1
  rw [h]
  ring

/-- Affine short-Weierstrass right-hand side `g(x) = x^3 + A*x + B`. -/
def affineG {K : Type*} [Field K] (A B x : K) : K :=
  x ^ 3 + A * x + B

/-- Field-level affine SSWU twist-pairing & closed form whenever `A ≠ 0` and `D ≠ 0`. -/
theorem H1_affine {K : Type*} [Field K] (A B Z u : K)
    (hA : A ≠ 0) (hD : sswuD Z u ≠ 0) :
    let x1 := sswuX1 B Z u / sswuW A Z u
    let x2 := sswuX2 B Z u / sswuW A Z u
    x2 = Z * u ^ 2 * x1 ∧
    affineG A B x2 = Z ^ 3 * u ^ 6 * affineG A B x1 ∧
    affineG A B x1 =
      -B * (B ^ 2 * (sswuD Z u + 1) ^ 3 + A ^ 3 * (sswuD Z u) ^ 2) / (sswuW A Z u) ^ 3 := by
  have hW : sswuW A Z u ≠ 0 := mul_ne_zero hA hD
  have h1 := H1 A B Z u
  have hrel1 : affineG A B (sswuX1 B Z u / sswuW A Z u) =
      G A B (sswuX1 B Z u) (sswuW A Z u) / (sswuW A Z u) ^ 3 := by
    unfold affineG G
    field_simp [hW]
  have hrel2 : affineG A B (sswuX2 B Z u / sswuW A Z u) =
      G A B (sswuX2 B Z u) (sswuW A Z u) / (sswuW A Z u) ^ 3 := by
    unfold affineG G
    field_simp [hW]
  refine ⟨?_, ?_, ?_⟩
  · unfold sswuX2
    ring
  · rw [hrel1, hrel2, h1.1]
    ring
  · rw [hrel1, h1.2]

/-- Exceptional-branch identity (`D = 0`, i.e., `u = 0` or `Z * u^2 = -1`):
`W = 0`, `X_1 = -B`, and the RFC 9380 fallback `x_exc = B / (Z * A)` satisfies
`G(B, Z * A) = B * (B^2 + A^3 * Z^2 * (Z + 1))`. -/
theorem H1_exceptional_branch {R : Type*} [CommRing R] (A B Z u : R)
    (hD : sswuD Z u = 0) :
    sswuW A Z u = 0 ∧
    sswuX1 B Z u = -B ∧
    G A B B (Z * A) = B * (B ^ 2 + A ^ 3 * Z ^ 2 * (Z + 1)) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold sswuW; rw [hD, mul_zero]
  · unfold sswuX1; rw [hD]; ring
  · unfold G; ring

end ECDLP.R389
