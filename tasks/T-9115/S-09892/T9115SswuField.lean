import Mathlib.Tactic

/-!
# T-9115 (`ECDLP.R389.H3`): affine `[Field K]` SSWU twist pairing and
NIST P-256 (`A = -3`) closed form

Standalone Lean 4 + Mathlib formalization over arbitrary fields and rings.
-/

namespace ECDLP.R389

/-- Homogenized cubic `G_A,B(X,W) = X^3 + A*X*W^2 + B*W^3`. -/
def G {R : Type*} [CommRing R] (A B X W : R) : R :=
  X ^ 3 + A * X * W ^ 2 + B * W ^ 3

/-- Affine curve polynomial `g_A,B(x) = x^3 + A*x + B`. -/
def g {K : Type*} [Field K] (A B x : K) : K :=
  x ^ 3 + A * x + B

/-- `D = t^2 + t` with `t = Z * u^2` for SSWU. -/
def sD {R : Type*} [CommRing R] (Z u : R) : R :=
  (Z * u ^ 2) ^ 2 + Z * u ^ 2

/-- Homogenized SSWU numerator `X_1 = -B*(D+1)`. -/
def sX1 {R : Type*} [CommRing R] (B Z u : R) : R :=
  -(B * (sD Z u + 1))

/-- Homogenized SSWU numerator `X_2 = Z*u^2*X_1`. -/
def sX2 {R : Type*} [CommRing R] (B Z u : R) : R :=
  (Z * u ^ 2) * sX1 B Z u

/-- Homogenized SSWU denominator `W = A*D`. -/
def sW {R : Type*} [CommRing R] (A Z u : R) : R :=
  A * sD Z u

/-- NIST `A = -3` closed form over any commutative ring:
`G_{-3,B}(X_1,W) = -B*(B^2*(D+1)^3 - 27*D^2)`. -/
theorem nist_A_minus3_closed_form {R : Type*} [CommRing R] (B Z u : R) :
    let t : R := Z * u ^ 2
    let D : R := t ^ 2 + t
    G (-3) B (sX1 B Z u) (sW (-3) Z u) =
      -B * (B ^ 2 * (D + 1) ^ 3 - 27 * D ^ 2) := by
  intro t D
  unfold G sX1 sW sD
  ring

/-- **`ECDLP.R389.H3`**:
1. over any field and `W != 0`, the affine SSWU identity
   `g(x_2) = Z^3*u^6*g(x_1)` holds;
2. over any field, for `A = -3`, the NIST closed form
   `G(X_1,W) = -B*(B^2*(D+1)^3 - 27*D^2)` holds. -/
theorem H3 {K : Type*} [Field K] :
    (∀ (A B Z u : K), sW A Z u ≠ 0 →
      g A B (sX2 B Z u / sW A Z u) =
        Z ^ 3 * u ^ 6 * g A B (sX1 B Z u / sW A Z u)) ∧
    (∀ (B Z u : K),
      let t : K := Z * u ^ 2
      let D : K := t ^ 2 + t
      G (-3) B (sX1 B Z u) (sW (-3) Z u) =
        -B * (B ^ 2 * (D + 1) ^ 3 - 27 * D ^ 2)) := by
  constructor
  · intro A B Z u hW
    have hW0 : sW A Z u ≠ 0 := hW
    have hGpair : G A B (sX2 B Z u) (sW A Z u) =
        Z ^ 3 * u ^ 6 * G A B (sX1 B Z u) (sW A Z u) := by
      unfold G sX2 sX1 sW sD
      ring
    have hg1 : g A B (sX2 B Z u / sW A Z u) =
        G A B (sX2 B Z u) (sW A Z u) / (sW A Z u) ^ 3 := by
      unfold g G
      field_simp [hW0]
    have hg2 : g A B (sX1 B Z u / sW A Z u) =
        G A B (sX1 B Z u) (sW A Z u) / (sW A Z u) ^ 3 := by
      unfold g G
      field_simp [hW0]
    rw [hg1, hg2, hGpair]
    field_simp [hW0]
  · intro B Z u
    exact nist_A_minus3_closed_form B Z u

end ECDLP.R389
