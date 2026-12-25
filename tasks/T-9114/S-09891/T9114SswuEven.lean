import Mathlib.Tactic

/-!
# T-9114 (`ECDLP.R389.H2`): SSWU evenness and `t -> 1/t` reciprocity

Standalone Lean 4 + Mathlib formalization over arbitrary commutative rings.
-/

namespace ECDLP.R389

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

/-- **`ECDLP.R389.H2`**: `X_1, X_2, W` are even in `u`, and satisfy the
cleared-denominator reciprocity
`(-B*(t^2+t+1))*W = X_2*A*(t+1)` with `t = Z*u^2`. -/
theorem H2 {R : Type*} [CommRing R] :
    (∀ (A B Z u : R),
      sX1 B Z (-u) = sX1 B Z u ∧
      sX2 B Z (-u) = sX2 B Z u ∧
      sW A Z (-u) = sW A Z u) ∧
    (∀ (A B Z u : R),
      let t : R := Z * u ^ 2
      (-B * (t ^ 2 + t + 1)) * sW A Z u =
        sX2 B Z u * A * (t + 1)) := by
  constructor
  · intro A B Z u
    refine ⟨?_, ?_, ?_⟩
    · unfold sX1 sD
      ring
    · unfold sX2 sX1 sD
      ring
    · unfold sW sD
      ring
  · intro A B Z u
    dsimp only
    simp only [sX2, sX1, sW, sD]
    ring

end ECDLP.R389
