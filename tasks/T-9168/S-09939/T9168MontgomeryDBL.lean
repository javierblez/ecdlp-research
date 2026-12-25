import Mathlib.Tactic

/-!
# T-9168 (`ECDLP.R394.H1`): Montgomery xDBL factorization and torsion collapse

Standalone Lean 4 + Mathlib formalization over arbitrary commutative rings.
-/

namespace ECDLP.R394

/-- Projective doubling X coordinate `(X+Z)^2 (X-Z)^2`. -/
def xdblX {R : Type*} [CommRing R] (X Z : R) : R :=
  (X + Z) ^ 2 * (X - Z) ^ 2

/-- Denominator `W*(4V + (A+2)W)` which equals `4 Z_{2P}`. -/
def xdblZ4 {R : Type*} [CommRing R] (A X Z : R) : R :=
  let U := (X + Z) ^ 2
  let V := (X - Z) ^ 2
  let W := U - V
  W * (4 * V + (A + 2) * W)

/-- Projective doubling Z coordinate (without factor 1/4) `4 X Z (X^2+AXZ+Z^2)`. -/
def xdblZ {R : Type*} [CommRing R] (A X Z : R) : R :=
  4 * X * Z * (X ^ 2 + A * X * Z + Z ^ 2)

/-- **`ECDLP.R394.H1`**:
1. `X_{2P} = U V = (X^2-Z^2)^2`;
2. `4 Z_{2P} = W(4V+(A+2)W) = 16 X Z (X^2+AXZ+Z^2)`;
3. cleared-denominator affine tangent doubling identity
   `B(3x^2+2Ax+1)^2 - (A+2x)(4B^2 y^2) = B(x^2-1)^2` on the curve;
4. 4-torsion collapse `X_{2P}(+-Z,Z)=0` and 2-torsion collapse
   `Z_{2P}(0,Z)=0`. -/
theorem H1 {R : Type*} [CommRing R] :
    (∀ A X Z : R,
      xdblX X Z = (X ^ 2 - Z ^ 2) ^ 2 ∧
      xdblZ4 A X Z = 16 * X * Z * (X ^ 2 + A * X * Z + Z ^ 2) ∧
      4 * xdblZ A X Z =
        16 * X * Z * (X ^ 2 + A * X * Z + Z ^ 2)) ∧
    (∀ A B x y : R, B * y ^ 2 = x ^ 3 + A * x ^ 2 + x →
      B * (3 * x ^ 2 + 2 * A * x + 1) ^ 2 -
          (A + 2 * x) * (4 * B ^ 2 * y ^ 2) =
        B * (x ^ 2 - 1) ^ 2) ∧
    (∀ A Z : R,
      xdblX Z Z = 0 ∧ xdblX (-Z) Z = 0 ∧ xdblZ A 0 Z = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro A X Z
    refine ⟨?_, ?_, ?_⟩
    · unfold xdblX; ring
    · unfold xdblZ4; ring
    · unfold xdblZ; ring
  · intro A B x y h
    linear_combination -4 * B * (A + 2 * x) * h
  · intro A Z
    refine ⟨?_, ?_, ?_⟩
    · unfold xdblX; ring
    · unfold xdblX; ring
    · unfold xdblZ; ring

end ECDLP.R394
