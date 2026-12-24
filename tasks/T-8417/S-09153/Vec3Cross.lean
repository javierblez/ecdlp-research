import Mathlib.Tactic

/-!
# Proposal companion: 3D cross product, Lagrange identity, and vector triple product

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, or custom syntax) for vectors in `R^3` over
a commutative ring `R`.
-/

namespace ECDLP.Vec3Algebra

/-- Dot product in `R^3`. -/
def vdot {R : Type*} [CommRing R] (u v : R × R × R) : R :=
  u.1 * v.1 + u.2.1 * v.2.1 + u.2.2 * v.2.2

/-- Cross product in `R^3`. -/
def vcross {R : Type*} [CommRing R]
    (u v : R × R × R) : R × R × R :=
  (u.2.1 * v.2.2 - u.2.2 * v.2.1,
   u.2.2 * v.1 - u.1 * v.2.2,
   u.1 * v.2.1 - u.2.1 * v.1)

/-- Squared Euclidean norm. -/
def sqnorm {R : Type*} [CommRing R] (u : R × R × R) : R :=
  vdot u u

/-- Scalar multiplication on `R^3`. -/
def vscale {R : Type*} [CommRing R] (s : R) (u : R × R × R) : R × R × R :=
  (s * u.1, s * u.2.1, s * u.2.2)

/-- Vector subtraction on `R^3`. -/
def vsub {R : Type*} [CommRing R]
    (u v : R × R × R) : R × R × R :=
  (u.1 - v.1, u.2.1 - v.2.1, u.2.2 - v.2.2)

/-- Cross product is anticommutative. -/
theorem vcross_anticomm {R : Type*} [CommRing R]
    (u v : R × R × R) :
    vcross u v = vscale (-1) (vcross v u) := by
  apply Prod.ext
  · dsimp only [vcross, vscale]
    ring
  apply Prod.ext
  · dsimp only [vcross, vscale]
    ring
  · dsimp only [vcross, vscale]
    ring

/-- **Lagrange identity:** `|u x v|^2 + (u . v)^2 = |u|^2 |v|^2`. -/
theorem lagrange_cross {R : Type*} [CommRing R]
    (u v : R × R × R) :
    sqnorm (vcross u v) + (vdot u v) ^ 2 = sqnorm u * sqnorm v := by
  dsimp only [sqnorm, vdot, vcross]
  ring

/-- Vector triple product expansion:
`u x (v x w) = (u.w) v - (u.v) w`. -/
theorem vector_triple {R : Type*} [CommRing R]
    (u v w : R × R × R) :
    vcross u (vcross v w) =
      vsub (vscale (vdot u w) v) (vscale (vdot u v) w) := by
  apply Prod.ext
  · dsimp only [vcross, vsub, vscale, vdot]
    ring
  apply Prod.ext
  · dsimp only [vcross, vsub, vscale, vdot]
    ring
  · dsimp only [vcross, vsub, vscale, vdot]
    ring

/-- Scalar triple product is invariant under cyclic permutation of arguments. -/
theorem scalar_triple_cyclic {R : Type*} [CommRing R]
    (u v w : R × R × R) :
    vdot u (vcross v w) = vdot v (vcross w u) := by
  dsimp only [vdot, vcross]
  ring

end ECDLP.Vec3Algebra
