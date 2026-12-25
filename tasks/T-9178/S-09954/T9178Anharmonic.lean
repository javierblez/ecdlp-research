import Mathlib.Tactic

/-!
# T-9178 (`ECDLP.R395.H2`): S3 anharmonic invariance of Legendre j components

Standalone Lean 4 + Mathlib formalization over arbitrary commutative rings.
-/

namespace ECDLP.R395

/-- Homogeneous numerator component `P(u,v) = (u^2 - uv + v^2)^3`. -/
def jNum {R : Type*} [CommRing R] (u v : R) : R :=
  (u ^ 2 - u * v + v ^ 2) ^ 3

/-- Homogeneous denominator component `Q(u,v) = u^2 v^2 (u-v)^2`. -/
def jDen {R : Type*} [CommRing R] (u v : R) : R :=
  u ^ 2 * v ^ 2 * (u - v) ^ 2

/-- **`ECDLP.R395.H2`**: over any commutative ring the homogeneous
Legendre `j` components `P(u,v)` and `Q(u,v)` are strictly invariant
under the four `S_3` anharmonic generators
`(v-u,v)`, `(v,u)`, `(v,v-u)`, and `(u-v,-v)`. -/
theorem H2 {R : Type*} [CommRing R] :
    ∀ u v : R,
      jNum u v = jNum (v - u) v ∧
      jDen u v = jDen (v - u) v ∧
      jNum u v = jNum v u ∧
      jDen u v = jDen v u ∧
      jNum u v = jNum v (v - u) ∧
      jDen u v = jDen v (v - u) ∧
      jNum u v = jNum (u - v) (-v) ∧
      jDen u v = jDen (u - v) (-v) := by
  intro u v
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [jNum, jDen] <;> ring

end ECDLP.R395
