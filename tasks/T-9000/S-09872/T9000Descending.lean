import Mathlib.Tactic

/-!
# T-9000 (`ECDLP.R387.H3`): descending `j=0` 3-isogeny to
`(a', b') = (-480 c^2, 4048 c^3)` and `j(E') = -12288000`

Standalone Lean 4 + Mathlib formalization over any commutative ring.
-/

namespace ECDLP.R387

/-- Short Weierstrass 3-division polynomial `psi_3(x)` for
`y^2 = x^3 + a*x + b`. -/
def psi3 {R : Type*} [CommRing R] (a b x : R) : R :=
  3 * x ^ 4 + 6 * a * x ^ 2 + 12 * b * x - a ^ 2

/-- Velu codomain `a' = a - 10*(3r^2+a)` for a 3-torsion kernel `r`. -/
def veluAp {R : Type*} [CommRing R] (a r : R) : R :=
  a - 10 * (3 * r ^ 2 + a)

/-- Velu codomain `b' = b - 14*(2s^2 + r*(3r^2+a))` for a 3-torsion
point `(r,s)`. -/
def veluBp {R : Type*} [CommRing R] (a b r s : R) : R :=
  b - 14 * (2 * s ^ 2 + r * (3 * r ^ 2 + a))

/-- **`ECDLP.R387.H3`**: specializing to `a=0`, `r=-4c`, `b=16c^3`
(with `s^2 = (-4c)^3 + 16c^3`) gives `psi_3(r)=0`,
`a' = -480 c^2`, `b' = 4048 c^3`, discriminant
`4 a'^3 + 27 b'^2 = 62208 c^6`, and the cleared CM `j`-invariant identity
`1728 * (4 a'^3) = -12288000 * (4 a'^3 + 27 b'^2)`. -/
theorem H3 {R : Type*} [CommRing R] :
    ∀ (c s : R), s ^ 2 = (-4 * c) ^ 3 + 16 * c ^ 3 →
      psi3 0 (16 * c ^ 3) (-4 * c) = 0 ∧
      veluAp 0 (-4 * c) = -480 * c ^ 2 ∧
      veluBp 0 (16 * c ^ 3) (-4 * c) s = 4048 * c ^ 3 ∧
      let ap : R := -480 * c ^ 2
      let bp : R := 4048 * c ^ 3
      1728 * (4 * ap ^ 3) = -12288000 * (4 * ap ^ 3 + 27 * bp ^ 2) ∧
      4 * ap ^ 3 + 27 * bp ^ 2 = 62208 * c ^ 6 := by
  intro c s hs
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold psi3
    ring
  · unfold veluAp
    ring
  · unfold veluBp
    rw [hs]
    ring
  · ring
  · ring

end ECDLP.R387
