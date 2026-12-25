import Mathlib.Tactic

/-!
# T-8897 (`ECDLP.R416J0.H2`): KSS18 cube-Frobenius collapse and
cleared Phi_18 hard-part factorization

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms
only, no `native_decide`, `#` commands, attributes, or custom syntax) in
namespace `ECDLP.R416J0`.

For any commutative ring `R`, with
`r343(u) = u^6 + 37u^3 + 343` and
`p21(u) = u^8 + 5u^7 + 7u^6 + 37u^5 + 188u^4 + 259u^3 + 343u^2 +
1763u + 2401`, proves:
1. `u^3 (u^3+16)^3 + 343(u^3+18) = r343(u)(u^6+11u^3+18)`;
2. `w^2 - w + 1 = r343(u)` for `w = -(u^3+18)`;
3. under `21p = p21(u)`, with `A=7p`, `B=u(u^3+16)` and
   `Q3(p,u) = (u^2+5u+7)(A^2+AB+B^2)+3(u^6+11u^3+18)`,
   `3(343p^3 + 343(u^3+18)) = r343(u) Q3(p,u)` and
   `1029(p^6-p^3+1) = r343(u)(Q3(p,u)(p^3-u^3-19)+1029)`.
-/

namespace ECDLP.R416J0

/-- KSS18 order polynomial `r343(u) = u^6 + 37u^3 + 343`. -/
def r343 {R : Type*} [CommRing R] (u : R) : R :=
  u ^ 6 + 37 * u ^ 3 + 343

/-- KSS18 base-field polynomial `p21(u)` (degree 8). -/
def p21 {R : Type*} [CommRing R] (u : R) : R :=
  u ^ 8 + 5 * u ^ 7 + 7 * u ^ 6 + 37 * u ^ 5 + 188 * u ^ 4 +
    259 * u ^ 3 + 343 * u ^ 2 + 1763 * u + 2401

/-- Auxiliary cube-Frobenius quotient `Q3(p,u)`. -/
def Q3 {R : Type*} [CommRing R] (p u : R) : R :=
  let A := 7 * p
  let B := u * (u ^ 3 + 16)
  (u ^ 2 + 5 * u + 7) * (A ^ 2 + A * B + B ^ 2) +
    3 * (u ^ 6 + 11 * u ^ 3 + 18)

/-- (1) Exact cube-Frobenius collapse. -/
theorem cube_frobenius_collapse {R : Type*} [CommRing R] (u : R) :
    u ^ 3 * (u ^ 3 + 16) ^ 3 + 343 * (u ^ 3 + 18) =
      r343 u * (u ^ 6 + 11 * u ^ 3 + 18) := by
  unfold r343
  ring

/-- (2) Exact cyclotomic annihilation for `w = -(u^3 + 18)`. -/
theorem cyclotomic_annihilation {R : Type*} [CommRing R] (u : R) :
    let w := -(u ^ 3 + 18)
    w ^ 2 - w + 1 = r343 u := by
  intro w
  dsimp only [w]
  unfold r343
  ring

/-- (3a) Cleared cube-Frobenius relation under `21p = p21(u)`. -/
theorem cube_frobenius_relation {R : Type*} [CommRing R] (p u : R)
    (hp : 21 * p = p21 u) :
    3 * (343 * p ^ 3 + 343 * (u ^ 3 + 18)) =
      r343 u * Q3 p u := by
  unfold r343 p21 Q3 at *
  grind

/-- (3b) Exact cleared `Phi_18(p)` hard-part factorization under
`21p = p21(u)`. -/
theorem phi18_hard_part_factorization {R : Type*} [CommRing R] (p u : R)
    (hp : 21 * p = p21 u) :
    1029 * (p ^ 6 - p ^ 3 + 1) =
      r343 u * (Q3 p u * (p ^ 3 - u ^ 3 - 19) + 1029) := by
  unfold r343 p21 Q3 at *
  grind

/-- **T-8897 target theorem `ECDLP.R416J0.H2`**: packaged KSS18
cube-Frobenius collapse, cyclotomic annihilation, and cleared `Phi_18`
hard-part factorization over any commutative ring. -/
theorem H2 {R : Type*} [CommRing R] :
    (∀ u : R,
      u ^ 3 * (u ^ 3 + 16) ^ 3 + 343 * (u ^ 3 + 18) =
        r343 u * (u ^ 6 + 11 * u ^ 3 + 18)) ∧
    (∀ u : R,
      let w := -(u ^ 3 + 18)
      w ^ 2 - w + 1 = r343 u) ∧
    (∀ p u : R, 21 * p = p21 u →
      3 * (343 * p ^ 3 + 343 * (u ^ 3 + 18)) =
        r343 u * Q3 p u) ∧
    (∀ p u : R, 21 * p = p21 u →
      1029 * (p ^ 6 - p ^ 3 + 1) =
        r343 u * (Q3 p u * (p ^ 3 - u ^ 3 - 19) + 1029)) :=
  ⟨cube_frobenius_collapse, cyclotomic_annihilation,
   cube_frobenius_relation, phi18_hard_part_factorization⟩

end ECDLP.R416J0
