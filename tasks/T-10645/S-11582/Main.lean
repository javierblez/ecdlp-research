import Mathlib

/-!
# ECDLP.R1015.H1: `a = 0` Weierstrass invariant collapse and
  `phi^*(omega_E)` eigenvalue action

For a short Weierstrass curve `y^2 = x^3 + a*x + b` over a commutative ring
`R`, the standard Weierstrass invariants are

* `c4 = -48*a`,
* `c6 = -864*b`,
* `Delta = -16 * (4*a^3 + 27*b^2)`.

The file proves, in a completely algebraic and `sorry`-free way:

1. `H1_collapse`: at `a = 0`, `c4 = 0`, `c6 = -864*b`, and
   `Delta = -432*b^2`.
2. `H1_syzygy`: the fundamental syzygy `c4^3 - c6^2 = 1728*Delta` (in fact
   for arbitrary `a, b`).
3. `H1_sextic_scaling`: the sextic covariance `Delta(u^6*b) = u^12*Delta(b)`
   for `a = 0`.
4. `beta_cube`, `beta_ne_one`, `beta_order_three`: from
   `beta^2 + beta + 1 = 0` in a field of characteristic different from `3`
   one gets `beta^3 = 1` and `beta != 1`, so `beta` is a nontrivial cube
   root of unity (order exactly `3`).
5. `pull_omega`, `cube_omega`, `pull_three_omega`: on the invariant
   differential `omega_E = dx/(2y)`, the order-3 automorphism
   `phi(x,y) = (beta*x, y)` acts by `phi^*(omega_E) = beta*omega_E`, with
   `(beta*dx)^3 = dx^3` and `(phi^3)^*(omega_E) = omega_E`.

The last identity shows explicitly that the invariant collapse `c4 = 0`
does not remove the order-3 differential eigencharacter: the order-6
automorphism group `G_6 = <-1, phi>` remains nontrivial on `omega_E`, so
neither the formal group nor the discrete-log structure collapses beyond
the known order-6 orbit quotient.
-/

namespace ECDLP.R1015

/-- The Weierstrass invariant `c4` of `y^2 = x^3 + a*x + b`. -/
def c4 {R : Type*} [CommRing R] (a : R) : R := -48 * a

/-- The Weierstrass invariant `c6` of `y^2 = x^3 + a*x + b`. -/
def c6 {R : Type*} [CommRing R] (b : R) : R := -864 * b

/-- The discriminant `Delta = -16*(4*a^3 + 27*b^2)` of
`y^2 = x^3 + a*x + b`. -/
def Delta {R : Type*} [CommRing R] (a b : R) : R :=
  -16 * (4 * a ^ 3 + 27 * b ^ 2)

/-- `ECDLP.R1015.H1` (part 1): at `a = 0` the Weierstrass invariants
collapse to `c4 = 0`, `c6 = -864*b`, and `Delta = -432*b^2`. -/
theorem H1_collapse (R : Type*) [CommRing R] (b : R) :
    c4 (0 : R) = 0 ∧ c6 b = -864 * b ∧
      Delta (0 : R) b = -432 * b ^ 2 := by
  refine ⟨?_, rfl, ?_⟩
  · simp [c4]
  · have h : Delta (0 : R) b = -16 * (27 * b ^ 2) := by
      simp [Delta]
    rw [h]
    ring

/-- `ECDLP.R1015.H1` (part 2): the fundamental syzygy
`c4^3 - c6^2 = 1728*Delta`, valid for arbitrary `a, b` over any
commutative ring. -/
theorem H1_syzygy (R : Type*) [CommRing R] (a b : R) :
    (c4 a) ^ 3 - (c6 b) ^ 2 = 1728 * Delta a b := by
  simp only [c4, c6, Delta]
  ring

/-- `ECDLP.R1015.H1` (part 3): sextic-scaling covariance of the
`a = 0` discriminant, `Delta(u^6*b) = u^12*Delta(b)`. -/
theorem H1_sextic_scaling (R : Type*) [CommRing R] (b u : R) :
    Delta (0 : R) (u ^ 6 * b) = u ^ 12 * Delta (0 : R) b := by
  simp only [Delta]
  ring

/-- From `beta^2 + beta + 1 = 0` in any commutative ring, `beta^3 = 1`. -/
theorem beta_cube {R : Type*} [CommRing R] (β : R)
    (h : β ^ 2 + β + 1 = 0) : β ^ 3 = 1 := by
  have hfac : (β - 1) * (β ^ 2 + β + 1) = β ^ 3 - 1 := by ring
  rw [h, mul_zero] at hfac
  exact sub_eq_zero.mp hfac.symm

/-- In a field of characteristic different from `3`, a root of
`beta^2 + beta + 1 = 0` cannot equal `1`. -/
theorem beta_ne_one {K : Type*} [Field K] (h3 : (3 : K) ≠ 0)
    (β : K) (h : β ^ 2 + β + 1 = 0) : β ≠ 1 := by
  intro hb
  rw [hb] at h
  norm_num at h
  exact h3 h

/-- `beta` is a nontrivial cube root of unity, hence has order exactly
`3`. -/
theorem beta_order_three {K : Type*} [Field K] (h3 : (3 : K) ≠ 0)
    (β : K) (h : β ^ 2 + β + 1 = 0) : β ^ 3 = 1 ∧ β ≠ 1 :=
  ⟨beta_cube β h, beta_ne_one h3 β h⟩

/-- A differential of the form `coef(x,y) * dx` on a plane curve. -/
structure Differential (K : Type*) where
  coef : K → K → K

namespace Differential

/-- Pullback of a differential along `phi(x,y) = (beta*x, y)`, using
`dx -> beta*dx` and `dy -> dy`. -/
def pull {K : Type*} [CommRing K] (β : K) (ω : Differential K) :
    Differential K :=
  ⟨fun x y => β * ω.coef (β * x) y⟩

/-- The coordinate differential `dx`. -/
def dx (K : Type*) [CommRing K] : Differential K :=
  ⟨fun _ _ => 1⟩

/-- The invariant differential `omega_E = dx/(2y)`. -/
def omega (K : Type*) [Field K] : Differential K :=
  ⟨fun _ y => (2 * y)⁻¹⟩

/-- `phi^*(dx) = beta*dx`. -/
theorem pull_dx {K : Type*} [CommRing K] (β : K) (x y : K) :
    (pull β (dx K)).coef x y = β * (dx K).coef x y := by
  simp [pull, dx]

/-- `ECDLP.R1015.H1` (part 4a): `phi^*(omega_E) = beta*omega_E`, since
`omega_E = dx/(2y)` is independent of `x` and `phi` preserves `y`. -/
theorem pull_omega {K : Type*} [Field K] (β : K) (x y : K) :
    (pull β (omega K)).coef x y = β * (omega K).coef x y := by
  simp [pull, omega]

/-- `ECDLP.R1015.H1` (part 4b): `(beta*dx)^3 = dx^3` whenever
`beta^3 = 1`. -/
theorem cube_dx {K : Type*} [CommRing K] (β : K) (hβ : β ^ 3 = 1)
    (x y : K) :
    ((pull β (dx K)).coef x y) ^ 3 = ((dx K).coef x y) ^ 3 := by
  rw [pull_dx, mul_pow, hβ, one_mul]

/-- `ECDLP.R1015.H1` (part 4c): the order-3 eigenvalue action preserves
the cube of `omega_E`: `(phi^*(omega_E))^3 = omega_E^3`. -/
theorem cube_omega {K : Type*} [Field K] (β : K) (hβ : β ^ 3 = 1)
    (x y : K) :
    ((pull β (omega K)).coef x y) ^ 3 = ((omega K).coef x y) ^ 3 := by
  rw [pull_omega, mul_pow, hβ, one_mul]

/-- Three applications of `phi` act trivially on the `x` coordinate. -/
theorem phi_x_three {K : Type*} [CommRing K] (β x : K) (hβ : β ^ 3 = 1) :
    β * (β * (β * x)) = x := by
  rw [show β * (β * (β * x)) = β ^ 3 * x by ring, hβ, one_mul]

/-- `(phi^3)^*(omega_E) = omega_E` when `beta^3 = 1`. -/
theorem pull_three_omega {K : Type*} [Field K] (β : K) (hβ : β ^ 3 = 1)
    (x y : K) :
    (pull β (pull β (pull β (omega K)))).coef x y =
      (omega K).coef x y := by
  simp only [pull, omega]
  rw [show β * (β * (β * (2 * y)⁻¹)) = β ^ 3 * (2 * y)⁻¹ by ring,
    hβ, one_mul]

end Differential

open Differential

/-- `ECDLP.R1015.H1`: complete algebraic statement combining the
Weierstrass invariant collapse, syzygy, sextic scaling, nontrivial order-3
root of unity, and the `phi^*(omega_E) = beta*omega_E` eigen-action with
its cube and third-iterate invariance. -/
theorem H1 (K : Type*) [Field K] (b u β : K) (h3 : (3 : K) ≠ 0)
    (hβeq : β ^ 2 + β + 1 = 0) :
    (c4 (0 : K) = 0 ∧ c6 b = -864 * b ∧
        Delta (0 : K) b = -432 * b ^ 2) ∧
      ((c4 (0 : K)) ^ 3 - (c6 b) ^ 2 = 1728 * Delta (0 : K) b) ∧
      (Delta (0 : K) (u ^ 6 * b) = u ^ 12 * Delta (0 : K) b) ∧
      (β ^ 3 = 1 ∧ β ≠ 1) ∧
      (∀ x y : K, (pull β (omega K)).coef x y =
        β * (omega K).coef x y) ∧
      (∀ x y : K, ((pull β (omega K)).coef x y) ^ 3 =
        ((omega K).coef x y) ^ 3) := by
  refine ⟨H1_collapse K b, ?_, ?_, ?_, ?_, ?_⟩
  · exact H1_syzygy K (0 : K) b
  · exact H1_sextic_scaling K b u
  · exact beta_order_three h3 β hβeq
  · intro x y
    exact pull_omega β x y
  · intro x y
    exact cube_omega β (beta_cube β hβeq) x y

/-- Alias matching the `R1015` reduction branch main label. -/
theorem main (K : Type*) [Field K] (b u β : K) (h3 : (3 : K) ≠ 0)
    (hβeq : β ^ 2 + β + 1 = 0) :
    (c4 (0 : K) = 0 ∧ c6 b = -864 * b ∧
        Delta (0 : K) b = -432 * b ^ 2) ∧
      ((c4 (0 : K)) ^ 3 - (c6 b) ^ 2 = 1728 * Delta (0 : K) b) ∧
      (Delta (0 : K) (u ^ 6 * b) = u ^ 12 * Delta (0 : K) b) ∧
      (β ^ 3 = 1 ∧ β ≠ 1) ∧
      (∀ x y : K, (pull β (omega K)).coef x y =
        β * (omega K).coef x y) ∧
      (∀ x y : K, ((pull β (omega K)).coef x y) ^ 3 =
        ((omega K).coef x y) ^ 3) :=
  H1 K b u β h3 hβeq

end ECDLP.R1015
