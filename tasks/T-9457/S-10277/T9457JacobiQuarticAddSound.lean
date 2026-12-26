import Mathlib.Tactic

/-!
# T-9457 (`ECDLP.R1073.H2`): Billet–Joye Jacobi Quartic Unified Addition Soundness

Standalone Lean 4 + Mathlib formalization in namespace `ECDLP.R1073` (Wave R1073 on `T-0001`):
1. Unconditional `[CommRing R]` cleared-denominator polynomial closure `jqAdd_poly_closure`.
2. Exact reduction contract `ECDLP.R1073.H2` over any `[Field F]`:
   for `v1^2 = u1^4 + 2*a*u1^2 + 1`, `v2^2 = u2^4 + 2*a*u2^2 + 1`, and `1 - u1^2*u2^2 ≠ 0`,
   the Billet–Joye sum `(u3, v3)` satisfies `v3^2 = u3^4 + 2*a*u3^2 + 1`.
3. Functional form `jqAdd_soundness`, `v`-free unified doubling collapse & soundness,
   division-free weighted projective `(U : V : Z)` Billet–Joye addition closure over any
   `[CommRing R]`, commutativity, negation equivariance, neutral-element & inverse laws,
   and the `u ↦ 1/u` involution characterizing the affine pole locus `1 - u1^2*u2^2 = 0`.
-/

namespace ECDLP.R1073

/-- Billet–Joye Jacobi quartic unified addition `u`-coordinate. -/
def jqAddU {F : Type*} [Field F] (u1 v1 u2 v2 : F) : F :=
  (u1 * v2 + u2 * v1) / (1 - u1 ^ 2 * u2 ^ 2)

/-- Billet–Joye Jacobi quartic unified addition `v`-coordinate. -/
def jqAddV {F : Type*} [Field F] (a u1 v1 u2 v2 : F) : F :=
  ((1 + u1 ^ 2 * u2 ^ 2) * (v1 * v2 + 2 * a * u1 * u2) +
    2 * u1 * u2 * (u1 ^ 2 + u2 ^ 2)) / (1 - u1 ^ 2 * u2 ^ 2) ^ 2

/-- Unconditional `[CommRing R]` cleared-denominator polynomial closure identity for
Billet–Joye Jacobi quartic unified addition (valid in all characteristics). -/
theorem jqAdd_poly_closure {R : Type*} [CommRing R] {a u1 v1 u2 v2 : R}
    (h1 : v1 ^ 2 = u1 ^ 4 + 2 * a * u1 ^ 2 + 1)
    (h2 : v2 ^ 2 = u2 ^ 4 + 2 * a * u2 ^ 2 + 1) :
    ((1 + u1 ^ 2 * u2 ^ 2) * (v1 * v2 + 2 * a * u1 * u2) +
      2 * u1 * u2 * (u1 ^ 2 + u2 ^ 2)) ^ 2 =
    (u1 * v2 + u2 * v1) ^ 4 +
      2 * a * (u1 * v2 + u2 * v1) ^ 2 * (1 - u1 ^ 2 * u2 ^ 2) ^ 2 +
      (1 - u1 ^ 2 * u2 ^ 2) ^ 4 := by
  have hmid :
      ((1 + u1 ^ 2 * u2 ^ 2) * (v1 * v2 + 2 * a * u1 * u2) +
        2 * u1 * u2 * (u1 ^ 2 + u2 ^ 2)) ^ 2 -
      ((u1 * v2 + u2 * v1) ^ 4 +
        2 * a * (u1 * v2 + u2 * v1) ^ 2 * (1 - u1 ^ 2 * u2 ^ 2) ^ 2 +
        (1 - u1 ^ 2 * u2 ^ 2) ^ 4) =
      ((1 + u1 ^ 2 * u2 ^ 2) ^ 2 - 6 * u1 ^ 2 * u2 ^ 2) * (v1 ^ 2) * (v2 ^ 2) -
        u1 ^ 4 * (v2 ^ 2) ^ 2 - u2 ^ 4 * (v1 ^ 2) ^ 2 -
        2 * a * (1 - u1 ^ 2 * u2 ^ 2) ^ 2 * (u1 ^ 2 * (v2 ^ 2) + u2 ^ 2 * (v1 ^ 2)) +
        4 * u1 * u2 * v1 * v2 *
          ((1 + u1 ^ 2 * u2 ^ 2) * (u1 ^ 2 + u2 ^ 2 + a * (1 + u1 ^ 2 * u2 ^ 2)) -
            u1 ^ 2 * (v2 ^ 2) - u2 ^ 2 * (v1 ^ 2) - a * (1 - u1 ^ 2 * u2 ^ 2) ^ 2) +
        (2 * a * u1 * u2 * (1 + u1 ^ 2 * u2 ^ 2) + 2 * u1 * u2 * (u1 ^ 2 + u2 ^ 2)) ^ 2 -
        (1 - u1 ^ 2 * u2 ^ 2) ^ 4 := by
    ring
  rw [h1, h2] at hmid
  linear_combination hmid

/-- Exact reduction contract `ECDLP.R1073.H2`: Billet–Joye Jacobi quartic unified addition
soundness over any `[Field F]`. -/
theorem H2 {F : Type*} [Field F] (a u1 v1 u2 v2 : F)
    (h1 : v1 ^ 2 = u1 ^ 4 + 2 * a * u1 ^ 2 + 1)
    (h2 : v2 ^ 2 = u2 ^ 4 + 2 * a * u2 ^ 2 + 1)
    (hden : 1 - u1 ^ 2 * u2 ^ 2 ≠ 0) :
    let u3 := (u1 * v2 + u2 * v1) / (1 - u1 ^ 2 * u2 ^ 2)
    let v3 := ((1 + u1 ^ 2 * u2 ^ 2) * (v1 * v2 + 2 * a * u1 * u2) +
      2 * u1 * u2 * (u1 ^ 2 + u2 ^ 2)) / (1 - u1 ^ 2 * u2 ^ 2) ^ 2
    v3 ^ 2 = u3 ^ 4 + 2 * a * u3 ^ 2 + 1 := by
  intro u3 v3
  dsimp only [u3, v3]
  have hpoly := jqAdd_poly_closure h1 h2
  set D := 1 - u1 ^ 2 * u2 ^ 2
  have hD4 : D ^ 4 ≠ 0 := pow_ne_zero 4 hden
  apply mul_right_cancel₀ hD4
  have hL : (((1 + u1 ^ 2 * u2 ^ 2) * (v1 * v2 + 2 * a * u1 * u2) +
      2 * u1 * u2 * (u1 ^ 2 + u2 ^ 2)) / D ^ 2) ^ 2 * D ^ 4 =
      ((1 + u1 ^ 2 * u2 ^ 2) * (v1 * v2 + 2 * a * u1 * u2) +
        2 * u1 * u2 * (u1 ^ 2 + u2 ^ 2)) ^ 2 := by
    field_simp [hden]
  have hR : (((u1 * v2 + u2 * v1) / D) ^ 4 +
      2 * a * ((u1 * v2 + u2 * v1) / D) ^ 2 + 1) * D ^ 4 =
      (u1 * v2 + u2 * v1) ^ 4 + 2 * a * (u1 * v2 + u2 * v1) ^ 2 * D ^ 2 + D ^ 4 := by
    field_simp [hden]
  rw [hL, hR]
  exact hpoly

/-- Named-function form of `H2` in terms of `jqAddU` and `jqAddV`. -/
theorem jqAdd_soundness {F : Type*} [Field F] (a u1 v1 u2 v2 : F)
    (h1 : v1 ^ 2 = u1 ^ 4 + 2 * a * u1 ^ 2 + 1)
    (h2 : v2 ^ 2 = u2 ^ 4 + 2 * a * u2 ^ 2 + 1)
    (hden : 1 - u1 ^ 2 * u2 ^ 2 ≠ 0) :
    jqAddV a u1 v1 u2 v2 ^ 2 =
      jqAddU u1 v1 u2 v2 ^ 4 + 2 * a * jqAddU u1 v1 u2 v2 ^ 2 + 1 :=
  H2 a u1 v1 u2 v2 h1 h2 hden

/-- Unified doubling collapse: setting `(u2, v2) = (u1, v1)` yields a strictly `v`-free
`v`-coordinate formula on `Q_a : v^2 = u^4 + 2*a*u^2 + 1`. -/
theorem jqDbl_v_free {F : Type*} [Field F] (a u v : F)
    (h : v ^ 2 = u ^ 4 + 2 * a * u ^ 2 + 1) :
    jqAddU u v u v = (2 * u * v) / (1 - u ^ 4) ∧
    jqAddV a u v u v = (u ^ 8 + 4 * a * u ^ 6 + 6 * u ^ 4 + 4 * a * u ^ 2 + 1) / (1 - u ^ 4) ^ 2 := by
  unfold jqAddU jqAddV
  constructor
  · congr 1 <;> ring
  · have hnum :
        (1 + u ^ 2 * u ^ 2) * (v * v + 2 * a * u * u) + 2 * u * u * (u ^ 2 + u ^ 2) =
        u ^ 8 + 4 * a * u ^ 6 + 6 * u ^ 4 + 4 * a * u ^ 2 + 1 := by
      linear_combination (1 + u ^ 4) * h
    have hden : (1 - u ^ 2 * u ^ 2) ^ 2 = (1 - u ^ 4) ^ 2 := by ring
    rw [hnum, hden]

/-- Soundness of unified doubling on `Q_a` whenever `1 - u^4 ≠ 0`. -/
theorem jqDbl_soundness {F : Type*} [Field F] (a u v : F)
    (h : v ^ 2 = u ^ 4 + 2 * a * u ^ 2 + 1)
    (hden : 1 - u ^ 4 ≠ 0) :
    jqAddV a u v u v ^ 2 = jqAddU u v u v ^ 4 + 2 * a * jqAddU u v u v ^ 2 + 1 := by
  have hden' : 1 - u ^ 2 * u ^ 2 ≠ 0 := by
    have : 1 - u ^ 2 * u ^ 2 = 1 - u ^ 4 := by ring
    rwa [this]
  exact H2 a u v u v h h hden'

/-- Division-free weighted projective `(U : V : Z)` Billet–Joye addition closure over any
`[CommRing R]` on `V^2 = U^4 + 2*a*U^2*Z^2 + Z^4`. -/
theorem jqProjAdd_closure {R : Type*} [CommRing R] {a U1 V1 Z1 U2 V2 Z2 : R}
    (h1 : V1 ^ 2 = U1 ^ 4 + 2 * a * U1 ^ 2 * Z1 ^ 2 + Z1 ^ 4)
    (h2 : V2 ^ 2 = U2 ^ 4 + 2 * a * U2 ^ 2 * Z2 ^ 2 + Z2 ^ 4) :
    let U3 := U1 * Z1 * V2 + U2 * Z2 * V1
    let Z3 := Z1 ^ 2 * Z2 ^ 2 - U1 ^ 2 * U2 ^ 2
    let V3 := (Z1 ^ 2 * Z2 ^ 2 + U1 ^ 2 * U2 ^ 2) * (V1 * V2 + 2 * a * U1 * U2 * Z1 * Z2) +
      2 * U1 * U2 * Z1 * Z2 * (U1 ^ 2 * Z2 ^ 2 + U2 ^ 2 * Z1 ^ 2)
    V3 ^ 2 = U3 ^ 4 + 2 * a * U3 ^ 2 * Z3 ^ 2 + Z3 ^ 4 := by
  intro U3 Z3 V3
  have hmid :
      V3 ^ 2 - (U3 ^ 4 + 2 * a * U3 ^ 2 * Z3 ^ 2 + Z3 ^ 4) =
      ((Z1 ^ 2 * Z2 ^ 2 + U1 ^ 2 * U2 ^ 2) ^ 2 - 6 * U1 ^ 2 * U2 ^ 2 * Z1 ^ 2 * Z2 ^ 2) *
          (V1 ^ 2) * (V2 ^ 2) -
        U1 ^ 4 * Z1 ^ 4 * (V2 ^ 2) ^ 2 - U2 ^ 4 * Z2 ^ 4 * (V1 ^ 2) ^ 2 -
        2 * a * Z3 ^ 2 * (U1 ^ 2 * Z1 ^ 2 * (V2 ^ 2) + U2 ^ 2 * Z2 ^ 2 * (V1 ^ 2)) +
        4 * U1 * U2 * Z1 * Z2 * V1 * V2 *
          ((Z1 ^ 2 * Z2 ^ 2 + U1 ^ 2 * U2 ^ 2) *
              (U1 ^ 2 * Z2 ^ 2 + U2 ^ 2 * Z1 ^ 2 + a * (Z1 ^ 2 * Z2 ^ 2 + U1 ^ 2 * U2 ^ 2)) -
            U1 ^ 2 * Z1 ^ 2 * (V2 ^ 2) - U2 ^ 2 * Z2 ^ 2 * (V1 ^ 2) - a * Z3 ^ 2) +
        (2 * a * U1 * U2 * Z1 * Z2 * (Z1 ^ 2 * Z2 ^ 2 + U1 ^ 2 * U2 ^ 2) +
          2 * U1 * U2 * Z1 * Z2 * (U1 ^ 2 * Z2 ^ 2 + U2 ^ 2 * Z1 ^ 2)) ^ 2 -
        Z3 ^ 4 := by
    dsimp only [U3, Z3, V3]
    ring
  rw [h1, h2] at hmid
  linear_combination hmid

/-- Commutativity of Billet–Joye unified addition. -/
theorem jqAdd_comm {F : Type*} [Field F] (a u1 v1 u2 v2 : F) :
    jqAddU u1 v1 u2 v2 = jqAddU u2 v2 u1 v1 ∧
    jqAddV a u1 v1 u2 v2 = jqAddV a u2 v2 u1 v1 := by
  unfold jqAddU jqAddV
  constructor <;> ring

/-- Negation equivariance: `(-u1, v1) + (-u2, v2) = (-(u3), v3)`. -/
theorem jqAdd_neg_equivariant {F : Type*} [Field F] (a u1 v1 u2 v2 : F) :
    jqAddU (-u1) v1 (-u2) v2 = -jqAddU u1 v1 u2 v2 ∧
    jqAddV a (-u1) v1 (-u2) v2 = jqAddV a u1 v1 u2 v2 := by
  unfold jqAddU jqAddV
  constructor
  · rw [← neg_div]
    congr 1 <;> ring
  · congr 1 <;> ring

/-- Neutral-element law for `(0, 1)` on both sides. -/
theorem jqAdd_zero {F : Type*} [Field F] (a u v : F) :
    jqAddU u v 0 1 = u ∧ jqAddV a u v 0 1 = v ∧
    jqAddU 0 1 u v = u ∧ jqAddV a 0 1 u v = v := by
  unfold jqAddU jqAddV
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp

/-- Pole-locus involution on `Q_a`: for any `(u, v)` on `Q_a` with `u ≠ 0`, the point
`(1/u, v/u^2)` also lies on `Q_a`, explaining why the affine pole locus `1 - u1^2*u2^2 = 0`
is always realized whenever `u1 ≠ 0` (via `u2 = ±1/u1`). -/
theorem jqInv_on_curve {F : Type*} [Field F] (a u v : F)
    (h : v ^ 2 = u ^ 4 + 2 * a * u ^ 2 + 1) (hu : u ≠ 0) :
    (v / u ^ 2) ^ 2 = (1 / u) ^ 4 + 2 * a * (1 / u) ^ 2 + 1 ∧
    1 - u ^ 2 * (1 / u) ^ 2 = 0 := by
  constructor
  · have hu4 : u ^ 4 ≠ 0 := pow_ne_zero 4 hu
    apply mul_right_cancel₀ hu4
    have hL : (v / u ^ 2) ^ 2 * u ^ 4 = v ^ 2 := by field_simp [hu]
    have hR : ((1 / u) ^ 4 + 2 * a * (1 / u) ^ 2 + 1) * u ^ 4 = 1 + 2 * a * u ^ 2 + u ^ 4 := by
      field_simp [hu]
    rw [hL, hR]
    linear_combination h
  · field_simp [hu]
    ring

end ECDLP.R1073
