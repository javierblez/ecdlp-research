import Mathlib.Tactic

/-!
# T-9458 (`ECDLP.R1073.H3`): Jacobi Quartic Neutral-Element Identity for `(0, 1)`

Standalone Lean 4 + Mathlib formalization in namespace `ECDLP.R1073` (Wave R1073 on `T-0001`):
1. Jacobi quartic unified addition formulas `jqAddU` and `jqAddV` for `J_a : v^2 = u^4 + 2*a*u^2 + 1`.
2. Exact reduction contract `ECDLP.R1073.H3`: right neutral-element law for `(0, 1)` over any `[Field F]`.
3. Left neutral-element law, neutral-element & negation curve membership, commutativity,
   two-sided inverse law `(u, v) + (-u, v) = (0, 1)` (`1 - u^4 ≠ 0`), negation homomorphism,
   order-2 point `(0, -1)` action, and unified addition curve-closure soundness.
-/

namespace ECDLP.R1073

/-- Jacobi quartic unified addition `u`-coordinate. -/
def jqAddU {F : Type*} [Field F] (u1 v1 u2 v2 : F) : F :=
  (u1 * v2 + u2 * v1) / (1 - u1 ^ 2 * u2 ^ 2)

/-- Jacobi quartic unified addition `v`-coordinate. -/
def jqAddV {F : Type*} [Field F] (a u1 v1 u2 v2 : F) : F :=
  ((1 + u1 ^ 2 * u2 ^ 2) * (v1 * v2 + 2 * a * u1 * u2) +
    2 * u1 * u2 * (u1 ^ 2 + u2 ^ 2)) / (1 - u1 ^ 2 * u2 ^ 2) ^ 2

/-- Exact reduction contract `ECDLP.R1073.H3`: over any `[Field F]`, adding `(0, 1)`
on the right returns `(u, v)`. -/
theorem H3 {F : Type*} [Field F] (a u v : F) :
    jqAddU u v 0 1 = u ∧ jqAddV a u v 0 1 = v := by
  unfold jqAddU jqAddV
  constructor <;> simp

/-- Left neutral-element identity: adding `(0, 1)` on the left returns `(u, v)`. -/
theorem jqAdd_zero_left {F : Type*} [Field F] (a u v : F) :
    jqAddU 0 1 u v = u ∧ jqAddV a 0 1 u v = v := by
  unfold jqAddU jqAddV
  constructor <;> simp

/-- Neutral element `(0, 1)` lies on the Jacobi quartic `v^2 = u^4 + 2*a*u^2 + 1`. -/
theorem jqZero_on_curve {R : Type*} [CommRing R] (a : R) :
    (1 : R) ^ 2 = (0 : R) ^ 4 + 2 * a * (0 : R) ^ 2 + 1 := by
  ring

/-- Commutativity of the Jacobi quartic unified addition law. -/
theorem jqAdd_comm {F : Type*} [Field F] (a u1 v1 u2 v2 : F) :
    jqAddU u1 v1 u2 v2 = jqAddU u2 v2 u1 v1 ∧
    jqAddV a u1 v1 u2 v2 = jqAddV a u2 v2 u1 v1 := by
  unfold jqAddU jqAddV
  constructor <;> ring

/-- Negation `-(u, v) = (-u, v)` preserves the Jacobi quartic `v^2 = u^4 + 2*a*u^2 + 1`. -/
theorem jqNeg_on_curve {R : Type*} [CommRing R] {a u v : R}
    (h : v ^ 2 = u ^ 4 + 2 * a * u ^ 2 + 1) :
    v ^ 2 = (-u) ^ 4 + 2 * a * (-u) ^ 2 + 1 := by
  linear_combination h

/-- Right inverse law: `(u, v) + (-u, v) = (0, 1)` whenever `(u, v)` lies on `J_a` and
`1 - u^4 ≠ 0`. -/
theorem jqAdd_neg_right {F : Type*} [Field F] (a u v : F)
    (h : v ^ 2 = u ^ 4 + 2 * a * u ^ 2 + 1)
    (hden : 1 - u ^ 4 ≠ 0) :
    jqAddU u v (-u) v = 0 ∧ jqAddV a u v (-u) v = 1 := by
  unfold jqAddU jqAddV
  constructor
  · have hnum : u * v + -u * v = 0 := by ring
    rw [hnum, zero_div]
  · have hden' : 1 - u ^ 2 * (-u) ^ 2 = 1 - u ^ 4 := by ring
    have hnum :
        (1 + u ^ 2 * (-u) ^ 2) * (v * v + 2 * a * u * -u) +
          2 * u * -u * (u ^ 2 + (-u) ^ 2) = (1 - u ^ 4) ^ 2 := by
      linear_combination (1 + u ^ 4) * h
    rw [hnum, hden', div_self (pow_ne_zero 2 hden)]

/-- Left inverse law: `(-u, v) + (u, v) = (0, 1)` whenever `(u, v)` lies on `J_a` and
`1 - u^4 ≠ 0`. -/
theorem jqAdd_neg_left {F : Type*} [Field F] (a u v : F)
    (h : v ^ 2 = u ^ 4 + 2 * a * u ^ 2 + 1)
    (hden : 1 - u ^ 4 ≠ 0) :
    jqAddU (-u) v u v = 0 ∧ jqAddV a (-u) v u v = 1 := by
  rcases jqAdd_comm a (-u) v u v with ⟨hcU, hcV⟩
  rw [hcU, hcV]
  exact jqAdd_neg_right a u v h hden

/-- Negation homomorphism: `(-u1, v1) + (-u2, v2) = (-(u3), v3)`. -/
theorem jqNeg_add_equivariant {F : Type*} [Field F] (a u1 v1 u2 v2 : F) :
    jqAddU (-u1) v1 (-u2) v2 = -jqAddU u1 v1 u2 v2 ∧
    jqAddV a (-u1) v1 (-u2) v2 = jqAddV a u1 v1 u2 v2 := by
  unfold jqAddU jqAddV
  constructor
  · rw [← neg_div]
    congr 1 <;> ring
  · congr 1 <;> ring

/-- Order-2 point `(0, -1)` lies on `J_a` and acts by `(u, v) + (0, -1) = (-u, -v)`
and `(0, -1) + (0, -1) = (0, 1)`. -/
theorem jqOrderTwo_properties {F : Type*} [Field F] (a u v : F) :
    (-1 : F) ^ 2 = (0 : F) ^ 4 + 2 * a * (0 : F) ^ 2 + 1 ∧
    jqAddU u v 0 (-1) = -u ∧
    jqAddV a u v 0 (-1) = -v ∧
    jqAddU (0 : F) (-1) 0 (-1) = 0 ∧
    jqAddV a 0 (-1) 0 (-1) = 1 := by
  unfold jqAddU jqAddV
  refine ⟨by ring, ?_, ?_, ?_, ?_⟩ <;> simp

/-- Unconditional `[CommRing R]` cleared-denominator polynomial closure identity for
Jacobi quartic unified addition. -/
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

/-- Unified addition curve-closure soundness on `J_a : v^2 = u^4 + 2*a*u^2 + 1` whenever
`1 - u1^2 * u2^2 ≠ 0`. -/
theorem jqAdd_soundness {F : Type*} [Field F] (a u1 v1 u2 v2 : F)
    (h1 : v1 ^ 2 = u1 ^ 4 + 2 * a * u1 ^ 2 + 1)
    (h2 : v2 ^ 2 = u2 ^ 4 + 2 * a * u2 ^ 2 + 1)
    (hden : 1 - u1 ^ 2 * u2 ^ 2 ≠ 0) :
    jqAddV a u1 v1 u2 v2 ^ 2 =
      jqAddU u1 v1 u2 v2 ^ 4 + 2 * a * jqAddU u1 v1 u2 v2 ^ 2 + 1 := by
  unfold jqAddU jqAddV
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

end ECDLP.R1073
