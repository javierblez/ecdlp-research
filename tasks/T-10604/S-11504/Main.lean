import Mathlib.Tactic

/-! T-10604 (Wave R1013 Step 2 on T-0104): G3-orbit x-coordinate fiber invariance
and quadratic-twist scaling (`ECDLP.R1013.H2`).

For the j = 0 CM family E_b : y^2 = x^3 + b with endomorphism
phi(x, y) = (beta x, y), beta^2 + beta + 1 = 0, this file proves, over any
commutative ring R and for all x, b, d : R:

  (beta * x) ^ 3 + b = x ^ 3 + b
  (beta ^ 2 * x) ^ 3 + b = x ^ 3 + b
  (d * x) ^ 3 + b * d ^ 3 = d ^ 3 * (x ^ 3 + b)

The first two identities state that the G3-orbit {x, beta * x, beta ^ 2 * x}
has a single x ^ 3-coordinate (fiber invariance); the third states that the
quadratic twist E_{b * d ^ 3} is the exact d ^ 3-scaling of E_b. Together they
give the exact 2-way partition of G3-orbits between E_b and its quadratic twist
E_{b * d ^ 3} for any non-square d. All proofs are pure ring identities with
zero `sorry` and no custom axioms (only standard Lean/Mathlib axioms).
-/

namespace ECDLP.R1013

/-- The j = 0 curve equation `y^2 = x^3 + b`. -/
def OnE {R : Type*} [CommRing R] (b x y : R) : Prop := y ^ 2 = x ^ 3 + b

/-- If `beta ^ 2 + beta + 1 = 0` then `beta ^ 3 = 1`, since
    (beta - 1) * (beta ^ 2 + beta + 1) = beta ^ 3 - 1.
  Hence `beta` has order dividing three in any commutative ring. -/
theorem beta_order_divides_three {R : Type*} [CommRing R] (beta : R)
    (hbeta : beta ^ 2 + beta + 1 = 0) :
    beta ^ 3 = 1 := by
  have h₁ : beta ^ 3 - 1 = 0 := by
    calc
      beta ^ 3 - 1 = (beta - 1) * (beta ^ 2 + beta + 1) := by ring
      _ = (beta - 1) * 0 := by rw [hbeta]
      _ = 0 := by simp [mul_zero]
  -- beta ^ 3 - 1 = 0 implies beta ^ 3 = 1 in any ring: beta ^ 3 = (beta ^ 3 - 1) + 1 = 1.
  have h₂ : beta ^ 3 = 1 := by
    calc
      beta ^ 3 = beta ^ 3 - 1 + 1 := by ring
      _ = 1 := by
        have h₅ : beta ^ 3 - 1 = 0 := h₁
        rw [h₅]
        <;> simp
  exact h₂

/-- Fiber invariance of the beta-orbit on the x-coordinate: (beta * x) ^ 3 = x ^ 3. -/
theorem fiber_invariance_beta {R : Type*} [CommRing R] (beta x b : R)
    (hbeta : beta ^ 2 + beta + 1 = 0) :
    (beta * x) ^ 3 + b = x ^ 3 + b := by
  have hβ3 : beta ^ 3 = 1 := beta_order_divides_three beta hbeta
  calc
    (beta * x) ^ 3 + b = beta ^ 3 * x ^ 3 + b := by ring
    _ = 1 * x ^ 3 + b := by rw [hβ3]
    _ = x ^ 3 + b := by ring

/-- Fiber invariance for the second beta-orbit element: (beta ^ 2 * x) ^ 3 = x ^ 3. -/
theorem fiber_invariance_beta2 {R : Type*} [CommRing R] (beta x b : R)
    (hbeta : beta ^ 2 + beta + 1 = 0) :
    (beta ^ 2 * x) ^ 3 + b = x ^ 3 + b := by
  have hβ3 : beta ^ 3 = 1 := beta_order_divides_three beta hbeta
  calc
    (beta ^ 2 * x) ^ 3 + b = beta ^ 6 * x ^ 3 + b := by ring
    _ = (beta ^ 3) ^ 2 * x ^ 3 + b := by ring
    _ = (1 : R) ^ 2 * x ^ 3 + b := by rw [hβ3]
    _ = x ^ 3 + b := by ring

/-- Quadratic-twist scaling: (d * x) ^ 3 + b * d ^ 3 = d ^ 3 * (x ^ 3 + b). -/
theorem twist_scaling {R : Type*} [CommRing R] (d x b : R) :
    (d * x) ^ 3 + b * d ^ 3 = d ^ 3 * (x ^ 3 + b) := by
  calc
    (d * x) ^ 3 + b * d ^ 3 = d ^ 3 * x ^ 3 + b * d ^ 3 := by ring
    _ = d ^ 3 * (x ^ 3 + b) := by ring

/-- Target contract `ECDLP.R1013.H2` over an arbitrary commutative ring `R`. -/
def H2 (R : Type*) [CommRing R] : Prop :=
  ∀ (β x b d : R),
    β ^ 2 + β + 1 = 0 →
    (β * x) ^ 3 + b = x ^ 3 + b ∧
    (β ^ 2 * x) ^ 3 + b = x ^ 3 + b ∧
    (d * x) ^ 3 + b * d ^ 3 = d ^ 3 * (x ^ 3 + b)

/-- The target theorem `ECDLP.R1013.H2` for every commutative ring. -/
theorem h2_proof {R : Type*} [CommRing R] : H2 R := by
  intro β x b d hβ
  refine ⟨fiber_invariance_beta β x b hβ, fiber_invariance_beta2 β x b hβ,
    twist_scaling d x b⟩

end ECDLP.R1013
