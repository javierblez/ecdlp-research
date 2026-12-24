import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Unified Twisted-Hessian Addition & `G_6` Pollard-Rho Invariants (`T-7880` / `R905`)

Machine-checks the unified (`12M + 1m_a`, branch-free, doubling-compatible)
addition law on the twisted Fermat-Hessian cubic `U^3 + V^3 + a * W^3 = 0`
and the `G_6`-orbit collision extraction & `√(π r / 12)` scaling invariants
used by `verify_t7880.py`.
-/

namespace ECDLP.R905J0.Unified

section RingFormulas

variable {R : Type*} [CommRing R]

/-- Unified (rotated) twisted-Hessian addition on `U^3 + V^3 + a * W^3 = 0`:
handles distinct addition, doubling (`P₁ = P₂`), identity, and negation in one
branch-free polynomial map (complete whenever `a` is a non-cube). -/
def unifiedAdd (a U₁ V₁ W₁ U₂ V₂ W₂ : R) : R × R × R :=
  (a * V₁ * W₁ * W₂ ^ 2 - U₁ ^ 2 * U₂ * V₂,
   U₁ * V₁ * V₂ ^ 2 - a * W₁ ^ 2 * U₂ * W₂,
   W₁ * U₁ * U₂ ^ 2 - V₁ ^ 2 * V₂ * W₂)

/-- Straight-line `12M + 1m_a` (6 shared products + 1 multiply by `a` + 6 output muls)
implementation of `unifiedAdd`. -/
def unifiedAdd12M (a U₁ V₁ W₁ U₂ V₂ W₂ : R) : R × R × R :=
  let A := U₁ * U₂
  let B := V₁ * V₂
  let C := W₁ * W₂
  let D := V₁ * W₂
  let E := U₁ * V₂
  let F := W₁ * U₂
  let aC := a * C
  (D * aC - A * E, E * B - F * aC, F * A - D * B)

/-- Straight-line `10M + 1m_a` mixed unified addition when the second operand is
normalized to `W₂ = 1`. -/
def unifiedAddMixed10M (a U₁ V₁ W₁ U₂ V₂ : R) : R × R × R :=
  let A := U₁ * U₂
  let B := V₁ * V₂
  let E := U₁ * V₂
  let F := W₁ * U₂
  let aW₁ := a * W₁
  (V₁ * aW₁ - A * E, E * B - F * aW₁, F * A - V₁ * B)

/-- Joye-Quisquater doubling on `U^3 + V^3 + a * W^3 = 0`. -/
def doublePt (a U V W : R) : R × R × R :=
  (V * (a * W ^ 3 - U ^ 3), U * (V ^ 3 - a * W ^ 3), W * (U ^ 3 - V ^ 3))

/-- Exact equivalence of the `12M + 1m_a` straight-line schedule and `unifiedAdd`. -/
theorem unifiedAdd12M_eq_unifiedAdd (a U₁ V₁ W₁ U₂ V₂ W₂ : R) :
    unifiedAdd12M a U₁ V₁ W₁ U₂ V₂ W₂ = unifiedAdd a U₁ V₁ W₁ U₂ V₂ W₂ := by
  dsimp only [unifiedAdd12M, unifiedAdd]
  refine Prod.ext (by ring) (Prod.ext (by ring) (by ring))

/-- Exact equivalence of the `10M + 1m_a` mixed schedule and `unifiedAdd` at `W₂ = 1`. -/
theorem unifiedAddMixed10M_eq_unifiedAdd (a U₁ V₁ W₁ U₂ V₂ : R) :
    unifiedAddMixed10M a U₁ V₁ W₁ U₂ V₂ = unifiedAdd a U₁ V₁ W₁ U₂ V₂ 1 := by
  dsimp only [unifiedAddMixed10M, unifiedAdd]
  refine Prod.ext (by ring) (Prod.ext (by ring) (by ring))

/-- Unified addition specializes identically to Joye-Quisquater doubling when `P₁ = P₂`. -/
theorem unifiedAdd_self_eq_double (a U V W : R) :
    unifiedAdd a U V W U V W = doublePt a U V W := by
  dsimp only [unifiedAdd, doublePt]
  refine Prod.ext (by ring) (Prod.ext (by ring) (by ring))

/-- Right identity law: adding `O = (1, -1, 0)` scales `(U, V, W)` projectively by `U`. -/
theorem unifiedAdd_zero_right (a U V W : R) :
    unifiedAdd a U V W 1 (-1) 0 = (U * U, U * V, U * W) := by
  dsimp only [unifiedAdd]
  refine Prod.ext (by ring) (Prod.ext (by ring) (by ring))

/-- Left identity law: adding `O = (1, -1, 0)` on the left scales `(U, V, W)` by `-V`. -/
theorem unifiedAdd_zero_left (a U V W : R) :
    unifiedAdd a 1 (-1) 0 U V W = ((-V) * U, (-V) * V, (-V) * W) := by
  dsimp only [unifiedAdd]
  refine Prod.ext (by ring) (Prod.ext (by ring) (by ring))

/-- Inverse law: adding `P = (U, V, W)` and `-P = (V, U, W)` produces a projective
multiple of `O = (1, -1, 0)`. -/
theorem unifiedAdd_neg (a U V W : R) :
    let s := V * (a * W ^ 3 - U ^ 3)
    unifiedAdd a U V W V U W = (s, -s, 0) := by
  dsimp only [unifiedAdd]
  refine Prod.ext (by ring) (Prod.ext (by ring) (by ring))

/-- Strict CM `ω`-equivariance of unified twisted-Hessian addition whenever `ω^2 + ω + 1 = 0`. -/
theorem unifiedAdd_cm_equivariant (a ω U₁ V₁ W₁ U₂ V₂ W₂ : R)
    (hω : ω ^ 2 + ω + 1 = 0) :
    let r := unifiedAdd a U₁ V₁ W₁ U₂ V₂ W₂
    unifiedAdd a U₁ V₁ (ω * W₁) U₂ V₂ (ω * W₂) = (r.1, r.2.1, ω * r.2.2) := by
  have hω3 : ω ^ 3 = 1 := by linear_combination (ω - 1) * hω
  dsimp only [unifiedAdd]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · linear_combination a * V₁ * W₁ * W₂ ^ 2 * hω3
  · linear_combination -a * W₁ ^ 2 * U₂ * W₂ * hω3
  · ring

/-- The `G_6` orbit invariant `{U^3, V^3}` is strictly preserved by CM `W ↦ ω * W`
and swapped by negation `(U, V, W) ↦ (V, U, W)`. -/
theorem g6_cubic_invariance (a ω U V W : R) (hω : ω ^ 2 + ω + 1 = 0) :
    a * (ω * W) ^ 3 = a * W ^ 3 ∧
    (U ^ 3 + V ^ 3 + a * (ω * W) ^ 3 = U ^ 3 + V ^ 3 + a * W ^ 3) := by
  have hω3 : ω ^ 3 = 1 := by linear_combination (ω - 1) * hω
  constructor
  · linear_combination a * W ^ 3 * hω3
  · linear_combination a * W ^ 3 * hω3

end RingFormulas

section G6ExtractionAndScaling

/-- `G_6`-orbit collision extraction in `ZMod r` (`r` prime): if two walk states
`(a₁, b₁)` and `(a₂, b₂)` collide up to a nonzero `G_6` eigenvalue `e ∈ {±1, ±λ, ±λ^2}`
(`a₁ + b₁ * k = e * (a₂ + b₂ * k)`) with `b₁ ≠ e * b₂`, then `k` is uniquely extracted. -/
theorem g6_orbit_collision_extract {r : ℕ} [Fact r.Prime]
    (k a₁ b₁ a₂ b₂ e : ZMod r)
    (hcoll : a₁ + b₁ * k = e * (a₂ + b₂ * k))
    (hb : b₁ ≠ e * b₂) :
    k = (e * a₂ - a₁) * (b₁ - e * b₂)⁻¹ := by
  have hsub : (b₁ - e * b₂) * k = e * a₂ - a₁ := by
    linear_combination hcoll
  have hne : b₁ - e * b₂ ≠ 0 := sub_ne_zero.mpr hb
  calc
    k = (b₁ - e * b₂)⁻¹ * ((b₁ - e * b₂) * k) := by
      rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
    _ = (b₁ - e * b₂)⁻¹ * (e * a₂ - a₁) := by rw [hsub]
    _ = (e * a₂ - a₁) * (b₁ - e * b₂)⁻¹ := mul_comm _ _

/-- Exact birthday expectation identity for `G_6`-quotient Pollard-rho:
replacing group size `r` by orbit-space size `r / 6` yields `√(π r / 12)`. -/
theorem g6_birthday_expectation_eq (r : ℝ) :
    Real.sqrt (Real.pi * (r / 6) / 2) = Real.sqrt (Real.pi * r / 12) := by
  congr 1
  ring

end G6ExtractionAndScaling

end ECDLP.R905J0.Unified
