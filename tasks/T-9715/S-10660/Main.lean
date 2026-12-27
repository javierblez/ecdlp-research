import Mathlib.Tactic

namespace ECDLP.R981

/-- Semaev's third summation polynomial for the j = 0 curve `y^2 = x^3 + b`,
in its classical (a priori asymmetric) form, quadratic in the third root:
`(x1 - x2)^2 * x3^2 - 2*((x1 + x2)*x1*x2 + 2*b)*x3 + (x1*x2)^2 - 4*b*(x1 + x2)`.
This is the `a = 0` specialization of the general Semaev `S_3` for
`y^2 = x^3 + a*x + b`. -/
def semaev3 {K : Type*} [Field K] (b x1 x2 x3 : K) : K :=
  (x1 - x2) ^ 2 * x3 ^ 2
    - 2 * ((x1 + x2) * x1 * x2 + 2 * b) * x3
    + (x1 * x2) ^ 2 - 4 * b * (x1 + x2)

/-- The four statements of R981 Step 1, bundled as `H1 K`:
the elementary-symmetric form of `semaev3`, its full `S_3` permutation
symmetry, the exact CM diagonal scaling by a primitive cube root of
unity `β` (preserving the Semaev relation variety `V(S_3)` under the
CM endomorphism `phi`), and the weighted curve-isomorphism scaling
`u^8`. -/
def H1 (K : Type*) [Field K] : Prop :=
  (∀ b x1 x2 x3 : K,
    semaev3 b x1 x2 x3
      = (x1 * x2 + x2 * x3 + x3 * x1) ^ 2
        - 4 * (x1 + x2 + x3) * (x1 * x2 * x3 + b)) ∧
  (∀ b x1 x2 x3 : K,
    semaev3 b x2 x1 x3 = semaev3 b x1 x2 x3 ∧
    semaev3 b x1 x3 x2 = semaev3 b x1 x2 x3 ∧
    semaev3 b x3 x2 x1 = semaev3 b x1 x2 x3 ∧
    semaev3 b x2 x3 x1 = semaev3 b x1 x2 x3 ∧
    semaev3 b x3 x1 x2 = semaev3 b x1 x2 x3) ∧
  (∀ b β x1 x2 x3 : K, β ^ 2 + β + 1 = 0 →
    semaev3 b (β * x1) (β * x2) (β * x3) = β * semaev3 b x1 x2 x3) ∧
  (∀ b u x1 x2 x3 : K,
    semaev3 (u ^ 6 * b) (u ^ 2 * x1) (u ^ 2 * x2) (u ^ 2 * x3)
      = u ^ 8 * semaev3 b x1 x2 x3)

/-- Elementary-symmetric form: the classical definition of `semaev3`
equals `(x1*x2 + x2*x3 + x3*x1)^2 - 4*(x1 + x2 + x3)*(x1*x2*x3 + b)`.
A polynomial identity, valid over any field with no hypotheses. -/
theorem semaev3_elementary {K : Type*} [Field K] (b x1 x2 x3 : K) :
    semaev3 b x1 x2 x3
      = (x1 * x2 + x2 * x3 + x3 * x1) ^ 2
        - 4 * (x1 + x2 + x3) * (x1 * x2 * x3 + b) := by
  unfold semaev3
  ring

/-- Full `S_3` symmetry: every permutation of the three roots leaves
`semaev3` unchanged, even though the classical definition singles out
the third root. Polynomial identities, any field. -/
theorem semaev3_symmetric {K : Type*} [Field K] (b x1 x2 x3 : K) :
    semaev3 b x2 x1 x3 = semaev3 b x1 x2 x3 ∧
    semaev3 b x1 x3 x2 = semaev3 b x1 x2 x3 ∧
    semaev3 b x3 x2 x1 = semaev3 b x1 x2 x3 ∧
    semaev3 b x2 x3 x1 = semaev3 b x1 x2 x3 ∧
    semaev3 b x3 x1 x2 = semaev3 b x1 x2 x3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> unfold semaev3 <;> ring

/-- Exact CM diagonal scaling: if `β^2 + β + 1 = 0` (so `β^3 = 1` and
`β^4 = β`), then scaling all three roots by `β` multiplies `semaev3`
by exactly `β`. In particular the Semaev relation variety `V(S_3)` is
preserved under the CM endomorphism `phi`, since `β ≠ 0` whenever
`β^2 + β + 1 = 0` in a field (otherwise `1 = 0`). -/
theorem semaev3_cm_scaling {K : Type*} [Field K] (b β x1 x2 x3 : K)
    (h : β ^ 2 + β + 1 = 0) :
    semaev3 b (β * x1) (β * x2) (β * x3) = β * semaev3 b x1 x2 x3 := by
  rw [semaev3_elementary, semaev3_elementary]
  linear_combination
    (β * (β - 1) * (x1 * x2 + x2 * x3 + x3 * x1) ^ 2
      - 4 * β * (x1 + x2 + x3) * (x1 * x2 * x3) * (β - 1)) * h

/-- Weighted curve-isomorphism scaling: the isomorphism
`(x, y) ↦ (u^2 * x, u^3 * y)` sends `y^2 = x^3 + b` to
`y^2 = x^3 + u^6 * b`, and `semaev3` scales by exactly `u^8`,
matching its weighted homogeneity (weight 2 per root, weight 6 for
`b`). Polynomial identity, any field, no hypothesis on `u`. -/
theorem semaev3_weighted_scaling {K : Type*} [Field K]
    (b u x1 x2 x3 : K) :
    semaev3 (u ^ 6 * b) (u ^ 2 * x1) (u ^ 2 * x2) (u ^ 2 * x3)
      = u ^ 8 * semaev3 b x1 x2 x3 := by
  unfold semaev3
  ring

/-- R981 Step 1 (`H1 K`) holds over every field `K`. -/
theorem H1_proved (K : Type*) [Field K] : H1 K := by
  refine ⟨fun b x1 x2 x3 => semaev3_elementary b x1 x2 x3,
    fun b x1 x2 x3 => semaev3_symmetric b x1 x2 x3,
    fun b β x1 x2 x3 h => semaev3_cm_scaling b β x1 x2 x3 h,
    fun b u x1 x2 x3 => semaev3_weighted_scaling b u x1 x2 x3⟩

end ECDLP.R981
