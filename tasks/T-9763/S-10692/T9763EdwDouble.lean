import Mathlib.Tactic

/-!
# T-9763: Complete Edwards Curve Doubling Soundness, Negation-Equivariance, and 2- and 4-Torsion Points

Over an arbitrary field `K` (`[Field K]`), consider the Edwards curve
`OnEdw1 d x y : Prop := x ^ 2 + y ^ 2 = 1 + d * x ^ 2 * y ^ 2`
and the complete Edwards doubling map
`edw1DblX x y := (2 * x * y) / (x ^ 2 + y ^ 2)`,
`edw1DblY x y := (y ^ 2 - x ^ 2) / (2 - x ^ 2 - y ^ 2)`.

This file proves, completely constructively and machine-checked:
1. `edw1_double_on_curve` (plus the universal `CommRing` cleared-denominator identity):
   `OnEdw1 d x y`, `x^2 + y^2 ≠ 0`, and `2 - x^2 - y^2 ≠ 0` imply
   `OnEdw1 d (edw1DblX x y) (edw1DblY x y)`.
2. `edw1_double_neg`: `edw1DblX (-x) y = -(edw1DblX x y)` and `edw1DblY (-x) y = edw1DblY x y`.
3. `edw1_double_torsion`: `(0, 1)`, `(0, -1)`, `(1, 0)`, `(-1, 0)` satisfy `OnEdw1 d`;
   doubling `(0, ±1)` yields `(0, 1)`; doubling `(±1, 0)` yields `(0, -1)`.
4. Equivalence with the unified Edwards doubling formula on `OnEdw1`, and 2- and 4-torsion
   shift equivariance under `(x, -y)` and `(y, x)`.
-/

namespace ECDLP.EdwDouble

section Definitions

variable {K : Type*} [Field K]

/-- Edwards curve predicate `x^2 + y^2 = 1 + d * x^2 * y^2`. -/
def OnEdw1 (d x y : K) : Prop :=
  x ^ 2 + y ^ 2 = 1 + d * x ^ 2 * y ^ 2

/-- Complete Edwards doubling `x`-coordinate `(2 * x * y) / (x^2 + y^2)`. -/
def edw1DblX (x y : K) : K :=
  (2 * x * y) / (x ^ 2 + y ^ 2)

/-- Complete Edwards doubling `y`-coordinate `(y^2 - x^2) / (2 - x^2 - y^2)`. -/
def edw1DblY (x y : K) : K :=
  (y ^ 2 - x ^ 2) / (2 - x ^ 2 - y ^ 2)

end Definitions

section RingIdentity

/-- Purely constructive cleared-denominator polynomial cofactor identity in any `CommRing R`
(all characteristics): the cleared curve residual of `(edw1DblX, edw1DblY)` factors directly
through `x^2 + y^2 - (1 + d * x^2 * y^2)`. -/
theorem edw1_double_on_curve_ring {R : Type*} [CommRing R] (d x y : R) :
    (2 * x * y) ^ 2 * (2 - x ^ 2 - y ^ 2) ^ 2 + (y ^ 2 - x ^ 2) ^ 2 * (x ^ 2 + y ^ 2) ^ 2 -
        ((x ^ 2 + y ^ 2) ^ 2 * (2 - x ^ 2 - y ^ 2) ^ 2 +
          d * (2 * x * y) ^ 2 * (y ^ 2 - x ^ 2) ^ 2) =
      4 * (y ^ 2 - x ^ 2) ^ 2 * (x ^ 2 + y ^ 2 - (1 + d * x ^ 2 * y ^ 2)) := by
  ring

end RingIdentity

section MainTheorems

variable {K : Type*} [Field K]

/-- **Theorem 1 (Curve Soundness):** If `OnEdw1 d x y`, `x^2 + y^2 ≠ 0`, and
`2 - x^2 - y^2 ≠ 0`, then `OnEdw1 d (edw1DblX x y) (edw1DblY x y)`. -/
theorem edw1_double_on_curve {d x y : K}
    (hon : OnEdw1 d x y) (hdenX : x ^ 2 + y ^ 2 ≠ 0) (hdenY : 2 - x ^ 2 - y ^ 2 ≠ 0) :
    OnEdw1 d (edw1DblX x y) (edw1DblY x y) := by
  unfold OnEdw1 at hon ⊢
  unfold edw1DblX edw1DblY
  field_simp [hdenX, hdenY]
  have hsub : x ^ 2 + y ^ 2 - (1 + d * x ^ 2 * y ^ 2) = 0 := sub_eq_zero.mpr hon
  have hring := edw1_double_on_curve_ring d x y
  rw [hsub, mul_zero] at hring
  linear_combination hring

/-- **Theorem 2 (Negation-Equivariance):** For all `x y : K`,
`edw1DblX (-x) y = -(edw1DblX x y)` and `edw1DblY (-x) y = edw1DblY x y`. -/
theorem edw1_double_neg (x y : K) :
    edw1DblX (-x) y = -(edw1DblX x y) ∧ edw1DblY (-x) y = edw1DblY x y := by
  unfold edw1DblX edw1DblY
  constructor <;> ring

/-- **Theorem 3 (Canonical 2- and 4-Torsion Action):** For all `d : K`,
`(0, 1)`, `(0, -1)`, `(1, 0)`, and `(-1, 0)` lie on `OnEdw1 d`;
doubling `(0, 1)` or `(0, -1)` gives `(0, 1)`;
and doubling `(1, 0)` or `(-1, 0)` gives `(0, -1)`. -/
theorem edw1_double_torsion (d : K) :
    OnEdw1 d 0 1 ∧ OnEdw1 d 0 (-1 : K) ∧ OnEdw1 d 1 0 ∧ OnEdw1 d (-1 : K) 0 ∧
      (edw1DblX (0 : K) 1 = 0 ∧ edw1DblY (0 : K) 1 = 1) ∧
      (edw1DblX (0 : K) (-1 : K) = 0 ∧ edw1DblY (0 : K) (-1 : K) = 1) ∧
      (edw1DblX (1 : K) 0 = 0 ∧ edw1DblY (1 : K) 0 = (-1 : K)) ∧
      (edw1DblX (-1 : K) 0 = 0 ∧ edw1DblY (-1 : K) 0 = (-1 : K)) := by
  unfold OnEdw1 edw1DblX edw1DblY
  refine ⟨by ring, by ring, by ring, by ring, ?_, ?_, ?_, ?_⟩
  · constructor <;> norm_num
  · constructor <;> norm_num
  · constructor <;> norm_num
  · constructor <;> norm_num

/-- Negation preserves the Edwards curve equation `OnEdw1 d (-x) y ↔ OnEdw1 d x y`. -/
theorem edw1_neg_on_curve (d x y : K) : OnEdw1 d (-x) y ↔ OnEdw1 d x y := by
  unfold OnEdw1
  have h1 : (-x) ^ 2 + y ^ 2 = x ^ 2 + y ^ 2 := by ring
  have h2 : 1 + d * (-x) ^ 2 * y ^ 2 = 1 + d * x ^ 2 * y ^ 2 := by ring
  rw [h1, h2]

/-- On `OnEdw1 d x y`, the complete doubling formula agrees identically with the unified
Edwards addition specialization `(2xy / (1 + d x^2 y^2), (y^2 - x^2) / (1 - d x^2 y^2))`. -/
theorem edw1_double_eq_unified {d x y : K} (hon : OnEdw1 d x y) :
    edw1DblX x y = (2 * x * y) / (1 + d * x ^ 2 * y ^ 2) ∧
      edw1DblY x y = (y ^ 2 - x ^ 2) / (1 - d * x ^ 2 * y ^ 2) := by
  unfold OnEdw1 at hon
  unfold edw1DblX edw1DblY
  have hdenY : 2 - x ^ 2 - y ^ 2 = 1 - d * x ^ 2 * y ^ 2 := by
    calc
      2 - x ^ 2 - y ^ 2 = 2 - (x ^ 2 + y ^ 2) := by ring
      _ = 2 - (1 + d * x ^ 2 * y ^ 2) := by rw [hon]
      _ = 1 - d * x ^ 2 * y ^ 2 := by ring
  exact ⟨by rw [hon], by rw [hdenY]⟩

/-- Action of doubling on the 2-torsion translation `(x, y) + (0, -1) = (-x, -y)`:
`2*(P + T_2) = 2*P`. -/
theorem edw1_double_shift_two_torsion (x y : K) :
    edw1DblX (-x) (-y) = edw1DblX x y ∧ edw1DblY (-x) (-y) = edw1DblY x y := by
  unfold edw1DblX edw1DblY
  constructor <;> ring

/-- Action of doubling on the 4-torsion translation `(x, y) + (1, 0) = (y, -x)`:
doubling negates both `x` and `y`, i.e., `2*(P + T_4) = 2*P + (0, -1)`. -/
theorem edw1_double_shift_four_torsion (x y : K) :
    edw1DblX y (-x) = -(edw1DblX x y) ∧ edw1DblY y (-x) = -(edw1DblY x y) := by
  unfold edw1DblX edw1DblY
  constructor <;> ring

end MainTheorems

end ECDLP.EdwDouble
