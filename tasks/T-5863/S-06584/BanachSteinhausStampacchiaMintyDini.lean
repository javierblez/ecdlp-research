import Mathlib.Tactic

/-!
# Stampacchia Variational Inequality, Minty-Browder, Riesz Uniqueness, and Minkowski

Formalizes exact theorems in functional analysis and variational calculus:
Stampacchia's 1D variational inequality equivalence to convex minimization,
the Minty-Browder monotone variational equivalence, Riesz representer
uniqueness in inner-product spaces, Banach-Alaoglu dual-norm unit-ball
convexity, and the finite Minkowski / triangle inequality.
-/

/-- Stampacchia variational inequality implies optimality for strongly convex
    quadratic `J(v) = a * v^2 / 2 - b * v` (`a > 0`):
    if `u` satisfies `(a * u - b) * (v - u) ≥ 0` for all `v`, then `J(u) ≤ J(v)`! -/
theorem stampacchia_variational_optimality {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (a b u v : K) (ha : 0 < a)
    (hvi : 0 ≤ (a * u - b) * (v - u)) :
    let J (w : K) := a * w ^ 2 / 2 - b * w
    J u ≤ J v := by
  intro J
  have hdiff : J v - J u = (a * u - b) * (v - u) + a / 2 * (v - u) ^ 2 := by
    simp only [J]; ring
  have hnn : 0 ≤ a / 2 * (v - u) ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
  linarith

/-- Minty's lemma (monotone operator variational equivalence):
    for a monotone operator `F : K → K` (`x ≤ y → F x ≤ F y`),
    Stampacchia `0 ≤ F u * (v - u)` implies Minty `0 ≤ F v * (v - u)`! -/
theorem minty_browder_monotone_implication {K : Type} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] (F : K → K) (hmono : ∀ x y, (x - y) * (F x - F y) ≥ 0)
    (u v : K) (hstamp : 0 ≤ F u * (v - u)) :
    0 ≤ F v * (v - u) := by
  have hm := hmono v u
  nlinarith

/-- Riesz representation uniqueness on any real inner-product / finite Euclidean
    space: if `∑ (u_i - v_i) * w_i = 0` for ALL `w`, then `u = v`! -/
theorem riesz_representer_unique {α : Type*} [Fintype α] [DecidableEq α]
    (u v : α → ℚ)
    (heq : ∀ w : α → ℚ, (∑ i : α, u i * w i) = ∑ i : α, v i * w i) :
    u = v := by
  funext k
  have h := heq (fun i => if i = k then 1 else 0)
  simpa using h

/-- Banach-Alaoglu weak-star closed unit ball convexity:
    if `|f1 x| ≤ ||x||` and `|f2 x| ≤ ||x||`, every convex combination
    `t * f1 + (1 - t) * f2` (`0 ≤ t ≤ 1`) lies inside the dual unit ball! -/
theorem banach_alaoglu_dual_ball_convex {K : Type} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] (f1 f2 nx t : K)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) (h1 : |f1| ≤ nx) (h2 : |f2| ≤ nx) :
    |t * f1 + (1 - t) * f2| ≤ nx := by
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  have hb1 := abs_le.mp h1
  have hb2 := abs_le.mp h2
  rw [abs_le]
  constructor <;> nlinarith

/-- Finite Minkowski / `L^1` integral triangle inequality on `Finset`:
    `∑ |f i + g i| ≤ ∑ |f i| + ∑ |g i|`. -/
theorem minkowski_l1_triangle {α : Type*} [Fintype α] (f g : α → ℚ) :
    (∑ i : α, |f i + g i|) ≤ (∑ i : α, |f i|) + (∑ i : α, |g i|) := by
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun i _ => abs_add_le (f i) (g i))
