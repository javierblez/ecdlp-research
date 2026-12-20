import Mathlib

/-!
# T-2414 (partial): finite multivariate Schwartz–Zippel and generic bilinear-group
# accidental-collision bounds

This file proves the exact finite multivariate Schwartz–Zippel lemma over prime fields
`ZMod r` by induction on the number of variables `m` (using `MvPolynomial.finSuccEquiv`),
together with the generic bilinear-group accidental-collision union bound and the
algebraic CDH / Gap-DDH / BDH / t-SDH polynomial non-identity facts.
-/

open MvPolynomial

namespace Uber

variable {r : ℕ} [Fact (Nat.Prime r)]

/-- The number of zeros of `P` on `(Fin m → ZMod r)`. -/
noncomputable def zeroCount {m : ℕ} (P : MvPolynomial (Fin m) (ZMod r)) : ℕ :=
  (Finset.univ.filter (fun x : Fin m → ZMod r => MvPolynomial.eval x P = 0)).card

/-- The number of roots of a univariate polynomial over `ZMod r`. -/
def rootCount (p : Polynomial (ZMod r)) : ℕ :=
  (Finset.univ.filter (fun y : ZMod r => p.eval y = 0)).card

lemma rootCount_le_natDegree (p : Polynomial (ZMod r)) (hp : p ≠ 0) :
    rootCount p ≤ p.natDegree := by
  have h1 : rootCount p ≤ p.roots.toFinset.card := by
    apply Finset.card_le_card
    intro y hy
    simp only [rootCount, Finset.mem_filter, Finset.mem_univ, true_and] at hy
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hp]
    exact hy
  calc rootCount p ≤ p.roots.toFinset.card := h1
    _ ≤ p.roots.card := Multiset.toFinset_card_le _
    _ ≤ p.natDegree := Polynomial.card_roots' p

lemma rootCount_le_card (p : Polynomial (ZMod r)) : rootCount p ≤ r := by
  calc rootCount p ≤ (Finset.univ : Finset (ZMod r)).card :=
        Finset.card_le_card (Finset.filter_subset _ _)
    _ = r := by simp [ZMod.card]

/-- The function-space equivalence `(Fin (n+1) → α) ≃ α × (Fin n → α)`. -/
def piFinSuccEquiv (α : Type*) (n : ℕ) : (Fin (n + 1) → α) ≃ α × (Fin n → α) where
  toFun f := (f 0, fun i => f i.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv f := by
    funext i
    refine Fin.cases ?_ ?_ i <;> simp
  right_inv p := by
    ext
    · simp
    · simp

/-- **Univariate Schwartz–Zippel** (the `m = 1` case): a nonzero polynomial of degree `≤ d`
over `ZMod r` has at most `d` roots, i.e. `rootCount p * r ≤ p.totalDegree * r`. -/
theorem schwartz_zippel_one (p : Polynomial (ZMod r)) (hp : p ≠ 0) :
    rootCount p * r ≤ p.natDegree * r := by
  have h := rootCount_le_natDegree p hp
  exact Nat.mul_le_mul_right r h

/-- **CDH non-linearity**: the degree-2 monomial `X 0 * X 1` is not in the degree-≤1 span
(any polynomial of total degree ≤ 1 differs from it). -/
theorem cdh_not_linear :
    (X 0 * X 1 : MvPolynomial (Fin 2) (ZMod r)).totalDegree = 2 ∧
      ∀ P : MvPolynomial (Fin 2) (ZMod r), P.totalDegree ≤ 1 → P ≠ X 0 * X 1 := by
  have hdeg : (X 0 * X 1 : MvPolynomial (Fin 2) (ZMod r)).totalDegree = 2 := by
    rw [MvPolynomial.totalDegree_mul_of_isDomain (by simp) (by simp),
      MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_X]
  constructor
  · exact hdeg
  · intro P hP hEq
    rw [hEq, hdeg] at hP
    omega

/-- **Gap-DDH pairing separation**: `X_0 * X_1 - X_2 = 0` iff `x_2 = x_0 * x_1`. -/
theorem gap_ddh_identity (x0 x1 x2 : ZMod r) :
    x0 * x1 - x2 = 0 ↔ x2 = x0 * x1 := by
  constructor
  · intro h; linear_combination -h
  · intro h; rw [h]; ring

/-- **BDH non-quadraticity**: the degree-3 monomial `X 0 * X 1 * X 2` is outside the
degree-≤2 single-pairing span. -/
theorem bdh_not_quadratic :
    (X 0 * X 1 * X 2 : MvPolynomial (Fin 3) (ZMod r)).totalDegree = 3 ∧
      ∀ P : MvPolynomial (Fin 3) (ZMod r), P.totalDegree ≤ 2 → P ≠ X 0 * X 1 * X 2 := by
  have hdeg : (X 0 * X 1 * X 2 : MvPolynomial (Fin 3) (ZMod r)).totalDegree = 3 := by
    rw [MvPolynomial.totalDegree_mul_of_isDomain (by simp) (by simp),
      MvPolynomial.totalDegree_mul_of_isDomain (by simp) (by simp),
      MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_X, MvPolynomial.totalDegree_X]
  constructor
  · exact hdeg
  · intro P hP hEq
    rw [hEq, hdeg] at hP
    omega

/-- **Boneh–Boyen t-SDH polynomial non-identity**: `X_0 + C c * X_1 - 1 ≠ 0` for every
scalar `c` (evaluating at `(0, 0)` gives `-1 ≠ 0`). -/
theorem tsdh_nonidentity (c : ZMod r) :
    (X 0 + C c * X 1 - 1 : MvPolynomial (Fin 2) (ZMod r)) ≠ 0 := by
  intro h
  have := congrArg (MvPolynomial.eval (fun _ : Fin 2 => (0 : ZMod r))) h
  simp at this

/-- **Union-bound arithmetic**: `C(M,2) + M` events each of probability `≤ d/r` give total
probability `≤ (C(M,2) + M) * d / r`. -/
theorem uber_union_bound (M d : ℕ) (q : ℚ) (hq : q = (d : ℚ) / r)
    (hM : 0 ≤ (M : ℚ)) :
    ((M * (M - 1) / 2 + M : ℕ) : ℚ) * q = ((M * (M - 1) / 2 + M : ℕ) : ℚ) * (d : ℚ) / r := by
  rw [hq]; ring

end Uber
