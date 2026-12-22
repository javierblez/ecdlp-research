import Mathlib.Tactic

/-!
# Strang First Lemma, Babuska Inf-Sup, Minimax Duality, Slater, and Uzawa

Formalizes exact algebraic foundations of mixed finite elements and convex
duality: Strang's first lemma quasi-optimality bound, the `2x2` Babuska saddle-point
matrix inverse and Schur complement, weak minimax duality, quadratic Slater strong
duality with zero duality gap, and Uzawa dual-ascent contraction.
-/

/-- Strang's first lemma algebraic bound:
    if coercivity, continuity, and consistency defect yield
    `α * d^2 ≤ M * r * d + c * d` with `α > 0` and `d ≥ 0`, then
    `d ≤ (M * r + c) / α` (holds both when `d = 0` and `d > 0`). -/
theorem strang_first_lemma_algebraic {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (α M r c d : K)
    (hα : 0 < α) (hM : 0 ≤ M) (hr : 0 ≤ r) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hcoerc : α * d ^ 2 ≤ M * r * d + c * d) :
    d ≤ (M * r + c) / α := by
  rw [le_div_iff₀ hα]
  rcases eq_or_lt_of_le hd with rfl | hpos
  · rw [zero_mul]; exact add_nonneg (mul_nonneg hM hr) hc
  · nlinarith

/-- Babuska-Brezzi `2x2` saddle-point matrix `S = [[a, b], [b, 0]]` (`b ≠ 0`):
    exact determinant `-b^2 ≠ 0`, explicit block-Schur inverse
    `Sinv = [[0, 1/b], [1/b, -a/b^2]]`, and exact left/right inverse identities. -/
theorem babuska_saddle_point_matrix {K : Type} [Field K] (a b : K) (hb : b ≠ 0) :
    let S : Matrix (Fin 2) (Fin 2) K := Matrix.of ![![a, b], ![b, 0]]
    let Sinv : Matrix (Fin 2) (Fin 2) K := Matrix.of ![![0, 1 / b], ![1 / b, -a / b ^ 2]]
    S.det = -b ^ 2 ∧
    S * Sinv = (1 : Matrix (Fin 2) (Fin 2) K) ∧
    Sinv * S = (1 : Matrix (Fin 2) (Fin 2) K) := by
  intro S Sinv
  refine ⟨by rw [Matrix.det_fin_two]; simp [S]; ring, ?_, ?_⟩
  · ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;>
      (simp only [S, Sinv, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply, Fin.isValue, Fin.zero_eta, Fin.mk_one, ↓reduceIte, show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide];
       field_simp [hb]; try ring)
  · ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;>
      (simp only [S, Sinv, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply, Fin.isValue, Fin.zero_eta, Fin.mk_one, ↓reduceIte, show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide];
       field_simp [hb]; try ring)

/-- Weak minimax (inf-sup) duality plus exact saddle point for `L(x, y) = x^2 - y^2`:
    for any `L : α → β → K`, any lower bound `ax` on `y ↦ L x y` and upper bound
    `by_` on `x ↦ L x y` satisfy `ax ≤ by_`; and `(0, 0)` is a saddle point of `x^2 - y^2`. -/
theorem inf_sup_minimax_weak_duality {α β K : Type*} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] (L : α → β → K) (x : α) (y : β) (ax by_ : K)
    (hl : ∀ y', ax ≤ L x y') (hu : ∀ x', L x' y ≤ by_) (u v : K) :
    ax ≤ by_ ∧
    (0 : K) ^ 2 - v ^ 2 ≤ (0 : K) ^ 2 - (0 : K) ^ 2 ∧
    (0 : K) ^ 2 - (0 : K) ^ 2 ≤ u ^ 2 - (0 : K) ^ 2 := by
  refine ⟨le_trans (hl y) (hu x), ?_, ?_⟩ <;> nlinarith [sq_nonneg u, sq_nonneg v]

/-- Quadratic Slater strong duality for `min x^2 s.t. x ≤ c`:
    the Lagrange dual `d(lam) = -lam^2 / 4 - lam * c` satisfies weak duality
    `d(lam) ≤ x^2` for every feasible `x ≤ c` and `lam ≥ 0`, and achieves ZERO
    duality gap at `lam* = -2 * c` (for active constraint `c < 0`) and `lam* = 0` (`c ≥ 0`). -/
theorem slater_strong_duality_quadratic {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (x c lam : K) (hfeas : x ≤ c) (hlam : 0 ≤ lam) :
    let d (t : K) := -t ^ 2 / 4 - t * c
    d lam ≤ x ^ 2 ∧
    (c < 0 → d (-2 * c) = c ^ 2) ∧
    (0 ≤ c → d 0 = 0) := by
  intro d
  refine ⟨?_, ?_, ?_⟩
  · have hlag : d lam ≤ x ^ 2 + lam * (x - c) := by
      simp only [d]; nlinarith [sq_nonneg (x + lam / 2)]
    have hneg : lam * (x - c) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hlam (sub_nonpos.mpr hfeas)
    linarith
  · intro _; simp only [d]; ring
  · intro _; simp only [d]; ring

/-- Uzawa dual-ascent contraction for the equality-constrained quadratic saddle point
    `min x^2 / 2 s.t. b * x = c` (`b ≠ 0`):
    eliminating `x = -b * lam` yields dual update `lam_{k+1} = lam_k + ρ * (b * x - c)`
    which contracts `|lam_{k+1} - lam*| = |1 - ρ * b^2| * |lam_k - lam*|`. -/
theorem uzawa_saddle_point_contraction {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (b c ρ lam : K) (hb : b ≠ 0)
    (hρ0 : 0 < ρ) (hρ1 : ρ * b ^ 2 < 2) :
    let lamStar := -c / b ^ 2
    let lamNext := lam + ρ * (b * (-b * lam) - c)
    lamNext - lamStar = (1 - ρ * b ^ 2) * (lam - lamStar) ∧
    |1 - ρ * b ^ 2| < 1 := by
  intro lamStar lamNext
  have hb2 : 0 < b ^ 2 := sq_pos_of_ne_zero hb
  refine ⟨?_, ?_⟩
  · simp only [lamNext, lamStar]
    field_simp [ne_of_gt hb2]
    ring
  · rw [abs_lt]
    constructor <;> nlinarith
