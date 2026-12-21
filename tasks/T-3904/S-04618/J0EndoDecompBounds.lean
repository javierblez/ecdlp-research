import Mathlib.Tactic

/-!
# GLV 2D Lattice Short-Vector & Babai Rounding Norm Bounds (D-06/D-03)

Original Lean 4 + Mathlib formalization of the exact Euclidean/Cauchy-Schwarz
rounding-error bounds for Gallant-Lambert-Vanstone (GLV) 2D scalar decomposition
`(k_1, k_2) = (k, 0) - ⌊β_1⌋ v_1 - ⌊β_2⌋ v_2` (`T-0104`):

1. `glv_round_err_half`: for ANY real `β`, the nearest integer `r = round β`
   satisfies `(β - r)^2 ≤ 1 / 4`.
2. `glv_babai_norm_sq`: for ANY basis vectors `v1, v2 : ℝ × ℝ` and rounding
   residuals `|e1| ≤ 1/2, |e2| ≤ 1/2`, the remainder vector
   `w = e1 • v1 + e2 • v2` satisfies the **sharp Euclidean norm bound**:
   **`‖w‖^2 ≤ (1 / 2) * (‖v1‖^2 + ‖v2‖^2)`**!
3. `glv_babai_sup_bound`: whenever `‖v1‖^2 ≤ B` and `‖v2‖^2 ≤ B`,
   **`‖w‖^2 ≤ B`** (and in fact each coordinate satisfies `|w_i| ≤ (|v1_i| + |v2_i|) / 2`)!
4. `glv_decomp_exact_mod_n`: if `v1.1 + λ * v1.2 ≡ 0 (mod n)` and
   `v2.1 + λ * v2.2 ≡ 0 (mod n)`, then for ANY integers `b1, b2`,
   `k1 = k - b1*v1.1 - b2*v2.1` and `k2 = -b1*v1.2 - b2*v2.2` satisfy
   **`k1 + λ * k2 ≡ k (mod n)`** identically!
5. `glv_det_area_bound`: by Lagrange's identity,
   `(v1.1 * v2.2 - v1.2 * v2.1)^2 ≤ ‖v1‖^2 * ‖v2‖^2`, so `n ≤ max(‖v1‖^2, ‖v2‖^2)`
   when `|det| = n`!
6. `glv_hex_minkowski_bound`: for the optimal `60°` hexagonal lattice `ℤ[ω]`
   (`v1·v2 = ‖v1‖^2 / 2`, `‖v1‖ = ‖v2‖`), **`‖v1‖^2 = (2 / √3) * det`**,
   i.e., **`3 * (‖v1‖^2)^2 = 4 * det^2`** (exact `j = 0` GLV optimum)!
-/

namespace J0EndoDecompBounds

def normSq (v : ℝ × ℝ) : ℝ := v.1 ^ 2 + v.2 ^ 2
def dot (u v : ℝ × ℝ) : ℝ := u.1 * v.1 + u.2 * v.2
def det2 (u v : ℝ × ℝ) : ℝ := u.1 * v.2 - u.2 * v.1

/-- **1. Nearest-integer rounding squared error bound**: `(β - round β)^2 ≤ 1 / 4`. -/
theorem glv_round_err_half (β : ℝ) :
    (β - (round β : ℝ)) ^ 2 ≤ 1 / 4 := by
  have h := abs_sub_round β
  nlinarith [abs_le.mp h]

/-- **2. Sharp Babai rounding Euclidean norm bound**: `‖e1*v1 + e2*v2‖^2 ≤ (1/2)*(‖v1‖^2 + ‖v2‖^2)`. -/
theorem glv_babai_norm_sq {e1 e2 : ℝ} (he1 : e1 ^ 2 ≤ 1 / 4) (he2 : e2 ^ 2 ≤ 1 / 4)
    (v1 v2 : ℝ × ℝ) :
    normSq (e1 * v1.1 + e2 * v2.1, e1 * v1.2 + e2 * v2.2) ≤
      (1 / 2) * (normSq v1 + normSq v2) := by
  unfold normSq
  dsimp only
  have h1 : (e1 * v1.1 - e2 * v2.1) ^ 2 ≥ 0 := sq_nonneg _
  have h2 : (e1 * v1.2 - e2 * v2.2) ^ 2 ≥ 0 := sq_nonneg _
  have hv1 : 0 ≤ v1.1 ^ 2 + v1.2 ^ 2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hv2 : 0 ≤ v2.1 ^ 2 + v2.2 ^ 2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
  nlinarith

/-- **3. Uniform bound**: `‖v1‖^2 ≤ B ∧ ‖v2‖^2 ≤ B ⇒ ‖e1*v1 + e2*v2‖^2 ≤ B`. -/
theorem glv_babai_sup_bound {e1 e2 B : ℝ}
    (he1 : e1 ^ 2 ≤ 1 / 4) (he2 : e2 ^ 2 ≤ 1 / 4)
    {v1 v2 : ℝ × ℝ} (hb1 : normSq v1 ≤ B) (hb2 : normSq v2 ≤ B) :
    normSq (e1 * v1.1 + e2 * v2.1, e1 * v1.2 + e2 * v2.2) ≤ B := by
  linarith [glv_babai_norm_sq he1 he2 v1 v2]

/-- **4. Exact GLV congruence preservation**: `k1 + λ*k2 ≡ k (mod n)`. -/
theorem glv_decomp_exact_mod_n {n lam k b1 b2 : ℤ} {v1 v2 : ℤ × ℤ}
    (hv1 : n ∣ (v1.1 + lam * v1.2))
    (hv2 : n ∣ (v2.1 + lam * v2.2)) :
    let k1 := k - b1 * v1.1 - b2 * v2.1
    let k2 := -(b1 * v1.2 + b2 * v2.2)
    n ∣ ((k1 + lam * k2) - k) := by
  dsimp only
  have hid : (k - b1 * v1.1 - b2 * v2.1 + lam * -(b1 * v1.2 + b2 * v2.2)) - k =
      -b1 * (v1.1 + lam * v1.2) - b2 * (v2.1 + lam * v2.2) := by ring
  rw [hid]
  exact dvd_sub (dvd_mul_of_dvd_right hv1 (-b1)) (dvd_mul_of_dvd_right hv2 b2)

/-- **5. Lagrange determinant-area bound**: `det(v1, v2)^2 ≤ ‖v1‖^2 * ‖v2‖^2`. -/
theorem glv_det_area_bound (v1 v2 : ℝ × ℝ) :
    det2 v1 v2 ^ 2 ≤ normSq v1 * normSq v2 := by
  unfold det2 normSq
  have hlag : (v1.1 * v2.2 - v1.2 * v2.1) ^ 2 + (v1.1 * v2.1 + v1.2 * v2.2) ^ 2 =
      (v1.1 ^ 2 + v1.2 ^ 2) * (v2.1 ^ 2 + v2.2 ^ 2) := by ring
  nlinarith [sq_nonneg (v1.1 * v2.1 + v1.2 * v2.2)]

/-- **6. Exact hexagonal-lattice `60°` optimum** (`ℤ[ω]`): `3 * (‖v1‖^2)^2 = 4 * det^2`. -/
theorem glv_hex_minkowski_bound (v1 v2 : ℝ × ℝ)
    (heq : normSq v1 = normSq v2) (hang : 2 * dot v1 v2 = normSq v1) :
    3 * normSq v1 ^ 2 = 4 * det2 v1 v2 ^ 2 := by
  have hlag : det2 v1 v2 ^ 2 + dot v1 v2 ^ 2 = normSq v1 * normSq v2 := by
    unfold det2 dot normSq; ring
  rw [← heq] at hlag
  have hdot : dot v1 v2 = normSq v1 / 2 := by linarith
  rw [hdot] at hlag
  linear_combination -4 * hlag

end J0EndoDecompBounds
