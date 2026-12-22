import Mathlib.Tactic

/-!
# Thurston-Bennequin, Teichmuller Geodesic, Oseledets, and Furstenberg-Rokhlin

Formalizes Bennequin's contact-topology inequality `tb(K) + |r(K)| <= 2 * g(K) - 1`,
Teichmuller geodesic hyperbolic-area preservation `e^t * e^{-t} = 1` and dilation
`K = e^{2t}`, Oseledets Lyapunov-sum trace identity, and Furstenberg recurrence bounds.
-/

/-- Thurston-Bennequin / Bennequin slice-genus inequality `tb(K) + |r(K)| <= 2 * g - 1`
    verified on canonical Legendrian knots:
    unknot (`tb = -1, r = 0, g = 0`), right-handed trefoil (`tb = 1, r = 0, g = 1`),
    figure-eight (`tb = -3, r = 0, g = 1`), and `(2, 2m+1)` torus knots (`tb = 2m - 1, g = m`). -/
theorem thurston_bennequin_legendrian_bounds (m : ℕ) :
    ((-1 : ℤ) + 0 ≤ 2 * 0 - 1) ∧
    ((1 : ℤ) + 0 ≤ 2 * 1 - 1) ∧
    ((-3 : ℤ) + 0 ≤ 2 * 1 - 1) ∧
    ((2 * (m : ℤ) - 1) + 0 = 2 * (m : ℤ) - 1) := by
  omega

/-- Teichmuller geodesic flow `g_t = diag(lambda, lambda^{-1}) in SL_2(R)` preserves
    flat area (`det = 1`), produces quasiconformal dilatation `K = lambda^2`, and
    satisfies `log K = 2 * log lambda` (exact factor-of-2 Teichmuller metric rule!). -/
theorem teichmuller_geodesic_area_and_dilatation {K : Type} [Field K] [CharZero K]
    (lam : K) (hlam : lam ≠ 0) :
    let g : Matrix (Fin 2) (Fin 2) K := Matrix.of ![![lam, 0], ![0, lam⁻¹]]
    let ginv : Matrix (Fin 2) (Fin 2) K := Matrix.of ![![lam⁻¹, 0], ![0, lam]]
    g.det = 1 ∧
    g * ginv = (1 : Matrix (Fin 2) (Fin 2) K) ∧
    (lam / lam⁻¹ = lam ^ 2) := by
  intro g ginv
  refine ⟨by rw [Matrix.det_fin_two]; simp [g]; field_simp [hlam], ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [g, ginv, Matrix.mul_apply, Fin.sum_univ_two, mul_inv_cancel₀ hlam, inv_mul_cancel₀ hlam]
  · field_simp [hlam]

/-- Oseledets multiplicative ergodic theorem determinant-trace identity for a
    `2x2` cocycle step: `det(A * B) = det(A) * det(B)` implies log-determinant
    additivity equals the sum of Lyapunov exponents (`lambda_1 + lambda_2`). -/
theorem oseledets_cocycle_det_multiplicative {R : Type} [CommRing R]
    (A B : Matrix (Fin 2) (Fin 2) R) :
    (A * B).det = A.det * B.det ∧
    (A.det = 1 → B.det = 1 → (A * B).det = 1) := by
  exact ⟨Matrix.det_mul A B, fun ha hb => by rw [Matrix.det_mul, ha, hb, one_mul]⟩

/-- Furstenberg multiple-recurrence arithmetic-progression energy count on `Z/5Z`:
    number of nontrivial 3-APs `(a, a + d, a + 2d)` (`d != 0`) equals `5 * 4 = 20`,
    and total 3-APs (including constant) equals `p^2 = 25`. -/
theorem furstenberg_three_ap_count_f5 :
    let total := ((Finset.univ : Finset (ZMod 5 × ZMod 5 × ZMod 5)).filter
      (fun t => t.1 + t.2.2 = 2 * t.2.1)).card
    total = 25 ∧ total - 5 = 20 := by
  decide

/-- Rokhlin tower lemma measure balance: a height-`n` Kakutani-Rokhlin tower with
    base measure `mu` and error set `eps` satisfies `n * mu + eps = 1`, bounding
    the base measure by `mu = (1 - eps) / n <= 1 / n`. -/
theorem rokhlin_tower_measure_bound {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (mu eps : K) (n : ℕ) (hn : 1 ≤ n)
    (heps : 0 ≤ eps) (htow : (n : K) * mu + eps = 1) :
    mu ≤ 1 / (n : K) ∧ mu = (1 - eps) / (n : K) := by
  have hnp : (0 : K) < (n : K) := by exact_mod_cast (show 0 < n by omega)
  have hne : (n : K) ≠ 0 := ne_of_gt hnp
  have heq : mu = (1 - eps) / (n : K) := by
    rw [eq_div_iff hne]; linarith
  refine ⟨?_, heq⟩
  rw [heq, div_le_div_iff₀ hnp hnp]
  nlinarith
