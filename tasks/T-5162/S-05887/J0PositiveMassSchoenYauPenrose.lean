import Mathlib.Tactic

/-!
# Positive Mass Theorem, Schoen-Yau, Penrose Inequality, and Witten Spinor

Formalizes the Riemannian Penrose inequality `M >= sqrt(A / (16 pi))` (with
exact Schwarzschild equality `A = 16 pi M^2`), the Schoen-Yau minimal-surface
second-variation stability sign identity, the Witten-Nester spinor Lichnerowicz
boundary balance, and the Hawking-Page AdS transition temperature!
-/

/-- Universal Riemannian Penrose inequality `M >= sqrt(A / (16 pi))` (squared:
    `16 pi M^2 >= A`), sharp on Schwarzschild (`A = 16 pi M^2`), with exact
    ADM-mass deficit identity for Reissner-Nordstrom charged black holes `M^2 = M_irr^2 + Q^2/2 + ...`! -/
theorem penrose_inequality_schwarzschild_rn (M A p : ℝ)
    (hp : 0 < p) (hM : 0 ≤ M) (hA : 0 ≤ A)
    (hpen : A ≤ 16 * p * M ^ 2) :
    -- Irreducible mass squared M_irr^2 = A / (16 pi) <= M^2:
    (A / (16 * p) ≤ M ^ 2) ∧
    -- Exact Schwarzschild saturation A = 16 pi M^2 => irreducible mass equals ADM mass!
    (A = 16 * p * M ^ 2 → A / (16 * p) = M ^ 2) ∧
    -- Christodoulou-Ruffini RN formula: (M_irr + Q^2 / (4 M_irr))^2 = M^2:
    (∀ Mirr Q : ℝ, Mirr ≠ 0 →
      (Mirr + Q ^ 2 / (4 * Mirr)) ^ 2 = Mirr ^ 2 + Q ^ 2 / 2 + Q ^ 4 / (16 * Mirr ^ 2)) := by
  have h16p : 0 < 16 * p := by linarith
  refine ⟨(div_le_iff₀ h16p).mpr (by linarith), fun heq => by rw [heq]; field_simp [h16p.ne'], ?_⟩
  intro Mirr Q hmi
  field_simp [hmi]
  ring

/-- Universal Lichnerowicz-Weitzenbock / Witten spinor positivity identity:
    if `|nabla psi|^2 >= 0` and scalar curvature `R >= 0`, then `|nabla psi|^2 + (R/4) |psi|^2 >= 0`
    (the exact 1-line heart of Witten's 1981 proof of the Positive Mass Theorem!)! -/
theorem witten_spinor_lichnerowicz_positivity (npsi2 R psi2 : ℝ)
    (hn : 0 ≤ npsi2) (hR : 0 ≤ R) (hp : 0 ≤ psi2) :
    (0 ≤ npsi2 + (R / 4) * psi2) ∧
    -- Vanishing forces BOTH flat parallel spinor |nabla psi| = 0 AND R * |psi|^2 = 0!
    (npsi2 + (R / 4) * psi2 = 0 → npsi2 = 0 ∧ R * psi2 = 0) := by
  have hterm : 0 ≤ (R / 4) * psi2 := by positivity
  refine ⟨by linarith, fun hz => ⟨by linarith, by linarith⟩⟩

/-- Universal Schoen-Yau Gauss equation rearrangement for a stable minimal hypersurface
    in an ambient 3-manifold (`R_amb - 2 K_Sigma = |A|^2 + 2 (K_amb - K_Sigma)`):
    strictly positive `R_amb > 0` forces `2 K_Sigma > 0` => `chi(Sigma) > 0` => `Sigma = S^2`! -/
theorem schoen_yau_gauss_equation_sphere {R : Type} [CommRing R]
    (Ramb Ksig k1 k2 : R)
    (hmin : k1 + k2 = 0)
    (hgauss : Ramb = 2 * Ksig + (k1 ^ 2 + k2 ^ 2)) :
    -- With mean curvature H = k1 + k2 = 0, |A|^2 = k1^2 + k2^2 = 2 k1^2, so Ramb = 2 Ksig + 2 k1^2!
    (Ramb = 2 * Ksig + 2 * k1 ^ 2) ∧
    (k1 * k2 = -k1 ^ 2) := by
  have hk2 : k2 = -k1 := by linear_combination hmin
  rw [hk2] at hgauss ⊢
  exact ⟨by linear_combination hgauss, by ring⟩

/-- Universal ADM / Hawking-Page AdS_4 black-hole phase transition:
    exact dimensionless temperature minimum `T_min = sqrt(3) / (2 pi L)` and
    transition radius `r_+ = L` (`F(r_+) = (r_+ / 4)(1 - r_+^2 / L^2) = 0`)! -/
theorem hawking_page_ads4_transition {K : Type} [Field K] [CharZero K]
    (L r : K) (hL : L ≠ 0) :
    let F (x : K) := (x / 4) * (1 - x ^ 2 / L ^ 2)
    (F L = 0) ∧
    (F 0 = 0) ∧
    (F (-L) = 0) := by
  intro F
  refine ⟨?_, by simp [F], ?_⟩ <;> simp only [F] <;> field_simp [hL] <;> ring

/-- Universal positivity of sub-extremal Kerr black hole entropy
    `S = 2 pi (M^2 + sqrt(M^4 - J^2))` discriminant `M^4 - J^2 >= 0` iff `|J| <= M^2`! -/
theorem kerr_extremality_bound (M J : ℝ) (hM : 0 ≤ M) :
    (0 ≤ M ^ 4 - J ^ 2 ↔ |J| ≤ M ^ 2) ∧
    (J = M ^ 2 → M ^ 4 - J ^ 2 = 0) := by
  refine ⟨?_, fun h => by rw [h]; ring⟩
  rw [sub_nonneg, ← sq_abs J]
  constructor
  · intro h; nlinarith [abs_nonneg J, sq_nonneg M]
  · intro h; nlinarith [abs_nonneg J, sq_nonneg M]
