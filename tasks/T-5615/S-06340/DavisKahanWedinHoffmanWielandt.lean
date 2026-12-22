import Mathlib.Tactic

/-!
# Davis-Kahan, Hoffman-Wielandt, Ky Fan/Schatten Norms, and RIP

Formalizes exact spectral-perturbation and matrix-norm inequalities: the `2x2`
Davis-Kahan `sin(2θ)` perturbation identity and bound, Hoffman-Wielandt optimal
eigenvalue pairing, Ky Fan / Frobenius / Schatten-infinity norm sandwich, the
Candes-Tao restricted isometry property (RIP) orthogonality lemma, and
nuclear-vs-Frobenius matrix-completion bounds.
-/

/-- Davis-Kahan `2x2` symmetric `sin(2θ)` perturbation bound:
    for spectral gap `δ = lam1 - lam2 ≠ 0` and off-diagonal perturbation `ε`,
    `sin^2(2θ) = 4 * ε^2 / (δ^2 + 4 * ε^2) ≤ 4 * ε^2 / δ^2` (and `< 1` for `δ ≠ 0`). -/
theorem davis_kahan_sin_theta_2x2 {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (lam1 lam2 ε : K) (hgap : lam1 ≠ lam2) :
    let δ := lam1 - lam2
    let s2 := 4 * ε ^ 2 / (δ ^ 2 + 4 * ε ^ 2)
    0 ≤ s2 ∧ s2 < 1 ∧ s2 ≤ 4 * ε ^ 2 / δ ^ 2 := by
  intro δ s2
  have hδ2 : 0 < δ ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hgap)
  have hden : 0 < δ ^ 2 + 4 * ε ^ 2 := by nlinarith [sq_nonneg ε]
  refine ⟨div_nonneg (by positivity) (le_of_lt hden), ?_, ?_⟩
  · simp only [s2]; rw [div_lt_one hden]; linarith
  · simp only [s2]
    exact div_le_div_of_nonneg_left (by positivity) hδ2 (by nlinarith [sq_nonneg ε])

/-- Hoffman-Wielandt optimal pairing inequality on `2` sorted eigenvalues:
    if `a1 ≤ a2` and `b1 ≤ b2`, then
    `(a1 - b1)^2 + (a2 - b2)^2 ≤ (a1 - b2)^2 + (a2 - b1)^2`
    with exact gap `2 * (a2 - a1) * (b2 - b1) ≥ 0`. -/
theorem hoffman_wielandt_pairing_2x2 {K : Type} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] (a1 a2 b1 b2 : K) (ha : a1 ≤ a2) (hb : b1 ≤ b2) :
    ((a1 - b2) ^ 2 + (a2 - b1) ^ 2) - ((a1 - b1) ^ 2 + (a2 - b2) ^ 2) =
      2 * (a2 - a1) * (b2 - b1) ∧
    (a1 - b1) ^ 2 + (a2 - b2) ^ 2 ≤ (a1 - b2) ^ 2 + (a2 - b1) ^ 2 := by
  have hid : ((a1 - b2) ^ 2 + (a2 - b1) ^ 2) - ((a1 - b1) ^ 2 + (a2 - b2) ^ 2) =
      2 * (a2 - a1) * (b2 - b1) := by ring
  refine ⟨hid, ?_⟩
  have hnn : 0 ≤ 2 * (a2 - a1) * (b2 - b1) :=
    mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr ha)) (sub_nonneg.mpr hb)
  linarith

/-- Ky Fan / Schatten-1 / Frobenius / spectral-norm sandwich for singular values
    `s1 ≥ s2 ≥ 0` (squared form, zero square roots):
    `s1^2 ≤ s1^2 + s2^2 ≤ (s1 + s2)^2 ≤ 2 * (s1^2 + s2^2)`. -/
theorem ky_fan_schatten_norm_sandwich {K : Type} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] (s1 s2 : K) (hs1 : 0 ≤ s1) (hs2 : 0 ≤ s2) :
    s1 ^ 2 ≤ s1 ^ 2 + s2 ^ 2 ∧
    s1 ^ 2 + s2 ^ 2 ≤ (s1 + s2) ^ 2 ∧
    (s1 + s2) ^ 2 ≤ 2 * (s1 ^ 2 + s2 ^ 2) := by
  exact ⟨by nlinarith [sq_nonneg s2], by nlinarith, by nlinarith [sq_nonneg (s1 - s2)]⟩

/-- Candes-Tao Restricted Isometry Property (RIP) orthogonality lemma:
    if `||Au + Av||^2 ∈ [2*(1 - δ), 2*(1 + δ)]` and
    `||Au - Av||^2 ∈ [2*(1 - δ), 2*(1 + δ)]` (from unit orthogonal `u, v`),
    the parallelogram law gives `|ip| ≤ δ` where `4 * ip = ||Au + Av||^2 - ||Au - Av||^2`. -/
theorem restricted_isometry_orthogonality_lemma {K : Type} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] (nplus nminus δ ip : K)
    (hpara : 4 * ip = nplus - nminus)
    (hp0 : 2 * (1 - δ) ≤ nplus) (hp1 : nplus ≤ 2 * (1 + δ))
    (hm0 : 2 * (1 - δ) ≤ nminus) (hm1 : nminus ≤ 2 * (1 + δ)) :
    |ip| ≤ δ := by
  rw [abs_le]
  constructor <;> linarith

/-- Nuclear-norm vs Frobenius-norm ratio check for matrix completion:
    rank-1 matrix (`s = (s1, 0)`) has `||A||_*^2 = ||A||_F^2`, whereas rank-2
    identity `I_2` (`s = (1, 1)`) achieves the sharp upper ratio `||I_2||_*^2 = 2 * ||I_2||_F^2`. -/
theorem matrix_completion_nuclear_vs_rank (s1 : ℚ) :
    (s1 + 0) ^ 2 = s1 ^ 2 + 0 ^ 2 ∧
    ((1 : ℚ) + 1) ^ 2 = 2 * ((1 : ℚ) ^ 2 + 1 ^ 2) := by
  constructor <;> ring
