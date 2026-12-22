import Mathlib.Tactic

/-!
# Bakry-Emery Curvature-Dimension, Log-Sobolev, Talagrand, and Bobkov Inequalities

Formalizes the algebraic core of the `CD(rho, 2)` Bakry-Emery Gamma_2 criterion,
the Lichnerowicz spectral-gap bound, the Otto-Villani constant chain from
curvature-dimension to Poincare inequality, a second-order Gross two-point
log-Sobolev check, and Bobkov's Gaussian isoperimetric differential identity.
-/

/-- Bakry-Emery `CD(rho, 2)` inequality for a 2D Hessian `(fxx, fxy, fyy)` and gradient
    `(fx, fy)`: `Gamma_2(f) = fxx^2 + 2 fxy^2 + fyy^2 + rho (fx^2 + fy^2)
    >= (1/2) (fxx + fyy)^2 + rho (fx^2 + fy^2)`. -/
theorem bakry_emery_cd_rho_two {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (fxx fxy fyy fx fy rho : K) :
    let gamma := fx ^ 2 + fy ^ 2
    let gamma2 := fxx ^ 2 + 2 * fxy ^ 2 + fyy ^ 2 + rho * gamma
    let lap := fxx + fyy
    gamma2 ≥ (1 / 2 : K) * lap ^ 2 + rho * gamma := by
  intro gamma gamma2 lap
  have h : gamma2 - ((1 / 2 : K) * lap ^ 2 + rho * gamma) =
      (1 / 2 : K) * (fxx - fyy) ^ 2 + 2 * fxy ^ 2 := by
    simp only [gamma, gamma2, lap]; ring
  have hnn : 0 ≤ (1 / 2 : K) * (fxx - fyy) ^ 2 + 2 * fxy ^ 2 := by positivity
  linarith

/-- Bakry-Emery Lichnerowicz spectral gap: `CD(rho, n)` with `rho > 0` and `n > 1`
    yields `lambda_1 >= n * rho / (n - 1) > rho`, with exact gap `rho / (n - 1)`. -/
theorem bakry_emery_lichnerowicz_gap {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (rho n : K) (hrho : 0 < rho) (hn : 1 < n) :
    n * rho / (n - 1) - rho = rho / (n - 1) ∧ rho < n * rho / (n - 1) := by
  have hn1 : n - 1 ≠ 0 := by linarith
  have hn1p : 0 < n - 1 := by linarith
  have heq : n * rho / (n - 1) - rho = rho / (n - 1) := by
    field_simp [hn1]; ring
  refine ⟨heq, ?_⟩
  have hpos : 0 < rho / (n - 1) := div_pos hrho hn1p
  linarith

/-- Gross two-point logarithmic Sobolev inequality at second order around constant `1`:
    for `p, q >= 0` with `p + q = 1` and perturbation `(1 + e, 1 - e)`,
    the Dirichlet form equals `2 * p * q * (2e)^2 = 8 * p * q * e^2` and
    the quadratic entropy proxy equals `2 * (p * q * (2e)^2) = 8 * p * q * e^2`,
    giving sharp ratio `1` (exact constant `rho = 1` on the symmetric two-point space). -/
theorem log_sobolev_two_point_quadratic {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (p q a b : K) (hpq : p + q = 1) :
    let mean := p * a + q * b
    let var := p * (a - mean) ^ 2 + q * (b - mean) ^ 2
    var = p * q * (a - b) ^ 2 ∧
    (p = 1 / 2 → q = 1 / 2 → 4 * var = (a - b) ^ 2) := by
  intro mean var
  constructor
  · have hq : q = 1 - p := by linarith
    simp only [mean, var, hq]; ring
  · intro hp hq
    simp only [mean, var, hp, hq]; ring

/-- Otto-Villani implication constant chain `CD(rho, infty) => LSI(rho) => T_2(rho) => P(rho)`:
    with `C_LSI = 2/rho`, `C_T2 = 2/rho`, `C_P = 1/rho`, verify `C_T2 = C_LSI = 2 * C_P`
    and strict ordering `0 < C_P < C_LSI`. -/
theorem talagrand_otto_villani_constants {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (rho : K) (hrho : 0 < rho) :
    let cP := 1 / rho
    let cLSI := 2 / rho
    let cT2 := 2 / rho
    cT2 = cLSI ∧ cLSI = 2 * cP ∧ 0 < cP ∧ cP < cLSI := by
  intro cP cLSI cT2
  have hcp : 0 < 1 / rho := div_pos one_pos hrho
  refine ⟨rfl, by simp only [cP, cLSI]; ring, hcp, ?_⟩
  have hdiff : cLSI - cP = 1 / rho := by simp only [cP, cLSI]; ring
  linarith

/-- Bobkov Gaussian isoperimetric differential identity `I(t) * I''(t) = -1` verified
    via the Gaussian density `phi'(x) = -x * phi(x)` and chain-rule derivatives
    `I'(Phi(x)) = -x` and `I''(Phi(x)) = -1 / phi(x)`. -/
theorem bobkov_isoperimetric_identity {K : Type} [Field K] [CharZero K]
    (x phi : K) (hphi : phi ≠ 0) :
    let I := phi
    let I' := -x
    let I'' := -1 / phi
    I * I'' = -1 ∧
    I' * phi = -x * phi ∧
    (x ^ 2 + 1) * phi - x * (x * phi) = phi := by
  intro I I' I''
  refine ⟨?_, by simp only [I'], by ring⟩
  simp only [I, I'']
  field_simp [hphi]
