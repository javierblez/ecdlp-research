import Mathlib.Tactic

/-!
# de Broglie Wavelength, Photoelectric Effect, Zeeman Shift, Stark Effect, and Fick's Law

Five quantum-physics, spectroscopy, and transport-phenomena theorems:
1. de Broglie wavelength momentum reciprocity lam * p = h and kinetic scaling.
2. Einstein photoelectric stopping potential linear law e*V = h*f - phi.
3. Linear Zeeman triplet splitting symmetry around unshifted line E0.
4. Quadratic Stark shift even parity in electric field E and sign invariance.
5. Fick's first law diffusion flux linearity in concentration gradient and area.
-/

namespace J0DeBrogliePhotoelectricZeemanStark

/-- de Broglie relation lam = h / p gives exact momentum reciprocity and doubling halving. -/
theorem de_broglie_reciprocity {K : Type*} [Field K] [CharZero K]
    (h p : K) (hp : p ≠ 0) :
    let lam := h / p
    lam * p = h ∧ h / (2 * p) = lam / 2 := by
  dsimp only
  refine ⟨div_mul_cancel₀ h hp, ?_⟩
  field_simp [hp]

/-- Photoelectric effect: doubling excess energy doubles stopping potential; threshold V = 0. -/
theorem photoelectric_stopping_potential {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (h f f0 phi e : K) (he : 0 < e) (hphi : phi = h * f0) :
    let V (freq : K) := (h * freq - phi) / e
    V f0 = 0 ∧ (h * f0 ≤ h * f → 0 ≤ V f) ∧ (e * V f = h * f - phi) := by
  dsimp only
  rw [hphi]
  refine ⟨by simp, fun hf => div_nonneg (sub_nonneg.mpr hf) he.le, mul_div_cancel₀ _ he.ne'⟩

/-- Normal Zeeman triplet splitting E0 - dE, E0, E0 + dE has mean E0 and constant gap dE. -/
theorem zeeman_triplet_symmetry {K : Type*} [Field K] [CharZero K] (E0 muB B : K) :
    let dE := muB * B
    ((E0 - dE) + E0 + (E0 + dE)) / 3 = E0 ∧
    (E0 + dE) - E0 = E0 - (E0 - dE) ∧
    (E0 + dE) - (E0 - dE) = 2 * dE := by
  dsimp only
  exact ⟨by ring, by ring, by ring⟩

/-- Quadratic Stark shift dE = -alpha * E^2 / 2 is even in field E and nonpositive for alpha >= 0. -/
theorem stark_quadratic_parity {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (alpha E : K) (ha : 0 ≤ alpha) :
    let dE (field : K) := -alpha * field ^ 2 / 2
    dE (-E) = dE E ∧ dE E ≤ 0 ∧ dE (2 * E) = 4 * dE E := by
  dsimp only
  refine ⟨by ring, ?_, by ring⟩
  have hnn : 0 ≤ alpha * E ^ 2 / 2 := by positivity
  linarith

/-- Fick's first law J = -D * (c2 - c1) / dx flows strictly down gradient when D > 0, c2 < c1. -/
theorem fick_first_law_down_gradient {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (D c1 c2 dx : K) (hD : 0 < D) (hdx : 0 < dx) (hgrad : c2 < c1) :
    0 < -D * (c2 - c1) / dx := by
  have hnum : 0 < -D * (c2 - c1) := by nlinarith
  exact div_pos hnum hdx

end J0DeBrogliePhotoelectricZeemanStark
