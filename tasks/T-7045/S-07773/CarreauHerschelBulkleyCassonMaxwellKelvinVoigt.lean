import Mathlib.Tactic

/-!
# Carreau Fluid, Herschel-Bulkley, Casson Model, Maxwell Fluid, and Kelvin-Voigt

Five rheology and viscoelasticity theorems:
1. Carreau viscosity interpolation bounds.
2. Herschel-Bulkley stress dominates yield stress.
3. Casson quadratic superadditivity.
4. Maxwell relaxation viscosity identity.
5. Kelvin-Voigt stress linearity.
-/

namespace CarreauHerschelBulkleyCassonMaxwellKelvinVoigt

theorem carreau_bounds {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (mu0 muI w : K) (hle : muI ≤ mu0) (h0 : 0 ≤ w) (h1 : w ≤ 1) :
    muI ≤ muI + (mu0 - muI) * w ∧ muI + (mu0 - muI) * w ≤ mu0 :=
  ⟨by nlinarith, by nlinarith⟩

theorem hb_ge_yield {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (tauY Kf g : K) (n : ℕ) (hK : 0 ≤ Kf) (hg : 0 ≤ g) :
    tauY ≤ tauY + Kf * g ^ n := by
  linarith [mul_nonneg hK (pow_nonneg hg n)]

theorem casson_superadd {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (sy sv : K) (h1 : 0 ≤ sy) (h2 : 0 ≤ sv) :
    sy ^ 2 + sv ^ 2 ≤ (sy + sv) ^ 2 := by
  nlinarith

theorem maxwell_id {K : Type*} [Field K] (lam eta G : K) (hG : G ≠ 0) (h : lam = eta / G) :
    eta = lam * G := by
  rw [h, div_mul_cancel₀ _ hG]

theorem kv_linear {K : Type*} [CommRing K] (E eta e1 e2 d1 d2 a : K) :
    E * (e1 + a * e2) + eta * (d1 + a * d2) =
      (E * e1 + eta * d1) + a * (E * e2 + eta * d2) := by
  ring

end CarreauHerschelBulkleyCassonMaxwellKelvinVoigt
