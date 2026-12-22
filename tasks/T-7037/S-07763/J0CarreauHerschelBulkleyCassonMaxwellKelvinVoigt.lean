import Mathlib.Tactic

/-!
# Carreau Fluid, Herschel-Bulkley, Casson Model, Maxwell Fluid, and Kelvin-Voigt

Five rheology and viscoelasticity theorems:
1. Carreau bounded interpolation mu_inf + (mu_0 - mu_inf) * w lies in [mu_inf, mu_0] for w in [0, 1].
2. Herschel-Bulkley yield stress tau_y + K * g^n >= tau_y for nonnegative K, g.
3. Casson constitutive law tau = (sy + sv)^2 satisfies tau >= sy^2 + sv^2 for sy, sv >= 0.
4. Maxwell fluid relaxation time lam = eta / G implies eta = lam * G.
5. Kelvin-Voigt parallel stress E * eps + eta * edot is jointly additive in (eps, edot).
-/

namespace J0CarreauHerschelBulkleyCassonMaxwellKelvinVoigt

/-- Carreau viscosity convex blend mu_inf + (mu_0 - mu_inf) * w lies in [mu_inf, mu_0]. -/
theorem carreau_viscosity_bounds {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (mu0 muI w : K) (hle : muI ≤ mu0) (h0 : 0 ≤ w) (h1 : w ≤ 1) :
    muI ≤ muI + (mu0 - muI) * w ∧ muI + (mu0 - muI) * w ≤ mu0 :=
  ⟨by nlinarith, by nlinarith⟩

/-- Herschel-Bulkley stress tau_y + Kf * g^n dominates yield stress tau_y. -/
theorem herschel_bulkley_ge_yield {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (tauY Kf g : K) (n : ℕ) (hK : 0 ≤ Kf) (hg : 0 ≤ g) :
    tauY ≤ tauY + Kf * g ^ n := by
  linarith [mul_nonneg hK (pow_nonneg hg n)]

/-- Casson model squared expansion (sy + sv)^2 >= sy^2 + sv^2 for nonnegative yield/viscous roots. -/
theorem casson_superadditive {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (sy sv : K) (h1 : 0 ≤ sy) (h2 : 0 ≤ sv) :
    sy ^ 2 + sv ^ 2 ≤ (sy + sv) ^ 2 := by
  nlinarith

/-- Maxwell viscoelastic relaxation time lam = eta / G gives viscosity eta = lam * G. -/
theorem maxwell_relaxation_id {K : Type*} [Field K] (lam eta G : K) (hG : G ≠ 0)
    (h : lam = eta / G) :
    eta = lam * G := by
  rw [h, div_mul_cancel₀ _ hG]

/-- Kelvin-Voigt viscoelastic stress E * eps + eta * edot is linear in (eps, edot). -/
theorem kelvin_voigt_linear {K : Type*} [CommRing K] (E eta e1 e2 d1 d2 a : K) :
    E * (e1 + a * e2) + eta * (d1 + a * d2) =
      (E * e1 + eta * d1) + a * (E * e2 + eta * d2) := by
  ring

end J0CarreauHerschelBulkleyCassonMaxwellKelvinVoigt
