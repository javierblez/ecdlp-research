import Mathlib.Tactic

/-!
# Roche Limit, Lagrange L1 Balance, Lorentz Boosts, and Kepler-Hohmann Mechanics

Five algebraic theorems over arbitrary fields:
1. Rigid/fluid Roche limit ratio scaling identity.
2. Hill-sphere L1 cubic tidal-gravity balance identity.
3. Lorentz boost invariance of the Minkowski interval.
4. Einstein relativistic velocity addition subluminal closure.
5. Kepler vis-viva energy and Hohmann transfer kinetic difference.
-/

namespace J0RocheLagrangeLorentzKepler

/-- Rigid Roche limit cube law: doubling satellite density halves d^3. -/
theorem roche_limit_density_scaling {K : Type*} [Field K] [CharZero K]
    (rhoM rhom R d1 d2 : K) (hrhom : rhom ≠ 0)
    (h1 : d1 ^ 3 = 2 * (rhoM / rhom) * R ^ 3)
    (h2 : d2 ^ 3 = 2 * (rhoM / (2 * rhom)) * R ^ 3) :
    d1 ^ 3 = 2 * d2 ^ 3 := by
  field_simp [hrhom] at h1 h2
  apply mul_right_cancel₀ hrhom
  linear_combination h1 - 2 * h2

/-- Hill L1 tidal balance implies the classic cube ratio (r / R)^3 = m / (3 M). -/
theorem lagrange_l1_hill_cubic_clean {K : Type*} [Field K]
    (M m R r : K) (h3 : (3 : K) ≠ 0) (hM : M ≠ 0) (hR : R ≠ 0) (hr : r ≠ 0)
    (hbal : 3 * M * r / R ^ 3 = m / r ^ 2) :
    (r / R) ^ 3 = m / (3 * M) := by
  field_simp [h3, hM, hR, hr] at hbal ⊢
  linear_combination hbal

/-- A 1+1D Lorentz boost preserves the Minkowski interval t^2 - x^2. -/
theorem lorentz_boost_minkowski_invariance {K : Type*} [Field K]
    (g b t x : K) (hg : g ^ 2 * (1 - b ^ 2) = 1) :
    (g * (t - b * x)) ^ 2 - (g * (x - b * t)) ^ 2 = t ^ 2 - x ^ 2 := by
  linear_combination (t ^ 2 - x ^ 2) * hg

/-- Einstein velocity addition preserves the subluminal factor 1 - b^2. -/
theorem lorentz_velocity_addition_factor {K : Type*} [Field K]
    (b1 b2 : K) (hden : 1 + b1 * b2 ≠ 0) :
    1 - ((b1 + b2) / (1 + b1 * b2)) ^ 2 =
      (1 - b1 ^ 2) * (1 - b2 ^ 2) / (1 + b1 * b2) ^ 2 := by
  field_simp [hden]
  ring

/-- Vis-viva equation gives constant orbital energy and Hohmann speed-squared delta. -/
theorem kepler_hohmann_vis_viva_energy {K : Type*} [Field K] [CharZero K]
    (mu r1 r2 vp va : K) (hr1 : r1 ≠ 0) (hr2 : r2 ≠ 0) (ha : r1 + r2 ≠ 0)
    (hvp : vp ^ 2 = mu * (2 / r1 - 1 / ((r1 + r2) / 2)))
    (hva : va ^ 2 = mu * (2 / r2 - 1 / ((r1 + r2) / 2))) :
    vp ^ 2 / 2 - mu / r1 = -mu / (r1 + r2) ∧
    va ^ 2 / 2 - mu / r2 = -mu / (r1 + r2) ∧
    vp ^ 2 - va ^ 2 = 2 * mu * (1 / r1 - 1 / r2) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [hvp]
    field_simp [hr1, ha]
    ring
  · rw [hva]
    field_simp [hr2, ha]
    ring
  · rw [hvp, hva]
    ring

end J0RocheLagrangeLorentzKepler
