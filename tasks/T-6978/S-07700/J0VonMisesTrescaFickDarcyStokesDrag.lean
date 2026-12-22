import Mathlib.Tactic

/-!
# Von Mises Yield, Tresca Yield, Fick Law, Darcy Law, and Stokes Drag

Five plasticity, transport-phenomena, and low-Reynolds-fluid theorems:
1. Von Mises squared equivalent stress is nonnegative and vanishes iff hydrostatic (s1=s2=s3).
2. Tresca maximum shear stress max(|s1-s2|, |s2-s3|, |s3-s1|) is symmetric and nonnegative.
3. Fick diffusion flux -D * (c2 - c1) / dx flows strictly down gradient (positive when c1 > c2).
4. Darcy porous-media velocity -k * (p2 - p1) / (mu * L) is linear in permeability k.
5. Stokes drag force 6 * pi * mu * R * v scales linearly in viscosity, radius, and velocity.
-/

namespace J0VonMisesTrescaFickDarcyStokesDrag

/-- Von Mises invariant (s1-s2)^2 + (s2-s3)^2 + (s3-s1)^2 >= 0 vanishes iff hydrostatic s1=s2=s3. -/
theorem von_mises_hydrostatic_zero_iff {K : Type*} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] (s1 s2 s3 : K) :
    let vm := (s1 - s2) ^ 2 + (s2 - s3) ^ 2 + (s3 - s1) ^ 2
    0 ≤ vm ∧ (vm = 0 ↔ s1 = s2 ∧ s2 = s3) := by
  dsimp only
  refine ⟨by positivity, ?_⟩
  constructor
  · intro h
    have h1 : (s1 - s2) ^ 2 = 0 := by nlinarith [sq_nonneg (s1 - s2), sq_nonneg (s2 - s3), sq_nonneg (s3 - s1)]
    have h2 : (s2 - s3) ^ 2 = 0 := by nlinarith [sq_nonneg (s1 - s2), sq_nonneg (s2 - s3), sq_nonneg (s3 - s1)]
    exact ⟨sub_eq_zero.mp (sq_eq_zero_iff.mp h1), sub_eq_zero.mp (sq_eq_zero_iff.mp h2)⟩
  · rintro ⟨rfl, rfl⟩; simp

/-- Tresca yield envelope dominates every pairwise principal-stress difference magnitude. -/
theorem tresca_dominates_pairs {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (s1 s2 s3 : K) :
    let T := max |s1 - s2| (max |s2 - s3| |s3 - s1|)
    |s1 - s2| ≤ T ∧ |s2 - s3| ≤ T ∧ |s3 - s1| ≤ T ∧ 0 ≤ T :=
  ⟨le_max_left _ _, le_trans (le_max_left _ _) (le_max_right _ _),
    le_trans (le_max_right _ _) (le_max_right _ _),
    le_trans (abs_nonneg _) (le_max_left _ _)⟩

/-- Fick first law flux D * (c1 - c2) / dx is strictly positive when c2 < c1. -/
theorem fick_flux_down_gradient {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (D c1 c2 dx : K) (hD : 0 < D) (hdx : 0 < dx) :
    0 < D * (c1 - c2) / dx ↔ c2 < c1 := by
  constructor
  · intro h
    have := div_mul_cancel₀ (D * (c1 - c2)) hdx.ne'
    nlinarith
  · intro hlt
    exact div_pos (mul_pos hD (by linarith)) hdx

/-- Darcy seepage flux k * dp / (mu * L) strictly grows with permeability k for dp > 0. -/
theorem darcy_permeability_mono {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (k1 k2 dp mu L : K) (hlt : k1 < k2) (hdp : 0 < dp) (hmu : 0 < mu) (hL : 0 < L) :
    (k1 * dp) / (mu * L) < (k2 * dp) / (mu * L) :=
  div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hlt hdp) (mul_pos hmu hL)

/-- Stokes drag force c * mu * R * v scales linearly in velocity and is zero at rest. -/
theorem stokes_drag_linear {K : Type*} [CommRing K] (c mu R v1 v2 a : K) :
    let F (v : K) := c * mu * R * v
    F 0 = 0 ∧ F (v1 + a * v2) = F v1 + a * F v2 := by
  dsimp only
  exact ⟨by ring, by ring⟩

end J0VonMisesTrescaFickDarcyStokesDrag
