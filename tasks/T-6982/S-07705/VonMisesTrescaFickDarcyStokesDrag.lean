import Mathlib.Tactic

/-!
# Von Mises Yield, Tresca Yield, Fick Law, Darcy Law, and Stokes Drag

Five plasticity, transport-phenomena, and low-Reynolds-fluid theorems:
1. Von Mises equivalent stress zero iff hydrostatic.
2. Tresca yield dominates all pairwise shear differences.
3. Fick diffusion flux down-gradient positivity iff.
4. Darcy seepage flux permeability monotonicity.
5. Stokes drag linearity.
-/

namespace VonMisesTrescaFickDarcyStokesDrag

theorem von_mises_zero {K : Type*} [CommRing K] [LinearOrder K]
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

theorem tresca_pairs {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (s1 s2 s3 : K) :
    let T := max |s1 - s2| (max |s2 - s3| |s3 - s1|)
    |s1 - s2| ≤ T ∧ |s2 - s3| ≤ T ∧ |s3 - s1| ≤ T ∧ 0 ≤ T :=
  ⟨le_max_left _ _, le_trans (le_max_left _ _) (le_max_right _ _),
    le_trans (le_max_right _ _) (le_max_right _ _),
    le_trans (abs_nonneg _) (le_max_left _ _)⟩

theorem fick_pos_iff {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (D c1 c2 dx : K) (hD : 0 < D) (hdx : 0 < dx) :
    0 < D * (c1 - c2) / dx ↔ c2 < c1 :=
  ⟨fun h => by nlinarith [div_mul_cancel₀ (D * (c1 - c2)) hdx.ne'],
   fun h => div_pos (mul_pos hD (by linarith)) hdx⟩

theorem darcy_mono {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (k1 k2 dp mu L : K) (hlt : k1 < k2) (hdp : 0 < dp) (hmu : 0 < mu) (hL : 0 < L) :
    (k1 * dp) / (mu * L) < (k2 * dp) / (mu * L) :=
  div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hlt hdp) (mul_pos hmu hL)

theorem stokes_linear {K : Type*} [CommRing K] (c mu R v1 v2 a : K) :
    c * mu * R * 0 = 0 ∧
      c * mu * R * (v1 + a * v2) = c * mu * R * v1 + a * (c * mu * R * v2) :=
  ⟨by ring, by ring⟩

end VonMisesTrescaFickDarcyStokesDrag
