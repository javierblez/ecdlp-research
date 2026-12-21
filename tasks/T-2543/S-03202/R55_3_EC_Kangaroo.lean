import Mathlib

namespace R55_3_EC_Kangaroo

/-- Soundness of standard tame-wild collision in any additive group `G`:
if `n • P = Q` and `a • P = Q + b • P`, then `(a - b) • P = Q`. -/
theorem ec_tame_wild_sound {G : Type*} [AddCommGroup G] (P Q : G) (a b : ℤ)
    (hcoll : a • P = Q + b • P) :
    (a - b) • P = Q := by
  rw [sub_zsmul, hcoll]
  abel

/-- Soundness of negation-orbit collision: if `-(a • P) = Q + b • P`,
then `(-a - b) • P = Q`. -/
theorem ec_neg_orbit_sound {G : Type*} [AddCommGroup G] (P Q : G) (a b : ℤ)
    (hcoll : -(a • P) = Q + b • P) :
    (-a - b) • P = Q := by
  rw [sub_zsmul, neg_zsmul, hcoll]
  abel

/-- Soundness of endomorphism `phi`-orbit collision: given `phi : G →+ G` with
`phi P = lam • P`, if `phi (a • P) = Q + b • P`, then `(a * lam - b) • P = Q`. -/
theorem ec_phi_orbit_sound {G : Type*} [AddCommGroup G] (phi : G →+ G)
    (P Q : G) (lam a b : ℤ)
    (hphi : phi P = lam • P)
    (hcoll : phi (a • P) = Q + b • P) :
    (a * lam - b) • P = Q := by
  have h1 : phi (a • P) = (a * lam) • P := by
    rw [map_zsmul, hphi, mul_zsmul]
  rw [h1] at hcoll
  rw [sub_zsmul, hcoll]
  abel

/-- Bridge to R55.3 calibration hypothesis `H3`: `6 * E^2 ≥ c * W` implies `c * (W / 6) ≤ E^2`. -/
theorem ec_g6_calibration_bridge (W : ℕ) (E c : ℚ)
    (h : c * (W : ℚ) ≤ 6 * E ^ 2) :
    c * ((W : ℚ) / 6) ≤ E ^ 2 := by
  linarith

end R55_3_EC_Kangaroo
