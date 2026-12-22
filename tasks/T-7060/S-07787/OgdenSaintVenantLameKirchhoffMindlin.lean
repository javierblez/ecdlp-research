import Mathlib.Tactic

/-!
# Ogden Model, Saint-Venant, Lame Parameters, Kirchhoff Plate, and Mindlin Plate

Five continuum-elasticity and plate-theory theorems:
1. Ogden stretch energy nonnegativity.
2. Saint-Venant torsion linearity.
3. Lame Young modulus identity.
4. Kirchhoff plate bending stiffness monotonicity.
5. Mindlin plate shear stiffness positivity.
-/

namespace OgdenSaintVenantLameKirchhoffMindlin

theorem ogden_nonneg {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (mu s : K) (hmu : 0 ≤ mu) (hs : 3 ≤ s) : 0 ≤ mu * (s - 3) :=
  mul_nonneg hmu (by linarith)

theorem sv_torsion_lin {K : Type*} [CommRing K] (G J1 J2 a : K) :
    G * (J1 + a * J2) = G * J1 + a * (G * J2) := by
  ring

theorem lame_id {K : Type*} [Field K] (E lam mu : K) (hden : lam + mu ≠ 0)
    (h : E = mu * (3 * lam + 2 * mu) / (lam + mu)) :
    E * (lam + mu) = mu * (3 * lam + 2 * mu) := by
  rw [h, div_mul_cancel₀ _ hden]

theorem kirchhoff_mono {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (E1 E2 h nu : K) (hE : E1 < E2) (hh : 0 < h) (hnu : nu ^ 2 < 1) :
    E1 * h ^ 3 / (12 * (1 - nu ^ 2)) < E2 * h ^ 3 / (12 * (1 - nu ^ 2)) :=
  div_lt_div_of_pos_right (mul_lt_mul_of_pos_right hE (pow_pos hh 3)) (by linarith)

theorem mindlin_pos {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (kap G h : K) (hk : 0 < kap) (hG : 0 < G) (hh : 0 < h) : 0 < kap * G * h :=
  mul_pos (mul_pos hk hG) hh

end OgdenSaintVenantLameKirchhoffMindlin
