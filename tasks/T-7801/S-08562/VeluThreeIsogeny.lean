import Mathlib
/-! Explicit Velu 3-isogeny homomorphism, exact order-3 kernel {0,Q,-Q}, and dual 3-isogeny phi_hat o phi = [3] on WeierstrassCurve.Affine.Point. -/
open WeierstrassCurve
open WeierstrassCurve.Affine (Point)

namespace VeluThreeIsogeny

section Helpers
variable {F : Type*} [Field F]
lemma ne4 (h2 : (2 : F) ≠ 0) : (4 : F) ≠ 0 := (show (4 : F) = 2 * 2 by norm_num) ▸ mul_ne_zero h2 h2
lemma ne6 (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) : (6 : F) ≠ 0 := (show (6 : F) = 2 * 3 by norm_num) ▸ mul_ne_zero h2 h3
lemma ne8 (h2 : (2 : F) ≠ 0) : (8 : F) ≠ 0 := (show (8 : F) = 2 ^ 3 by norm_num) ▸ pow_ne_zero 3 h2
lemma ne9 (h3 : (3 : F) ≠ 0) : (9 : F) ≠ 0 := (show (9 : F) = 3 * 3 by norm_num) ▸ mul_ne_zero h3 h3
lemma ne12 (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) : (12 : F) ≠ 0 := (show (12 : F) = 4 * 3 by norm_num) ▸ mul_ne_zero (ne4 h2) h3
lemma ne27 (h3 : (3 : F) ≠ 0) : (27 : F) ≠ 0 := (show (27 : F) = 3 ^ 3 by norm_num) ▸ pow_ne_zero 3 h3
lemma ne36 (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) : (36 : F) ≠ 0 := (show (36 : F) = 4 * 9 by norm_num) ▸ mul_ne_zero (ne4 h2) (ne9 h3)
lemma ne216 (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) : (216 : F) ≠ 0 := (show (216 : F) = 8 * 27 by norm_num) ▸ mul_ne_zero (ne8 h2) (ne27 h3)
lemma ne256 (h2 : (2 : F) ≠ 0) : (256 : F) ≠ 0 := (show (256 : F) = 2 ^ 8 by norm_num) ▸ pow_ne_zero 8 h2
lemma pt_ext {W : Affine F} {x1 y1 x2 y2 : F} {h1 : W.Nonsingular x1 y1}
    {h2 : W.Nonsingular x2 y2} (hx : x1 = x2) (hy : y1 = y2) :
    (Point.some x1 y1 h1 : W.Point) = Point.some x2 y2 h2 :=
  (Point.some.injEq _ _ _ _ _ _).mpr ⟨hx, hy⟩

end Helpers

section CurveAndVeluParams
variable {F : Type*} [Field F]
def swCurve (a b : F) : Affine F where
  a₁ := 0; a₂ := 0; a₃ := 0; a₄ := a; a₆ := b
def swDisc (a b : F) : F := 4*a^3 + 27*b^2
def psi3Val (a b x : F) : F := 3*x^4 + 6*a * x^2 + 12*b * x - a^2
def vT (a x0 : F) : F := 6*x0^2 + 2*a
def vU (a b x0 : F) : F := 4*(x0^3 + a * x0 + b)
def vW (a b x0 : F) : F := vU a b x0 + x0*vT a x0
def vA' (a x0 : F) : F := a - 5*vT a x0
def vB' (a b x0 : F) : F := b - 7*vW a b x0
lemma sw_negY (a b x y : F) : (swCurve a b).negY x y = -y := by
  simp [swCurve, Affine.negY]
lemma sw_eq (a b x y : F) :
    (swCurve a b).Equation x y ↔ y^2 = x^3 + a * x + b := by
  simp [swCurve, Affine.equation_iff]
lemma sw_sing {a b : F} (x : F) (h3x : 3*x^2 + a = 0)
    (hcub : x^3 + a * x + b = 0) : swDisc a b = 0 := by
  unfold swDisc
  linear_combination (4*a^2+15*a * x^2+9*x^4) * h3x +
    (27*b-27*x^3-27*a * x) * hcub
lemma sw_ns {a b x y : F} (h2 : (2 : F) ≠ 0)
    (hd : swDisc a b ≠ 0) (heq : y^2 = x^3 + a * x + b) :
    (swCurve a b).Nonsingular x y := by
  rw [Affine.nonsingular_iff]
  refine ⟨(sw_eq a b x y).mpr heq, ?_⟩
  simp only [swCurve, zero_mul, sub_zero]
  by_contra h; push Not at h; rcases h with ⟨hx0, hy0⟩
  have hy : y = 0 := (mul_eq_zero.mp (by linear_combination hy0 : 2*y = 0)).resolve_left h2
  exact hd (sw_sing x (by linear_combination -hx0) (by rw [← heq, hy]; ring))
lemma sw_yne0 {a b x y m : F} (hd : swDisc a b ≠ 0)
    (heq : y^2 = x^3 + a * x + b) (htan : 3*x^2 + a = 2*m * y) : y ≠ 0 := by
  intro hy0
  exact hd (sw_sing x (by rw [htan, hy0, mul_zero]) (by rw [← heq, hy0]; ring))
lemma psi3_eq_T_sq (a b x0 : F) (hpsi : psi3Val a b x0 = 0) :
    (3*x0^2 + a)^2 = 12*x0*(x0^3 + a * x0 + b) := by
  unfold psi3Val at hpsi; linear_combination -hpsi
/-- Exact discriminant identity for Vélu's 3-isogeny: `u^4 * Δ(E') = 256 * Δ(E)^3`. -/
theorem velu_disc_identity (a b x0 : F) (hpsi : psi3Val a b x0 = 0) :
    (vU a b x0)^4*swDisc (vA' a x0) (vB' a b x0) = 256*(swDisc a b)^3 := by
  set T := 3*x0^2 + a; set U := x0^3 + a * x0 + b
  have ha : a = T - 3*x0^2 := by ring
  have hb : b = U + 2*x0^3 - T * x0 := by linear_combination -x0*ha
  have hT2 : T^2 - 12*x0*U = 0 := sub_eq_zero.mpr (psi3_eq_T_sq a b x0 hpsi)
  unfold swDisc vA' vB' vW vU vT; rw [ha, hb]
  have hcore : U^4*(4*(T - 3*x0^2 - 5*(6*x0^2 + 2*(T - 3*x0^2)))^3 +
      27*(U+2*x0^3-T * x0-7*(4*(x0^3+(T-3*x0^2) * x0 +
        (U+2*x0^3-T * x0))+x0*(6*x0^2+2*(T-3*x0^2))))^2) =
      (4*(T - 3*x0^2)^3 + 27*(U + 2*x0^3 - T * x0)^2)^3 := by
    linear_combination
      (-11664*T * U^4-1296*T^4*U^2-64*T^7 +
        19440*x0*T^2*U^3+1824*x0*T^5*U+19926*x0^2*U^4 -
        7272*x0^2*T^3*U^2+432*x0^2*T^6 -
        78516*x0^3*T * U^3-11664*x0^3*T^4*U +
        72171*x0^4*T^2*U^2-972*x0^4*T^5 +
        78732*x0^5*U^3+24786*x0^5*T^3*U -
        157464*x0^6*T * U^2+729*x0^6*T^4 -
        17496*x0^7*T^2*U+104976*x0^8*U^2) * hT2
  linear_combination 256*hcore
/-- Codomain curve `E'` is nonsingular when `E` is nonsingular and `psi3(x0) = 0`. -/
theorem velu_disc_ne0 {a b x0 : F} (h2 : (2 : F) ≠ 0)
    (hd : swDisc a b ≠ 0) (hpsi : psi3Val a b x0 = 0) :
    swDisc (vA' a x0) (vB' a b x0) ≠ 0 := by
  intro h0
  have hid := velu_disc_identity a b x0 hpsi
  rw [h0, mul_zero] at hid
  exact mul_ne_zero (ne256 h2) (pow_ne_zero 3 hd) hid.symm
/-- `x0^3 + a*x0 + b ≠ 0` when `E` is nonsingular and `psi3(x0) = 0`. -/
theorem velu_rhs_ne0 {a b x0 : F} (h2 : (2 : F) ≠ 0)
    (hd : swDisc a b ≠ 0) (hpsi : psi3Val a b x0 = 0) :
    x0^3 + a * x0 + b ≠ 0 := by
  intro h0
  have hid := velu_disc_identity a b x0 hpsi
  have hu0 : vU a b x0 = 0 := by simp [vU, h0]
  rw [hu0, zero_pow (by decide : 4 ≠ 0), zero_mul] at hid
  exact mul_ne_zero (ne256 h2) (pow_ne_zero 3 hd) hid.symm
/-- Dual kernel abscissa `x0' = -3*x0` is always a root of `psi3` on `E'`. -/
theorem dual_psi3 (a b x0 : F) (hpsi : psi3Val a b x0 = 0) :
    psi3Val (vA' a x0) (vB' a b x0) (-3*x0) = 0 := by
  set T := 3*x0^2 + a; set U := x0^3 + a * x0 + b
  have ha : a = T - 3*x0^2 := by ring
  have hb : b = U + 2*x0^3 - T * x0 := by linear_combination -x0*ha
  have hT2 : T^2 - 12*x0*U = 0 := sub_eq_zero.mpr (psi3_eq_T_sq a b x0 hpsi)
  unfold psi3Val vA' vB' vW vU vT; rw [ha, hb]
  linear_combination (-81) * hT2
theorem dual_a'' (a x0 : F) : vA' (vA' a x0) (-3*x0) = 81*a := by
  unfold vA' vT; ring
theorem dual_b'' (a b x0 : F) :
    vB' (vA' a x0) (vB' a b x0) (-3*x0) = 729*b := by
  unfold vB' vA' vW vU vT; ring

end CurveAndVeluParams

section VeluMapWellDefined
variable {F : Type*} [Field F] [DecidableEq F]
def vX (a b x0 x : F) : F :=
  x + vT a x0 / (x - x0) + vU a b x0 / (x - x0)^2
def vY (a b x0 x y : F) : F :=
  y * (1 - vT a x0 / (x - x0)^2 - 2*vU a b x0 / (x - x0)^3)
omit [DecidableEq F] in
theorem vX_sub_dual_x0 {a b x0 x : F} (h3 : (3 : F) ≠ 0)
    (hpsi : psi3Val a b x0 = 0) (hz : x - x0 ≠ 0) :
    vX a b x0 x - (-3*x0) = psi3Val a b x / (3*(x - x0)^3) := by
  unfold vX vT vU psi3Val
  have hden : 3*(x - x0)^3 ≠ 0 := mul_ne_zero h3 (pow_ne_zero 3 hz)
  field_simp [hz, hden]; unfold psi3Val at hpsi; linear_combination -hpsi
omit [DecidableEq F] in
/-- Vélu's rational formulas map `E` into `E'`. -/
theorem velu_on_curve {a b x0 x y : F} (hpsi : psi3Val a b x0 = 0)
    (heq : y^2 = x^3 + a * x + b) (hz : x - x0 ≠ 0) :
    (vY a b x0 x y)^2 =
      (vX a b x0 x)^3 + vA' a x0*vX a b x0 x + vB' a b x0 := by
  set z := x - x0; set T := 3*x0^2 + a; set U := x0^3 + a * x0 + b
  have hx : x = z + x0 := by ring
  have ha : a = T - 3*x0^2 := by ring
  have hb : b = U + 2*x0^3 - T * x0 := by linear_combination -x0*ha
  have hT2 : T^2 - 12*x0*U = 0 := sub_eq_zero.mpr (psi3_eq_T_sq a b x0 hpsi)
  have hy2 : y^2 = z^3 + 3*x0*z^2 + T * z + U := by rw [heq, hx, ha, hb]; ring
  unfold vY vX vA' vB' vW vU vT
  change (y * (1-(6*x0^2+2*a) / z^2-2*(4*(x0^3+a * x0+b)) / z^3))^2 =
    (x + (6*x0^2 + 2*a) / z + 4*(x0^3 + a * x0 + b) / z^2)^3 +
    (a-5*(6*x0^2+2*a)) * (x+(6*x0^2+2*a) / z+4*(x0^3+a * x0+b) / z^2) +
    (b-7*(4*(x0^3+a * x0+b)+x0*(6*x0^2+2*a)))
  rw [mul_pow, hy2]; field_simp [hz]; rw [hx, ha, hb]
  linear_combination (6*z^5-12*U*z^2-4*T*z^3)*hT2
def vFun (a b x0 : F) (h2 : (2 : F) ≠ 0) (hd : swDisc a b ≠ 0)
    (hpsi : psi3Val a b x0 = 0) :
    (swCurve a b).Point → (swCurve (vA' a x0) (vB' a b x0)).Point
  | Point.zero => 0
  | Point.some x y h =>
      if hx : x = x0 then 0
      else Point.some (vX a b x0 x) (vY a b x0 x y)
        (sw_ns h2 (velu_disc_ne0 h2 hd hpsi)
          (velu_on_curve hpsi ((sw_eq a b x y).mp h.left) (sub_ne_zero.mpr hx)))
@[simp]
theorem vFun_zero (a b x0 : F) (h2 : (2 : F) ≠ 0) (hd : swDisc a b ≠ 0)
    (hpsi : psi3Val a b x0 = 0) : vFun a b x0 h2 hd hpsi 0 = 0 := rfl
theorem vFun_eq0 {a b x0 x y : F} (h : (swCurve a b).Nonsingular x y)
    (h2 : (2 : F) ≠ 0) (hd : swDisc a b ≠ 0) (hpsi : psi3Val a b x0 = 0) (hx : x = x0) :
    vFun a b x0 h2 hd hpsi (Point.some x y h) = 0 := by simp only [vFun, hx, ↓reduceDIte]
theorem vFun_ne {a b x0 x y : F} (h : (swCurve a b).Nonsingular x y)
    (h2 : (2 : F) ≠ 0) (hd : swDisc a b ≠ 0) (hpsi : psi3Val a b x0 = 0) (hx : x ≠ x0) :
    vFun a b x0 h2 hd hpsi (Point.some x y h) =
      Point.some (vX a b x0 x) (vY a b x0 x y)
        (sw_ns h2 (velu_disc_ne0 h2 hd hpsi)
          (velu_on_curve hpsi ((sw_eq a b x y).mp h.left) (sub_ne_zero.mpr hx))) := by
  simp only [vFun, hx, ↓reduceDIte]
theorem vFun_neg (a b x0 : F) (h2 : (2 : F) ≠ 0) (hd : swDisc a b ≠ 0)
    (hpsi : psi3Val a b x0 = 0) (P : (swCurve a b).Point) :
    vFun a b x0 h2 hd hpsi (-P) = -vFun a b x0 h2 hd hpsi P := by
  cases P with
  | zero => change vFun a b x0 h2 hd hpsi (-0) = -vFun a b x0 h2 hd hpsi 0; simp
  | some x y h =>
    rw [Point.neg_some]
    by_cases hx : x = x0
    · rw [vFun_eq0 _ h2 hd hpsi hx, vFun_eq0 _ h2 hd hpsi hx, neg_zero]
    · rw [vFun_ne _ h2 hd hpsi hx, vFun_ne _ h2 hd hpsi hx, Point.neg_some]
      exact pt_ext rfl (by rw [sw_negY, sw_negY]; unfold vY; ring)

end VeluMapWellDefined

section TranslationInvariance
variable {F : Type*} [Field F] [DecidableEq F]
lemma sw_slope_self {a b x y : F} (h2 : (2 : F) ≠ 0) (hy : y ≠ 0) :
    (swCurve a b).slope x x y y = (3*x^2 + a) / (2*y) := by
  have hyn : y ≠ (swCurve a b).negY x y := by
    rw [sw_negY]; intro h; exact hy ((mul_eq_zero.mp (by linear_combination h : 2*y = 0)).resolve_left h2)
  rw [Affine.slope_of_Y_ne rfl hyn, sw_negY]; simp only [swCurve]; ring
lemma sw_slope_ne {a b x1 x2 y1 y2 : F} (hx : x1 ≠ x2) :
    (swCurve a b).slope x1 x2 y1 y2 = (y1 - y2) / (x1 - x2) := Affine.slope_of_X_ne hx
theorem nsmul3_eq0 {a b x0 y0 : F} (hQ : (swCurve a b).Nonsingular x0 y0)
    (h2 : (2 : F) ≠ 0) (hy0 : y0 ≠ 0) (hpsi : psi3Val a b x0 = 0) :
    3 • (Point.some x0 y0 hQ : (swCurve a b).Point) = 0 := by
  have h3eq : 3 • (Point.some x0 y0 hQ : (swCurve a b).Point) =
      2 • Point.some x0 y0 hQ + Point.some x0 y0 hQ := by
    calc 3 • (Point.some x0 y0 hQ : (swCurve a b).Point)
        = (2 + 1) • Point.some x0 y0 hQ := rfl
      _ = 2 • Point.some x0 y0 hQ + 1 • Point.some x0 y0 hQ := add_nsmul _ 2 1
      _ = 2 • Point.some x0 y0 hQ + Point.some x0 y0 hQ := by rw [one_nsmul]
  rw [h3eq, add_eq_zero_iff_eq_neg, two_nsmul]
  have hyn : y0 ≠ (swCurve a b).negY x0 y0 := by
    rw [sw_negY]; intro h; exact hy0 ((mul_eq_zero.mp (by linear_combination h : 2*y0 = 0)).resolve_left h2)
  rw [Point.add_of_Y_ne hyn, Point.neg_some]
  have hsl := sw_slope_self (a := a) (b := b) (x := x0) h2 hy0
  have heq : y0^2 = x0^3 + a * x0 + b := (sw_eq a b x0 y0).mp hQ.left
  have h2y0 : 2*y0 ≠ 0 := mul_ne_zero h2 hy0
  have haddX : (swCurve a b).addX x0 x0 ((swCurve a b).slope x0 x0 y0 y0) = x0 := by
    rw [hsl]; simp only [swCurve, Affine.addX]; field_simp [h2y0]
    unfold psi3Val at hpsi; linear_combination -hpsi - 12*x0*heq
  have haddY : (swCurve a b).addY x0 x0 y0 ((swCurve a b).slope x0 x0 y0 y0) =
      (swCurve a b).negY x0 y0 := by
    simp only [Affine.addY, Affine.negAddY, sw_negY]; rw [haddX]; ring
  exact pt_ext haddX haddY
lemma velu_orbit_sum {a b x0 y0 x y : F} (h2 : (2 : F) ≠ 0) (hd : swDisc a b ≠ 0)
    (hQ : (swCurve a b).Nonsingular x0 y0)
    (hP : (swCurve a b).Nonsingular x y) (hx : x ≠ x0) :
    ∃ x1 y1 h1 x2 y2 h2',
      (Point.some x y hP : (swCurve a b).Point) + Point.some x0 y0 hQ = Point.some x1 y1 h1 ∧
      (Point.some x y hP : (swCurve a b).Point) + -(Point.some x0 y0 hQ) = Point.some x2 y2 h2' ∧
      x + x1 + x2 - 2*x0 = vX a b x0 x ∧ y + y1 + y2 = vY a b x0 x y := by
  have hQn : (swCurve a b).Nonsingular x0 (-y0) :=
    sw_ns h2 hd (by rw [neg_sq]; exact (sw_eq a b x0 y0).mp hQ.left)
  have hnegQ : -(Point.some x0 y0 hQ : (swCurve a b).Point) = Point.some x0 (-y0) hQn := by
    rw [Point.neg_some]; exact pt_ext rfl (sw_negY a b x0 y0)
  have hadd1 := Point.add_of_X_ne (h₁ := hP) (h₂ := hQ) hx
  have hadd2 := Point.add_of_X_ne (h₁ := hP) (h₂ := hQn) hx
  have hz : x - x0 ≠ 0 := sub_ne_zero.mpr hx
  have heqP : y^2 = x^3 + a * x + b := (sw_eq a b x y).mp hP.left
  have heqQ : y0^2 = x0^3 + a * x0 + b := (sw_eq a b x0 y0).mp hQ.left
  refine ⟨_, _, _, _, _, _, hadd1, by rw [hnegQ]; exact hadd2, ?_, ?_⟩
  · simp only [Affine.addX, sw_slope_ne hx]
    simp only [swCurve, vX, vT, vU]
    field_simp [hz]; linear_combination 2*heqP + 2*heqQ
  · simp only [Affine.addY, Affine.negAddY, Affine.addX, sw_negY, sw_slope_ne hx]
    simp only [swCurve, vY, vT, vU]
    field_simp [hz]; linear_combination (-2*y) * heqP + (-6*y) * heqQ
/-- Translation invariance `φ(P + Q) = φ(P)` for any `F`-rational affine 3-torsion point `Q`. -/
theorem vFun_add_Q {a b x0 y0 : F} (hQ : (swCurve a b).Nonsingular x0 y0)
    (h2 : (2 : F) ≠ 0) (hd : swDisc a b ≠ 0) (hpsi : psi3Val a b x0 = 0)
    (P : (swCurve a b).Point) :
    vFun a b x0 h2 hd hpsi (P + Point.some x0 y0 hQ) = vFun a b x0 h2 hd hpsi P := by
  set Q : (swCurve a b).Point := Point.some x0 y0 hQ
  have hy0 : y0 ≠ 0 := by
    intro h0; apply velu_rhs_ne0 h2 hd hpsi
    rw [← (sw_eq a b x0 y0).mp hQ.left, h0]; ring
  have h3Q : 3 • Q = 0 := nsmul3_eq0 hQ h2 hy0 hpsi
  have h2Q : Q + Q = -Q := by
    have h3 : 3 • Q = Q + Q + Q := by
      calc 3 • Q = (2 + 1) • Q := rfl
        _ = 2 • Q + 1 • Q := add_nsmul Q 2 1
        _ = Q + Q + Q := by rw [two_nsmul, one_nsmul]
    rw [h3, add_eq_zero_iff_eq_neg] at h3Q; exact h3Q
  cases P with
  | zero =>
    change vFun a b x0 h2 hd hpsi (0 + Q) = vFun a b x0 h2 hd hpsi 0
    rw [zero_add, vFun_zero, vFun_eq0 hQ h2 hd hpsi rfl]
  | some x y hP =>
    by_cases hx : x = x0
    · have hy2 : y^2 = y0^2 := by
        have h1 := (sw_eq a b x y).mp hP.left
        rw [hx] at h1; exact h1.trans ((sw_eq a b x0 y0).mp hQ.left).symm
      rw [vFun_eq0 hP h2 hd hpsi hx]
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy2 with hy | hy
      · have hPQ : Point.some x y hP = Q := pt_ext hx hy
        rw [hPQ, h2Q, vFun_neg, vFun_eq0 hQ h2 hd hpsi rfl, neg_zero]
      · have hPQ : Point.some x y hP = -Q := by
          rw [Point.neg_some]; exact pt_ext hx (by rw [sw_negY]; exact hy)
        rw [hPQ, neg_add_cancel, vFun_zero]
    · obtain ⟨x1, y1, h1, x2, y2, h2', hPQ, hPmQ, hsumX, hsumY⟩ := velu_orbit_sum h2 hd hQ hP hx
      have hx1 : x1 ≠ x0 := by
        intro hx10
        have hy12 : y1^2 = y0^2 := by
          have ha1 := (sw_eq a b x1 y1).mp h1.left
          rw [hx10] at ha1; exact ha1.trans ((sw_eq a b x0 y0).mp hQ.left).symm
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy12 with hy1 | hy1
        · have h1Q : Point.some x1 y1 h1 = Q := pt_ext hx10 hy1
          rw [h1Q] at hPQ
          have hP0 : (Point.some x y hP : (swCurve a b).Point) = 0 :=
            add_right_cancel (hPQ.trans (zero_add Q).symm)
          cases hP0
        · have h1nQ : Point.some x1 y1 h1 = -Q := by
            rw [Point.neg_some]; exact pt_ext hx10 (by rw [sw_negY]; exact hy1)
          rw [h1nQ, ← h2Q] at hPQ
          exact hx (Point.some.inj (add_right_cancel hPQ)).1
      obtain ⟨x1', y1', h1', x2', y2', h2'', hP1Q, hP1mQ, hsumX', hsumY'⟩ := velu_orbit_sum h2 hd hQ h1 hx1
      have hP1Q_eq : Point.some x1' y1' h1' = Point.some x2 y2 h2' := by
        rw [← hP1Q, ← hPQ, add_assoc, h2Q, hPmQ]
      have hP1mQ_eq : Point.some x2' y2' h2'' = Point.some x y hP := by
        rw [← hP1mQ, ← hPQ, add_assoc, add_neg_cancel, add_zero]
      obtain ⟨hx1'e, hy1'e⟩ := Point.some.inj hP1Q_eq
      obtain ⟨hx2'e, hy2'e⟩ := Point.some.inj hP1mQ_eq
      rw [hPQ, vFun_ne h1 h2 hd hpsi hx1, vFun_ne hP h2 hd hpsi hx]
      exact pt_ext (by rw [← hsumX', ← hsumX, hx1'e, hx2'e]; ring)
        (by rw [← hsumY', ← hsumY, hy1'e, hy2'e]; ring)

end TranslationInvariance

section CollinearityAndHomomorphism
variable {F : Type*} [Field F] [DecidableEq F]
def vM (a b x0 m c : F) : F :=
  let yL := m * x0 + c
  let D := (x0^3 + a * x0 + b) - yL^2
  m + (vT a x0*yL - vU a b x0*m) / D
def vC (a b x0 m c : F) : F :=
  let yL := m * x0 + c
  let D := (x0^3 + a * x0 + b) - yL^2
  let M := vM a b x0 m c
  yL-M*x0-(m-M)*(3*x0-m^2)-(-2*yL*vU a b x0 / D)
omit [DecidableEq F] in
theorem velu_line {a b x0 m c x y : F} (hpsi : psi3Val a b x0 = 0)
    (heq : y^2 = x^3 + a * x + b) (hline : y = m * x + c)
    (hz : x - x0 ≠ 0) (hD : (x0^3 + a * x0 + b) - (m * x0 + c)^2 ≠ 0) :
    vY a b x0 x y = vM a b x0 m c * vX a b x0 x + vC a b x0 m c := by
  set z := x - x0; set T := 3*x0^2 + a; set U := x0^3 + a * x0 + b; set yL := m * x0 + c
  have hx : x = z + x0 := by ring
  have hc : c = yL - m * x0 := by ring
  have ha : a = T - 3*x0^2 := by ring
  have hb : b = U + 2*x0^3 - T * x0 := by linear_combination -x0*ha
  have hT2 : T^2 - 12*x0*U = 0 := sub_eq_zero.mpr (psi3_eq_T_sq a b x0 hpsi)
  have hy_sub : y = m * z + yL := by rw [hline, hx, hc]; ring
  have hroot : (z^3 + 3*x0*z^2 + T * z + U) - (m * z + yL)^2 = 0 := by
    rw [← hy_sub, heq, hx, ha, hb]; ring
  unfold vY vX vC vM vT vU; rw [hy_sub]
  change (m * z+yL) * (1-(6*x0^2+2*a) / z^2-2*(4*U) / z^3) =
    (m+((6*x0^2+2*a) * yL-4*U * m) / (U-yL^2)) *
      (x + (6*x0^2 + 2*a) / z + 4*U / z^2) +
    (yL-(m+((6*x0^2+2*a)*yL-4*U*m) / (U-yL^2))*x0 -
      (m-(m+((6*x0^2+2*a)*yL-4*U*m) / (U-yL^2)))*(3*x0-m^2) -
      (-2*yL * (4*U) / (U - yL^2)))
  field_simp [hz, hD]; rw [hx, ha]
  linear_combination (-2*z^2*yL)*hT2+(-((2*T*yL-4*U*m)*z+8*yL*U))*hroot
omit [DecidableEq F] in
theorem velu_vieta_sum {a b x0 m c z1 z2 z3 : F} (hpsi : psi3Val a b x0 = 0)
    (hz1 : z1 ≠ 0) (hz2 : z2 ≠ 0) (hz3 : z3 ≠ 0)
    (he1 : z1 + z2 + z3 = m^2 - 3*x0)
    (he2 : z1*z2 + z2*z3 + z3*z1 = (3*x0^2 + a) - 2*m * (m * x0 + c))
    (he3 : z1*z2*z3 = -((x0^3 + a * x0 + b) - (m * x0 + c)^2)) :
    vX a b x0 (z1 + x0) + vX a b x0 (z2 + x0) + vX a b x0 (z3 + x0) =
      (vM a b x0 m c)^2 := by
  set T := 3*x0^2 + a; set U := x0^3 + a * x0 + b; set yL := m * x0 + c; set D := U - yL^2
  have hD : D ≠ 0 := by
    intro h0; exact mul_ne_zero (mul_ne_zero hz1 hz2) hz3 (by rw [he3, h0, neg_zero])
  have ha : a = T - 3*x0^2 := by ring
  have hT2 : T^2 - 12*x0*U = 0 := sub_eq_zero.mpr (psi3_eq_T_sq a b x0 hpsi)
  have hinv1 : 1 / z1 + 1 / z2 + 1 / z3 = -(T - 2*m * yL) / D := by
    field_simp [hz1, hz2, hz3, hD]; linear_combination D * he2 + (T - 2*m*yL) * he3
  have hinv2 : 1 / z1^2 + 1 / z2^2 + 1 / z3^2 =
      ((T - 2*m * yL)^2 - 2*D * (3*x0 - m^2)) / D^2 := by
    have hsq : (1 / z1 + 1 / z2 + 1 / z3)^2 - 2*(1 / (z1*z2) + 1 / (z2*z3) + 1 / (z3*z1)) =
        1 / z1^2 + 1 / z2^2 + 1 / z3^2 := by field_simp [hz1, hz2, hz3]; ring
    have hpair : 1 / (z1*z2) + 1 / (z2*z3) + 1 / (z3*z1) = (3*x0 - m^2) / D := by
      field_simp [hz1, hz2, hz3, hD]; linear_combination D * he1 - (3*x0 - m^2) * he3
    rw [← hsq, hinv1, hpair]; field_simp [hD]
  have hsum_velu : vX a b x0 (z1 + x0) + vX a b x0 (z2 + x0) + vX a b x0 (z3 + x0) =
      3*x0 + (z1 + z2 + z3) + vT a x0*(1 / z1 + 1 / z2 + 1 / z3) +
        vU a b x0*(1 / z1^2 + 1 / z2^2 + 1 / z3^2) := by
    unfold vX; simp only [add_sub_cancel_right]; ring
  rw [hsum_velu, he1, hinv1, hinv2]; unfold vM vT vU
  change 3*x0+(m^2-3*x0)+(6*x0^2+2*a) * (-(T-2*m * yL) / D) +
      4*U*(((T-2*m*yL)^2-2*D*(3*x0-m^2)) / D^2) =
    (m+((6*x0^2+2*a) * yL-4*U * m) / D)^2
  field_simp [hD]; have hDdef : D = U - yL^2 := rfl; rw [hDdef, ha]
  linear_combination (-2*yL^2 + 2*U) * hT2
omit [DecidableEq F] in
theorem velu_tan {a b x0 m c x y : F} (h2 : (2 : F) ≠ 0)
    (hpsi : psi3Val a b x0 = 0) (heq : y^2 = x^3 + a * x + b) (hline : y = m * x + c)
    (htan : 3*x^2 + a = 2*m * y) (hy : y ≠ 0) (hz : x - x0 ≠ 0)
    (hD : (x0^3 + a * x0 + b) - (m * x0 + c)^2 ≠ 0) :
    3*(vX a b x0 x)^2 + vA' a x0 = 2*vM a b x0 m c * vY a b x0 x y := by
  set z := x - x0; set T := 3*x0^2 + a; set U := x0^3 + a * x0 + b; set yL := m * x0 + c
  set fz := z^3 + 3*x0*z^2 + T * z + U; set S := 3*z^2 + 6*x0*z + T
  have hx : x = z + x0 := by ring
  have hc : c = yL - m * x0 := by ring
  have ha : a = T - 3*x0^2 := by ring
  have hb : b = U + 2*x0^3 - T * x0 := by linear_combination -x0*ha
  have hT2 : T^2 - 12*x0*U = 0 := sub_eq_zero.mpr (psi3_eq_T_sq a b x0 hpsi)
  have h2y : 2*y ≠ 0 := mul_ne_zero h2 hy
  have hy2 : y^2 = fz := by rw [heq, hx, ha, hb]; ring
  have hm_eq : m = S / (2*y) := by
    rw [eq_div_iff h2y]; have hS : 3*x^2 + a = S := by rw [hx, ha]; ring
    linear_combination -htan + hS
  have hyL_eq : yL = (2*fz - S * z) / (2*y) := by
    rw [eq_div_iff h2y]
    have hmy : y = m * z + yL := by rw [hline, hx, hc]; ring
    have h2ym : 2*y * m = S := by rw [hm_eq]; field_simp [h2y]
    linear_combination (-2*y) * hmy - z * h2ym + 2*hy2
  set yL2 := 2*fz - S * z; set D4 := 4*fz * U - yL2^2
  have hD4_eq : 4*y^2*(U - yL^2) = D4 := by
    rw [hyL_eq]
    calc 4*y^2*(U - (yL2 / (2*y))^2) = 4*y^2*U - yL2^2 := by field_simp [h2y]; ring
      _ = D4 := by rw [hy2]
  have h4y2 : 4*y^2 ≠ 0 := by
    have : (4 : F) * y^2 = (2*y)^2 := by ring
    rw [this]; exact pow_ne_zero 2 h2y
  have hD4_ne : D4 ≠ 0 := by rw [← hD4_eq]; exact mul_ne_zero h4y2 hD
  set MD8 := S * D4 + 4*fz * (2*T * yL2 - 4*U * S)
  have h6a : 6*x0^2 + 2*a = 2*T := by rw [ha]; ring
  have hM_eq : vM a b x0 m c = MD8 / (2*y * D4) := by
    unfold vM vT vU
    change m+((6*x0^2+2*a)*yL-4*U*m) / (U-yL^2) = MD8 / (2*y*D4)
    have hU_sub : U - yL^2 = D4 / (4*y^2) := by rw [eq_div_iff h4y2, mul_comm, hD4_eq]
    rw [hU_sub, hm_eq, hyL_eq, h6a]; field_simp [h2y, hD4_ne]
    linear_combination (4*(2*T*yL2-4*U*S))*hy2
  rw [hM_eq]; unfold vX vY vA' vT vU
  change 3*(x+(6*x0^2+2*a) / z+4*U / z^2)^2+(a-5*(6*x0^2+2*a)) =
    2*(MD8 / (2*y*D4))*(y*(1-(6*x0^2+2*a) / z^2-2*(4*U) / z^3))
  rw [h6a, hx, ha]; field_simp [hz, h2y, hD4_ne]
  have hcore : D4*(3*(z^3 + x0*z^2 + 2*T * z + 4*U)^2 + (-9*T - 3*x0^2) * z^4) =
      MD8*(z^3 - 2*T * z - 8*U) * z := by
    dsimp only [MD8, D4, yL2, S, fz]
    linear_combination
      (-14*z^8+56*U * z^5+16*U^2*z^2+12*T * z^6 +
        24*T * U * z^3+2*T^2*z^4-24*x0*z^7 +
        120*x0*U*z^4+24*x0*T*z^5)*hT2
  linear_combination hcore
omit [DecidableEq F] in
lemma monic_cubic_vieta {p q r z1 z2 z3 : F}
    (h12 : z1 ≠ z2) (h13 : z1 ≠ z3) (h23 : z2 ≠ z3)
    (hr1 : z1^3 + p * z1^2 + q * z1 + r = 0)
    (hr2 : z2^3 + p * z2^2 + q * z2 + r = 0)
    (hr3 : z3^3 + p * z3^2 + q * z3 + r = 0) :
    z1 + z2 + z3 = -p ∧ z1*z2 + z2*z3 + z3*z1 = q ∧ z1*z2*z3 = -r := by
  have hd12 : z1^2 + z1*z2 + z2^2 + p * (z1 + z2) + q = 0 :=
    (mul_eq_zero.mp (by linear_combination hr1 - hr2 :
      (z1 - z2) * (z1^2 + z1*z2 + z2^2 + p * (z1 + z2) + q) = 0)).resolve_left (sub_ne_zero.mpr h12)
  have hd13 : z1^2 + z1*z3 + z3^2 + p * (z1 + z3) + q = 0 :=
    (mul_eq_zero.mp (by linear_combination hr1 - hr3 :
      (z1 - z3) * (z1^2 + z1*z3 + z3^2 + p * (z1 + z3) + q) = 0)).resolve_left (sub_ne_zero.mpr h13)
  have hp : z1 + z2 + z3 = -p := by
    have h0 := (mul_eq_zero.mp (by linear_combination hd12 - hd13 :
      (z2 - z3) * (z1 + z2 + z3 + p) = 0)).resolve_left (sub_ne_zero.mpr h23)
    linear_combination h0
  have hq : z1*z2 + z2*z3 + z3*z1 = q := by linear_combination -hd12 + (z1 + z2) * hp
  exact ⟨hp, hq, by linear_combination hr1 - z1^2*hp + z1 * hq⟩
lemma velu_deg_tan {a b x0 m c z1 z2 z3 X1 : F}
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) (hd : swDisc a b ≠ 0) (hpsi : psi3Val a b x0 = 0)
    (hz1 : z1 ≠ 0) (hz2 : z2 ≠ 0) (hz3 : z3 ≠ 0) (h12 : z1 ≠ z2) (h13 : z1 ≠ z3) (h23 : z2 ≠ z3)
    (he1 : z1 + z2 + z3 = m^2 - 3*x0)
    (he2 : z1*z2 + z2*z3 + z3*z1 = (3*x0^2 + a) - 2*m * (m * x0 + c))
    (he3 : z1*z2*z3 = -((x0^3 + a * x0 + b) - (m * x0 + c)^2))
    (hX1 : vX a b x0 (z1 + x0) = X1) (hX2 : vX a b x0 (z2 + x0) = X1)
    (hX3 : vX a b x0 (z3 + x0) = X1) :
    3*X1^2 + vA' a x0 =
      2*vM a b x0 m c * (vM a b x0 m c * X1 + vC a b x0 m c) := by
  set T := 3*x0^2 + a; set U := x0^3 + a * x0 + b; set yL := m * x0 + c
  have hU : U ≠ 0 := velu_rhs_ne0 h2 hd hpsi
  have ha : a = T - 3*x0^2 := by ring
  have h6a : 6*x0^2 + 2*a = 2*T := by rw [ha]; ring
  have hT2 : T^2 = 12*x0*U := psi3_eq_T_sq a b x0 hpsi
  have hq : ∀ z : F, z ≠ 0 → vX a b x0 (z + x0) = X1 →
      z^3 + (x0 - X1) * z^2 + 2*T * z + 4*U = 0 := by
    intro z hz hXz; unfold vX vT vU at hXz
    simp only [add_sub_cancel_right] at hXz; rw [h6a] at hXz
    have hmul : z^2*(z + x0 + 2*T / z + 4*U / z^2 - X1) = 0 := by rw [hXz, sub_self, mul_zero]
    have hexp : z^2*(z + x0 + 2*T / z + 4*U / z^2 - X1) =
        z^3 + (x0 - X1) * z^2 + 2*T * z + 4*U := by field_simp [hz]; ring
    rwa [hexp] at hmul
  obtain ⟨hv1, hv2, hv3⟩ := monic_cubic_vieta h12 h13 h23 (hq z1 hz1 hX1) (hq z2 hz2 hX2) (hq z3 hz3 hX3)
  have hX1_eq : X1 = m^2 - 2*x0 := by linear_combination he1 - hv1
  have hT_eq : T = -2*m * yL := by linear_combination he2 - hv2
  have hD_eq : U - yL^2 = 4*U := by linear_combination he3 - hv3
  have hyL2 : yL^2 = -3*U := by linear_combination -hD_eq
  have hm2_eq : m^2 = -x0 := by
    have h12' : 12*(x0 + m^2) * U = 0 := by
      linear_combination -hT2 + (T - 2*m*yL) * hT_eq + (4*m^2) * hyL2
    have hsum0 := (mul_eq_zero.mp ((mul_eq_zero.mp h12').resolve_right hU)).resolve_left (ne12 h2 h3)
    linear_combination hsum0
  have h4U : 4*U ≠ 0 := mul_ne_zero (ne4 h2) hU
  have hM_eq : vM a b x0 m c = 3*m := by
    unfold vM vT vU
    change m+((6*x0^2+2*a) * yL-4*U * m) / (U-yL^2) = 3*m
    rw [h6a, hD_eq]
    have hnum : 2*T*yL - 4*U*m = 2*m*(4*U) := by linear_combination (2*yL)*hT_eq - (4*m)*hyL2
    rw [hnum, mul_div_cancel_right₀ _ h4U]; ring
  have hC_eq : vC a b x0 m c = 3*yL + 3*m * x0 - 2*m^3 := by
    unfold vC vU
    change yL - vM a b x0 m c * x0 -
        (m-vM a b x0 m c) * (3*x0-m^2)-(-2*yL * (4*U) / (U-yL^2)) = _
    rw [hM_eq, hD_eq, mul_div_cancel_right₀ _ h4U]; ring
  rw [hM_eq, hC_eq, hX1_eq]; unfold vA' vT; rw [ha]
  linear_combination (-9) * hT_eq + (-3*m^2 + 9*x0) * hm2_eq
lemma vFun_add_gen {a b x0 x1 y1 x2 y2 x3 y3 : F}
    (h1 : (swCurve a b).Nonsingular x1 y1) (h2p : (swCurve a b).Nonsingular x2 y2)
    (h3p : (swCurve a b).Nonsingular x3 y3) (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0)
    (hd : swDisc a b ≠ 0) (hpsi : psi3Val a b x0 = 0)
    (hx1 : x1 ≠ x0) (hx2 : x2 ≠ x0) (hx3 : x3 ≠ x0)
    (hsum : (Point.some x1 y1 h1 : (swCurve a b).Point) + Point.some x2 y2 h2p = Point.some x3 y3 h3p) :
    vFun a b x0 h2 hd hpsi (Point.some x3 y3 h3p) =
      vFun a b x0 h2 hd hpsi (Point.some x1 y1 h1) +
      vFun a b x0 h2 hd hpsi (Point.some x2 y2 h2p) := by
  have heq1 : y1^2 = x1^3 + a * x1 + b := (sw_eq a b x1 y1).mp h1.left
  have heq2 : y2^2 = x2^3 + a * x2 + b := (sw_eq a b x2 y2).mp h2p.left
  have heq3 : y3^2 = x3^3 + a * x3 + b := (sw_eq a b x3 y3).mp h3p.left
  set m := (swCurve a b).slope x1 x2 y1 y2; set c := y1 - m * x1
  set z1 := x1 - x0; set z2 := x2 - x0; set z3 := x3 - x0
  have hz1 : z1 ≠ 0 := sub_ne_zero.mpr hx1
  have hz2 : z2 ≠ 0 := sub_ne_zero.mpr hx2
  have hz3 : z3 ≠ 0 := sub_ne_zero.mpr hx3
  have hline1 : y1 = m * x1 + c := by ring
  have hcoords : y2 = m * x2 + c ∧ -y3 = m * x3 + c ∧ x3 = m^2 - x1 - x2 ∧
      (x1 = x2 → y1 = y2 ∧ y1 ≠ 0 ∧ 3*x1^2 + a = 2*m * y1) := by
    by_cases h12 : x1 = x2
    · have hyn : y1 ≠ (swCurve a b).negY x2 y2 := by
        intro hy_eq; have h0 := Point.add_of_Y_eq (h₁ := h1) (h₂ := h2p) h12 hy_eq
        rw [h0] at hsum; cases hsum
      have hy_eq : y1 = y2 := by
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [heq1, heq2, h12] : y1^2 = y2^2) with h | h
        · exact h
        · exact absurd (by rw [sw_negY]; exact h) hyn
      have hy1_ne : y1 ≠ 0 := by intro hy0; apply hyn; rw [sw_negY, ← hy_eq, hy0, neg_zero]
      have hadd' : (Point.some x1 y1 h1 : (swCurve a b).Point) + Point.some x2 y2 h2p =
          Point.some ((swCurve a b).addX x1 x2 m) ((swCurve a b).addY x1 x2 y1 m)
            (Affine.nonsingular_add h1 h2p (fun hc => hyn hc.2)) := by
        subst h12; subst hy_eq; exact Point.add_of_Y_ne hyn
      rw [hadd'] at hsum; obtain ⟨hx3e, hy3e⟩ := Point.some.inj hsum
      have hx3f : x3 = m^2 - x1 - x2 := by rw [← hx3e]; simp only [Affine.addX, swCurve]; ring
      have hy3f : -y3 = m * x3 + c := by
        rw [← hy3e]; simp only [Affine.addY, Affine.negAddY, sw_negY]; rw [hx3e]; dsimp only [c]; ring
      have htan : 3*x1^2 + a = 2*m * y1 := by
        have hm_sl : m = (3*x1^2 + a) / (2*y1) := by
          dsimp only [m]; rw [← h12, ← hy_eq]; exact sw_slope_self h2 hy1_ne
        rw [hm_sl]; have h2y1 := mul_ne_zero h2 hy1_ne; field_simp [h2y1]
      exact ⟨by rw [← h12, ← hy_eq]; ring, hy3f, hx3f, fun _ => ⟨hy_eq, hy1_ne, htan⟩⟩
    · rw [Point.add_of_X_ne h12] at hsum; obtain ⟨hx3e, hy3e⟩ := Point.some.inj hsum
      have hline2 : y2 = m * x2 + c := by
        dsimp only [c, m]; rw [sw_slope_ne h12]; field_simp [sub_ne_zero.mpr h12]; ring
      have hx3f : x3 = m^2 - x1 - x2 := by rw [← hx3e]; simp only [Affine.addX, swCurve, m]; ring
      have hy3f : -y3 = m * x3 + c := by
        rw [← hy3e]; simp only [Affine.addY, Affine.negAddY, sw_negY]; rw [hx3e]; dsimp only [m, c]; ring
      exact ⟨hline2, hy3f, hx3f, fun h => absurd h h12⟩
  obtain ⟨hline2, hline3, hx3f, hself⟩ := hcoords
  have he1 : z1 + z2 + z3 = m^2 - 3*x0 := by dsimp only [z1, z2, z3]; linear_combination hx3f
  set T := 3*x0^2 + a; set U := x0^3 + a * x0 + b; set yL := m * x0 + c; set D := U - yL^2
  have hroot_gen : ∀ (x y : F), y^2 = x^3 + a * x + b → y = m * x + c →
      (x - x0)^3 + (3*x0 - m^2) * (x - x0)^2 + (T - 2*m * yL) * (x - x0) + D = 0 := by
    intro x y hyeq hyl
    have ha : a = T - 3*x0^2 := by ring
    have hb : b = U + 2*x0^3 - T * x0 := by linear_combination -x0*ha
    have hc' : c = yL - m * x0 := by ring
    have hy' : y = m * (x - x0) + yL := by rw [hyl, hc']; ring
    have hdiff : (x^3 + a * x + b) - y^2 = 0 := by linear_combination -hyeq
    rw [hy', ha, hb] at hdiff; linear_combination hdiff
  have hr1 := hroot_gen x1 y1 heq1 hline1; have hr2 := hroot_gen x2 y2 heq2 hline2
  have he2 : z1*z2 + z2*z3 + z3*z1 = T - 2*m * yL := by
    by_cases h12 : x1 = x2
    · obtain ⟨_, _, htan⟩ := hself h12
      have hz12 : z1 = z2 := by dsimp only [z1, z2]; rw [h12]
      have hderiv : 3*z1^2 + 2*(3*x0 - m^2) * z1 + (T - 2*m * yL) = 0 := by
        have hS : 3*x1^2 + a = 3*z1^2 + 6*x0*z1 + T := by dsimp only [z1, T]; ring
        have hyl1 : y1 = m * z1 + yL := by dsimp only [z1, yL]; linear_combination hline1
        linear_combination htan - hS + (-2*m) * hyl1
      rw [← hz12] at he1 ⊢; linear_combination -hderiv + (2*z1) * he1
    · have hz12 : z1 - z2 ≠ 0 := by
        have : z1 - z2 = x1 - x2 := by dsimp only [z1, z2]; ring
        rw [this]; exact sub_ne_zero.mpr h12
      have hdiv := (mul_eq_zero.mp (by linear_combination hr1 - hr2 :
        (z1-z2)*(z1^2+z1*z2+z2^2+(3*x0-m^2)*(z1+z2)+(T-2*m*yL)) = 0)).resolve_left hz12
      linear_combination -hdiv + (z1 + z2) * he1
  have he3 : z1*z2*z3 = -D := by linear_combination hr1 - z1^2*he1 + z1 * he2
  have hD : D ≠ 0 := by
    intro h0; exact mul_ne_zero (mul_ne_zero hz1 hz2) hz3 (by rw [he3, h0, neg_zero])
  set M := vM a b x0 m c; set C := vC a b x0 m c
  set X1 := vX a b x0 x1; set Y1 := vY a b x0 x1 y1
  set X2 := vX a b x0 x2; set Y2 := vY a b x0 x2 y2
  set X3 := vX a b x0 x3; set Y3 := vY a b x0 x3 (-y3)
  have hL1 : Y1 = M * X1 + C := velu_line hpsi heq1 hline1 hz1 hD
  have hL2 : Y2 = M * X2 + C := velu_line hpsi heq2 hline2 hz2 hD
  have hL3 : Y3 = M * X3 + C := velu_line hpsi (by rw [neg_sq]; exact heq3) hline3 hz3 hD
  have hXsum : X1 + X2 + X3 = M^2 := by
    have hzx : ∀ x : F, (x - x0) + x0 = x := fun x => sub_add_cancel x x0
    simpa only [z1, z2, z3, hzx] using velu_vieta_sum hpsi hz1 hz2 hz3 he1 he2 he3
  have hY3_neg : vY a b x0 x3 y3 = -Y3 := by dsimp only [Y3]; unfold vY; ring
  rw [vFun_ne h3p h2 hd hpsi hx3, vFun_ne h1 h2 hd hpsi hx1,
      vFun_ne h2p h2 hd hpsi hx2]
  set h1' := sw_ns h2 (velu_disc_ne0 h2 hd hpsi) (velu_on_curve hpsi heq1 hz1)
  set h2' := sw_ns h2 (velu_disc_ne0 h2 hd hpsi) (velu_on_curve hpsi heq2 hz2)
  by_cases hX12 : X1 = X2
  · have hY12 : Y1 = Y2 := by rw [hL1, hL2, hX12]
    have htan' : 3*X1^2 + vA' a x0 = 2*M * Y1 := by
      by_cases h12 : x1 = x2
      · obtain ⟨_, hy1_ne, htan⟩ := hself h12
        exact velu_tan h2 hpsi heq1 hline1 htan hy1_ne hz1 hD
      · by_cases hX13 : X1 = X3
        · by_cases h13 : x1 = x3
          · have hz13 : z1 = z3 := by dsimp only [z1, z3]; rw [h13]
            have htan1 : 3*x1^2 + a = 2*m * y1 := by
              have hS : 3*x1^2 + a = 3*z1^2 + 6*x0*z1 + T := by dsimp only [z1, T]; ring
              have hyl1 : y1 = m * z1 + yL := by dsimp only [z1, yL]; linear_combination hline1
              rw [← hz13] at he1 he2; linear_combination hS - 2*m * hyl1 + (2*z1) * he1 - he2
            exact velu_tan h2 hpsi heq1 hline1 htan1
              (sw_yne0 hd heq1 htan1) hz1 hD
          · by_cases h23 : x2 = x3
            · have hz23 : z2 = z3 := by dsimp only [z2, z3]; rw [h23]
              have htan2 : 3*x2^2 + a = 2*m * y2 := by
                have hS : 3*x2^2 + a = 3*z2^2 + 6*x0*z2 + T := by dsimp only [z2, T]; ring
                have hyl2 : y2 = m * z2 + yL := by dsimp only [z2, yL]; linear_combination hline2
                rw [← hz23] at he1 he2; linear_combination hS - 2*m * hyl2 + (2*z2) * he1 - he2
              rw [hX12, hY12]
              exact velu_tan h2 hpsi heq2 hline2 htan2
                (sw_yne0 hd heq2 htan2) hz2 hD
            · have hz12 : z1 ≠ z2 := fun h => h12 (by dsimp only [z1, z2] at h; linear_combination h)
              have hz13 : z1 ≠ z3 := fun h => h13 (by dsimp only [z1, z3] at h; linear_combination h)
              have hz23 : z2 ≠ z3 := fun h => h23 (by dsimp only [z2, z3] at h; linear_combination h)
              rw [hL1]
              exact velu_deg_tan h2 h3 hd hpsi hz1 hz2 hz3 hz12 hz13 hz23 he1 he2 he3
                (by dsimp only [z1, X1]; rw [sub_add_cancel])
                (by dsimp only [z2]; rw [sub_add_cancel]; exact hX12.symm)
                (by dsimp only [z3]; rw [sub_add_cancel]; exact hX13.symm)
        · have heq1' := velu_on_curve hpsi heq1 hz1
          have heq3' := velu_on_curve hpsi (by rw [neg_sq]; exact heq3) hz3
          have hdiv := (mul_eq_zero.mp (by
            linear_combination -heq3' + heq1' + (Y3 + M * X3 + C) * hL3 - (Y1 + M * X1 + C) * hL1 :
            (X3-X1) * (X3^2+X3*X1+X1^2-M^2*(X3+X1)+vA' a x0-2*M * C) = 0
            )).resolve_left (sub_ne_zero.mpr (Ne.symm hX13))
          rw [← hX12] at hXsum; linear_combination hdiv + (X1 - X3) * hXsum - (2*M) * hL1
    have hY1_ne : Y1 ≠ 0 :=
      sw_yne0 (velu_disc_ne0 h2 hd hpsi) (velu_on_curve hpsi heq1 hz1) htan'
    have hYn : Y1 ≠ (swCurve (vA' a x0) (vB' a b x0)).negY X1 Y1 := by
      rw [sw_negY]; intro h; exact hY1_ne ((mul_eq_zero.mp (by linear_combination h : 2*Y1 = 0)).resolve_left h2)
    have hpt2 : (Point.some X2 Y2 h2' : (swCurve (vA' a x0) (vB' a b x0)).Point) =
        Point.some X1 Y1 h1' := pt_ext hX12.symm hY12.symm
    rw [hpt2, Point.add_of_Y_ne hYn]
    have hsl' : (swCurve (vA' a x0) (vB' a b x0)).slope X1 X1 Y1 Y1 = M := by
      rw [sw_slope_self h2 hY1_ne, htan']; have h2Y1 := mul_ne_zero h2 hY1_ne; field_simp [h2Y1]
    have hax' : (swCurve (vA' a x0) (vB' a b x0)).addX X1 X1
        ((swCurve (vA' a x0) (vB' a b x0)).slope X1 X1 Y1 Y1) = X3 := by
      rw [hsl']; simp only [Affine.addX, swCurve]; rw [← hX12] at hXsum; linear_combination -hXsum
    have hay' : (swCurve (vA' a x0) (vB' a b x0)).addY X1 X1 Y1
        ((swCurve (vA' a x0) (vB' a b x0)).slope X1 X1 Y1 Y1) = vY a b x0 x3 y3 := by
      simp only [Affine.addY, Affine.negAddY, sw_negY]; rw [hax', hsl', hY3_neg]; linear_combination hL3 - hL1
    exact pt_ext hax'.symm hay'.symm
  · rw [Point.add_of_X_ne hX12]
    have hsl' : (swCurve (vA' a x0) (vB' a b x0)).slope X1 X2 Y1 Y2 = M := by
      rw [sw_slope_ne hX12, hL1, hL2]; field_simp [sub_ne_zero.mpr hX12]; ring
    have hax' : (swCurve (vA' a x0) (vB' a b x0)).addX X1 X2
        ((swCurve (vA' a x0) (vB' a b x0)).slope X1 X2 Y1 Y2) = X3 := by
      rw [hsl']; simp only [Affine.addX, swCurve]; linear_combination -hXsum
    have hay' : (swCurve (vA' a x0) (vB' a b x0)).addY X1 X2 Y1
        ((swCurve (vA' a x0) (vB' a b x0)).slope X1 X2 Y1 Y2) = vY a b x0 x3 y3 := by
      simp only [Affine.addY, Affine.negAddY, sw_negY]; rw [hax', hsl', hY3_neg]; linear_combination hL3 - hL1
    exact pt_ext hax'.symm hay'.symm
/-- Full additivity `φ(P1 + P2) = φ(P1) + φ(P2)` on `(swCurve a b).Point`. -/
theorem vFun_add (a b x0 : F) (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0)
    (hd : swDisc a b ≠ 0) (hpsi : psi3Val a b x0 = 0) (P1 P2 : (swCurve a b).Point) :
    vFun a b x0 h2 hd hpsi (P1 + P2) =
      vFun a b x0 h2 hd hpsi P1 + vFun a b x0 h2 hd hpsi P2 := by
  cases P1 with
  | zero =>
    change vFun a b x0 h2 hd hpsi (0 + P2) = vFun a b x0 h2 hd hpsi 0 + vFun a b x0 h2 hd hpsi P2
    rw [zero_add, vFun_zero, zero_add]
  | some x1 y1 h1 =>
    cases P2 with
    | zero =>
      change vFun a b x0 h2 hd hpsi (Point.some x1 y1 h1 + 0) =
        vFun a b x0 h2 hd hpsi (Point.some x1 y1 h1) + vFun a b x0 h2 hd hpsi 0
      rw [add_zero, vFun_zero, add_zero]
    | some x2 y2 h2p =>
      by_cases hx1 : x1 = x0
      · subst hx1; rw [vFun_eq0 h1 h2 hd hpsi rfl, zero_add, add_comm]
        exact vFun_add_Q h1 h2 hd hpsi _
      · by_cases hx2 : x2 = x0
        · subst hx2; rw [vFun_eq0 h2p h2 hd hpsi rfl, add_zero]
          exact vFun_add_Q h2p h2 hd hpsi _
        · cases hsum : (Point.some x1 y1 h1 : (swCurve a b).Point) + Point.some x2 y2 h2p with
          | zero =>
            change vFun a b x0 h2 hd hpsi 0 = _
            have hneg : (Point.some x2 y2 h2p : (swCurve a b).Point) = -(Point.some x1 y1 h1) :=
              eq_neg_of_add_eq_zero_right (hsum : (Point.some x1 y1 h1 : (swCurve a b).Point) + _ = 0)
            rw [vFun_zero, hneg, vFun_neg, add_neg_cancel]
          | some x3 y3 h3p =>
            by_cases hx3 : x3 = x0
            · subst hx3; rw [vFun_eq0 h3p h2 hd hpsi rfl]
              have hP2_eq : (Point.some x2 y2 h2p : (swCurve a b).Point) =
                  -(Point.some x1 y1 h1) + Point.some x3 y3 h3p := by
                rw [← hsum, neg_add_cancel_left]
              rw [hP2_eq, vFun_add_Q h3p h2 hd hpsi, vFun_neg, add_neg_cancel]
            · exact vFun_add_gen h1 h2p h3p h2 h3 hd hpsi hx1 hx2 hx3 hsum
/-- Explicit Vélu 3-isogeny homomorphism `φ : E.Point →+ E'.Point`. -/
def velu3Hom (a b x0 : F) (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0)
    (hd : swDisc a b ≠ 0) (hpsi : psi3Val a b x0 = 0) :
    (swCurve a b).Point →+ (swCurve (vA' a x0) (vB' a b x0)).Point where
  toFun := vFun a b x0 h2 hd hpsi
  map_zero' := vFun_zero a b x0 h2 hd hpsi
  map_add' := vFun_add a b x0 h2 h3 hd hpsi
lemma velu3Hom_apply (a b x0 : F) (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0)
    (hd : swDisc a b ≠ 0) (hpsi : psi3Val a b x0 = 0) (P : (swCurve a b).Point) :
    velu3Hom a b x0 h2 h3 hd hpsi P = vFun a b x0 h2 hd hpsi P := rfl
/-- Exact kernel characterization: `P ∈ ker(velu3Hom)` iff `P ∈ {0, Q, -Q}`. -/
theorem velu3Hom_ker_iff {a b x0 y0 : F} (hQ : (swCurve a b).Nonsingular x0 y0)
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) (hd : swDisc a b ≠ 0) (hpsi : psi3Val a b x0 = 0)
    (P : (swCurve a b).Point) :
    P ∈ (velu3Hom a b x0 h2 h3 hd hpsi).ker ↔
      P = 0 ∨ P = Point.some x0 y0 hQ ∨ P = -(Point.some x0 y0 hQ) := by
  change vFun a b x0 h2 hd hpsi P = 0 ↔ _
  cases P with
  | zero => exact ⟨fun _ => Or.inl rfl, fun _ => rfl⟩
  | some x y h =>
    constructor
    · intro hker
      by_cases hx : x = x0
      · have hy2 : y^2 = y0^2 := by
          have h1 := (sw_eq a b x y).mp h.left
          rw [hx] at h1; exact h1.trans ((sw_eq a b x0 y0).mp hQ.left).symm
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hy2 with hy | hy
        · exact Or.inr (Or.inl (pt_ext hx hy))
        · exact Or.inr (Or.inr (by rw [Point.neg_some]; exact pt_ext hx (by rw [sw_negY]; exact hy)))
      · rw [vFun_ne h h2 hd hpsi hx] at hker; cases hker
    · rintro (h0 | hPQ | hPnQ)
      · cases h0
      · exact vFun_eq0 h h2 hd hpsi (Point.some.inj hPQ).1
      · rw [Point.neg_some] at hPnQ
        exact vFun_eq0 h h2 hd hpsi (Point.some.inj hPnQ).1
/-- Exact order-3 kernel cardinality: `Nat.card (velu3Hom ...).ker = 3`. -/
theorem velu3Hom_ker_card {a b x0 y0 : F} (hQ : (swCurve a b).Nonsingular x0 y0)
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) (hd : swDisc a b ≠ 0) (hpsi : psi3Val a b x0 = 0) :
    Nat.card (velu3Hom a b x0 h2 h3 hd hpsi).ker = 3 := by
  set Q : (swCurve a b).Point := Point.some x0 y0 hQ
  have hy0 : y0 ≠ 0 := by
    intro h0; apply velu_rhs_ne0 h2 hd hpsi
    rw [← (sw_eq a b x0 y0).mp hQ.left, h0]; ring
  have hQ0 : Q ≠ 0 := fun h => by dsimp only [Q] at h; cases h
  have hnQ0 : -Q ≠ 0 := fun h => hQ0 (neg_eq_zero.mp h)
  have hQnQ : Q ≠ -Q := by
    intro h; rw [Point.neg_some] at h
    have hy := (Point.some.inj h).2; rw [sw_negY] at hy
    exact hy0 ((mul_eq_zero.mp (by linear_combination hy : 2*y0 = 0)).resolve_left h2)
  have h0m : (0 : (swCurve a b).Point) ∈ (velu3Hom a b x0 h2 h3 hd hpsi).ker :=
    (velu3Hom_ker_iff hQ h2 h3 hd hpsi 0).mpr (Or.inl rfl)
  have hQm : Q ∈ (velu3Hom a b x0 h2 h3 hd hpsi).ker :=
    (velu3Hom_ker_iff hQ h2 h3 hd hpsi Q).mpr (Or.inr (Or.inl rfl))
  have hnQm : -Q ∈ (velu3Hom a b x0 h2 h3 hd hpsi).ker :=
    (velu3Hom_ker_iff hQ h2 h3 hd hpsi (-Q)).mpr (Or.inr (Or.inr rfl))
  let e : Fin 3 ≃ (velu3Hom a b x0 h2 h3 hd hpsi).ker :=
    { toFun := fun i => if i.1 = 0 then ⟨0, h0m⟩ else if i.1 = 1 then ⟨Q, hQm⟩ else ⟨-Q, hnQm⟩
      invFun := fun P => if P.1 = 0 then ⟨0, by decide⟩ else if P.1 = Q then ⟨1, by decide⟩ else ⟨2, by decide⟩
      left_inv := fun i => by fin_cases i <;> simp [hQ0, hnQ0, hQnQ.symm]
      right_inv := fun ⟨P, hP⟩ => by
        have hmem : P = 0 ∨ P = Q ∨ P = -Q := (velu3Hom_ker_iff hQ h2 h3 hd hpsi P).mp hP
        rcases hmem with rfl | rfl | rfl <;> simp [hQ0, hnQ0, hQnQ.symm] }
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fin]

end CollinearityAndHomomorphism

section RescalingAndDualIsogeny
variable {F : Type*} [Field F] [DecidableEq F]
def rFun (a b : F) (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) (hd : swDisc a b ≠ 0) :
    (swCurve (81*a) (729*b)).Point → (swCurve a b).Point
  | Point.zero => 0
  | Point.some X Y h =>
      Point.some (X / 9) (Y / 27) (sw_ns h2 hd (by
        have heq := (sw_eq (81*a) (729*b) X Y).mp h.left
        rw [div_pow, div_pow, heq]; field_simp [ne9 h3, ne27 h3]; ring))
def rescaleHom (a b : F) (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) (hd : swDisc a b ≠ 0) :
    (swCurve (81*a) (729*b)).Point →+ (swCurve a b).Point where
  toFun := rFun a b h2 h3 hd
  map_zero' := rfl
  map_add' P1 P2 := by
    have h9 := ne9 h3; have h27 := ne27 h3
    cases P1 with
    | zero => change rFun a b h2 h3 hd (0 + P2) = 0 + rFun a b h2 h3 hd P2; simp
    | some X1 Y1 h1 =>
      cases P2 with
      | zero =>
        change rFun a b h2 h3 hd (Point.some X1 Y1 h1 + 0) =
          rFun a b h2 h3 hd (Point.some X1 Y1 h1) + 0; simp
      | some X2 Y2 h2p =>
        by_cases hX : X1 = X2
        · have hX' : X1 / 9 = X2 / 9 := congrArg (· / 9) hX
          by_cases hY : Y1 = (swCurve (81*a) (729*b)).negY X2 Y2
          · have hY' : Y1 / 27 = (swCurve a b).negY (X2 / 9) (Y2 / 27) := by
              rw [sw_negY] at hY ⊢; rw [hY, neg_div]
            rw [Point.add_of_Y_eq hX hY]; dsimp only [rFun]; rw [Point.add_of_Y_eq hX' hY']
          · have hY' : Y1 / 27 ≠ (swCurve a b).negY (X2 / 9) (Y2 / 27) := by
              rw [sw_negY] at hY ⊢; intro h; apply hY
              have := congrArg (· * 27) h; field_simp [h27] at this; exact this
            have hYeq : Y1 = Y2 := by
              have h1e := (sw_eq (81*a) (729*b) X1 Y1).mp h1.left
              have h2e := (sw_eq (81*a) (729*b) X2 Y2).mp h2p.left
              rw [hX] at h1e
              rcases sq_eq_sq_iff_eq_or_eq_neg.mp (h1e.trans h2e.symm) with h | h
              · exact h
              · exact absurd (by rw [sw_negY]; exact h) hY
            subst hX; subst hYeq
            rw [Point.add_of_Y_ne hY]; dsimp only [rFun]; rw [Point.add_of_Y_ne hY']
            have hsl : (swCurve a b).slope (X1 / 9) (X1 / 9) (Y1 / 27) (Y1 / 27) =
                (swCurve (81*a) (729*b)).slope X1 X1 Y1 Y1 / 3 := by
              have hY1ne : Y1 ≠ 0 := fun h0 => hY (by rw [sw_negY, h0, neg_zero])
              rw [sw_slope_self h2 (div_ne_zero hY1ne h27), sw_slope_self h2 hY1ne]
              field_simp [h2, h3, h9, h27, hY1ne]; ring
            exact pt_ext (by rw [hsl]; simp only [Affine.addX, swCurve]; field_simp [h3, h9]; ring)
              (by simp only [Affine.addY, Affine.negAddY, Affine.addX, sw_negY]; rw [hsl]; simp only [swCurve]
                  field_simp [h3, h9, h27]; ring)
        · have hX' : X1 / 9 ≠ X2 / 9 := fun h => hX (by
            have := congrArg (· * 9) h; field_simp [h9] at this; exact this)
          rw [Point.add_of_X_ne hX]; dsimp only [rFun]; rw [Point.add_of_X_ne hX']
          have hsl : (swCurve a b).slope (X1 / 9) (X2 / 9) (Y1 / 27) (Y2 / 27) =
              (swCurve (81*a) (729*b)).slope X1 X2 Y1 Y2 / 3 := by
            rw [sw_slope_ne hX', sw_slope_ne hX]; field_simp [h3, h9, h27, sub_ne_zero.mpr hX]; ring
          exact pt_ext (by rw [hsl]; simp only [Affine.addX, swCurve]; field_simp [h3, h9]; ring)
            (by simp only [Affine.addY, Affine.negAddY, Affine.addX, sw_negY]; rw [hsl]; simp only [swCurve]
                field_simp [h3, h9, h27]; ring)
lemma rescaleHom_apply (a b : F) (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0)
    (hd : swDisc a b ≠ 0) (P : (swCurve (81*a) (729*b)).Point) :
    rescaleHom a b h2 h3 hd P = rFun a b h2 h3 hd P := rfl
def swCast {a1 b1 a2 b2 : F} (ha : a1 = a2) (hb : b1 = b2) :
    (swCurve a1 b1).Point →+ (swCurve a2 b2).Point := by
  subst ha; subst hb; exact AddMonoidHom.id _
lemma swCast_some {a1 b1 a2 b2 x y : F} (ha : a1 = a2) (hb : b1 = b2)
    (h : (swCurve a1 b1).Nonsingular x y) :
    swCast ha hb (Point.some x y h) = Point.some x y (by subst ha; subst hb; exact h) := by
  subst ha; subst hb; rfl
def dCast (a b x0 : F) :
    (swCurve (vA' (vA' a x0) (-3*x0)) (vB' (vA' a x0) (vB' a b x0) (-3*x0))).Point →+
      (swCurve (81*a) (729*b)).Point :=
  swCast (dual_a'' a x0) (dual_b'' a b x0)
/-- Explicit dual 3-isogeny `φ̂ : E'.Point →+ E.Point` over any field `F` (`char ≠ 2, 3`). -/
def dualVelu3Hom (a b x0 : F) (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0)
    (hd : swDisc a b ≠ 0) (hpsi : psi3Val a b x0 = 0) :
    (swCurve (vA' a x0) (vB' a b x0)).Point →+ (swCurve a b).Point :=
  (rescaleHom a b h2 h3 hd).comp ((dCast a b x0).comp
    (velu3Hom (vA' a x0) (vB' a b x0) (-3*x0) h2 h3
      (velu_disc_ne0 h2 hd hpsi) (dual_psi3 a b x0 hpsi)))
lemma dVelu3_ne {a b x0 X Y : F}
    (h : (swCurve (vA' a x0) (vB' a b x0)).Nonsingular X Y)
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) (hd : swDisc a b ≠ 0) (hpsi : psi3Val a b x0 = 0)
    (hX : X ≠ -3*x0) :
    ∃ hres : (swCurve a b).Nonsingular
      (vX (vA' a x0) (vB' a b x0) (-3*x0) X / 9)
      (vY (vA' a x0) (vB' a b x0) (-3*x0) X Y / 27),
      dualVelu3Hom a b x0 h2 h3 hd hpsi (Point.some X Y h) =
        Point.some (vX (vA' a x0) (vB' a b x0) (-3*x0) X / 9)
          (vY (vA' a x0) (vB' a b x0) (-3*x0) X Y / 27) hres := by
  have h1 : dualVelu3Hom a b x0 h2 h3 hd hpsi (Point.some X Y h) =
      rFun a b h2 h3 hd (Point.some (vX (vA' a x0) (vB' a b x0) (-3*x0) X)
        (vY (vA' a x0) (vB' a b x0) (-3*x0) X Y)
        (by have hns := sw_ns h2 (velu_disc_ne0 h2 (velu_disc_ne0 h2 hd hpsi) (dual_psi3 a b x0 hpsi))
              (velu_on_curve (dual_psi3 a b x0 hpsi) ((sw_eq _ _ X Y).mp h.left) (sub_ne_zero.mpr hX))
            rwa [dual_a'', dual_b''] at hns)) := by
    simp only [dualVelu3Hom, AddMonoidHom.comp_apply, velu3Hom_apply, rescaleHom_apply, dCast]
    rw [vFun_ne h h2 (velu_disc_ne0 h2 hd hpsi) (dual_psi3 a b x0 hpsi) hX, swCast_some]
  exact ⟨_, h1⟩
omit [DecidableEq F] in
lemma hy3_alg {y Nlam fz z x0 P3 x3s : F} (h6 : (6 : F) ≠ 0) (h36 : (36 : F) ≠ 0)
    (h216 : (216 : F) ≠ 0) (hfz : fz ≠ 0) (hP3 : P3 ≠ 0) :
    y * Nlam / (6*fz*P3) * (z + x0 - x3s / (36*fz*P3^2)) - y =
      y * (Nlam * (36*fz*(z+x0)*P3^2 - x3s) - 216*fz^2*P3^3) / (216*fz^2*P3^3) := by
  field_simp [h6, h36, h216, hfz, hP3]; ring
omit [DecidableEq F] in
lemma dual_comp_x_div {x0 T U z fz P3 x3s tp up : F}
    (h9 : (9 : F) ≠ 0) (hz : z ≠ 0) (hP3 : P3 ≠ 0) (h36 : 36*fz*P3^2 ≠ 0)
    (hpoly : 4*fz*(P3^2*(z^3+x0*z^2+2*T*z+4*U)+tp*z^5*P3+up*z^8) = z^2*x3s) :
    (P3^2*(z^3+x0*z^2+2*T*z+4*U)+tp*z^5*P3+up*z^8)/(9*z^2*P3^2) = x3s/(36*fz*P3^2) := by
  rw [div_eq_div_iff (mul_ne_zero (mul_ne_zero h9 (pow_ne_zero 2 hz)) (pow_ne_zero 2 hP3)) h36]
  linear_combination (9*P3^2)*hpoly
omit [DecidableEq F] in
lemma dual_comp_y_div {x0 T U z y fz P3 Nlam x3s tp up : F}
    (h27 : (27 : F) ≠ 0) (hz : z ≠ 0) (hP3 : P3 ≠ 0) (h216 : 216*fz^2*P3^3 ≠ 0)
    (hpoly : 8*fz^2*((z^3-2*T*z-8*U)*(P3^3-tp*z^6*P3-2*up*z^9)) =
      z^3*(Nlam*(36*fz*(z+x0)*P3^2-x3s)-216*fz^2*P3^3)) :
    y*((z^3-2*T*z-8*U)*(P3^3-tp*z^6*P3-2*up*z^9))/(27*z^3*P3^3) =
      y*(Nlam*(36*fz*(z+x0)*P3^2-x3s)-216*fz^2*P3^3)/(216*fz^2*P3^3) := by
  rw [div_eq_div_iff (mul_ne_zero (mul_ne_zero h27 (pow_ne_zero 3 hz)) (pow_ne_zero 3 hP3)) h216]
  linear_combination (27*P3^3*y)*hpoly
omit [DecidableEq F] in
lemma dual_comp_x_poly (x0 T U z : F) (hT2 : T^2 - 12*x0*U = 0) :
    let fz := z^3+3*x0*z^2+T*z+U; let S := 3*z^2+6*x0*z+T
    let P3 := z^4+4*x0*z^3+2*T*z^2+4*U*z; let tp := 54*x0^2+2*(-9*T-3*x0^2)
    let up := 4*((-3*x0)^3+(-9*T-3*x0^2)*(-3*x0)+(-27*U+2*x0^3-15*x0*T))
    let Nlam := 16*fz^2-3*S*P3; let x3s := Nlam^2-72*fz*(z+x0)*P3^2+27*P3^3
    4*fz*(P3^2*(z^3+x0*z^2+2*T*z+4*U)+tp*z^5*P3+up*z^8) = z^2*x3s := by
  dsimp only; linear_combination
    (-153*z^10-216*U*z^7-144*U^2*z^4-212*T*z^8-176*T*U*z^5-68*T^2*z^6-696*x0*z^9-480*x0*U*z^6-432*x0*T*z^7-720*x0^2*z^8)*hT2
omit [DecidableEq F] in
/-- Core polynomial identity for `y(φ̂(φ(P))) = y(3 • P)`. -/
lemma dual_comp_y_poly (x0 T U z : F) (hT2 : T^2 - 12*x0*U = 0) :
    let fz := z^3 + 3*x0*z^2 + T * z + U
    let S := 3*z^2 + 6*x0*z + T
    let P3 := z^4 + 4*x0*z^3 + 2*T * z^2 + 4*U * z
    let tp := 54*x0^2 + 2*(-9*T - 3*x0^2)
    let up := 4*((-3*x0)^3 + (-9*T - 3*x0^2) * (-3*x0) + (-27*U + 2*x0^3 - 15*x0*T))
    let Nlam := 16*fz^2 - 3*S * P3
    let x3s := Nlam^2 - 72*fz * (z + x0) * P3^2 + 27*P3^3
    8*fz^2*((z^3-2*T*z-8*U)*(P3^3-tp*z^6*P3-2*up*z^9)) =
      z^3*(Nlam * (36*fz * (z + x0) * P3^2 - x3s) - 216*fz^2*P3^3) := by
  dsimp only
  linear_combination
    (1023*z^17-300*U * z^14-2016*U^2*z^11+960*U^3*z^8 +
      3840*U^4*z^5+2399*T*z^15-84*T*U*z^12 +
      3408*T * U^2*z^9+9536*T * U^3*z^6+2466*T^2*z^13 +
      4032*T^2*U * z^10+9504*T^2*U^2*z^7+1908*T^3*z^11 +
      4464*T^3*U * z^8+872*T^4*z^9+10098*x0*z^16 +
      1512*x0*U * z^13+4320*x0*U^2*z^10+17280*x0*U^3*z^7 +
      19488*x0*T*z^14+18240*x0*T*U*z^11+37632*x0*T*U^2*z^8 +
      17448*x0*T^2*z^12+28896*x0*T^2*U * z^9+8544*x0*T^3*z^10 +
      38664*x0^2*z^15+24192*x0^2*U * z^12+38016*x0^2*U^2*z^9 +
      58608*x0^2*T*z^13+65088*x0^2*T*U*z^10+33984*x0^2*T^2*z^11 +
      69984*x0^3*z^14+51840*x0^3*U * z^11+65664*x0^3*T * z^12 +
      51840*x0^4*z^13) * hT2
/-- Dual 3-isogeny composition `φ̂ (φ P) = 3 • P` for EVERY `P : E.Point`. -/
theorem dualVelu3Hom_comp_velu3Hom (a b x0 : F) (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0)
    (hd : swDisc a b ≠ 0) (hpsi : psi3Val a b x0 = 0) (P : (swCurve a b).Point) :
    dualVelu3Hom a b x0 h2 h3 hd hpsi (velu3Hom a b x0 h2 h3 hd hpsi P) = 3 • P := by
  have h9 := ne9 h3; have h27 := ne27 h3
  cases P with
  | zero => change dualVelu3Hom a b x0 h2 h3 hd hpsi (velu3Hom a b x0 h2 h3 hd hpsi 0) = 3 • 0; simp
  | some x y h =>
    have heq : y^2 = x^3 + a * x + b := (sw_eq a b x y).mp h.left
    by_cases hx : x = x0
    · have hy0 : y ≠ 0 := fun h0 => velu_rhs_ne0 h2 hd hpsi (by rw [← hx, ← heq, h0]; ring)
      have hphi0 : velu3Hom a b x0 h2 h3 hd hpsi (Point.some x y h) = 0 :=
        vFun_eq0 h h2 hd hpsi hx
      rw [hphi0, map_zero]; exact (nsmul3_eq0 h h2 hy0 (hx ▸ hpsi)).symm
    · have hz : x - x0 ≠ 0 := sub_ne_zero.mpr hx
      have hphi_ne : velu3Hom a b x0 h2 h3 hd hpsi (Point.some x y h) =
          Point.some (vX a b x0 x) (vY a b x0 x y)
            (sw_ns h2 (velu_disc_ne0 h2 hd hpsi) (velu_on_curve hpsi heq hz)) :=
        vFun_ne h h2 hd hpsi hx
      have hsub_x0p := vX_sub_dual_x0 (a := a) (b := b) h3 hpsi hz
      by_cases hpsix : psi3Val a b x = 0
      · have hy0 : y ≠ 0 := fun h0 => velu_rhs_ne0 h2 hd hpsix (by rw [← heq, h0]; ring)
        have hXeq : vX a b x0 x = -3*x0 := by
          have : vX a b x0 x - (-3*x0) = 0 := by rw [hsub_x0p, hpsix, zero_div]
          linear_combination this
        rw [hphi_ne]
        set hns' := sw_ns h2 (velu_disc_ne0 h2 hd hpsi) (velu_on_curve hpsi heq hz)
        have hvelu0 : velu3Hom (vA' a x0) (vB' a b x0) (-3*x0) h2 h3
            (velu_disc_ne0 h2 hd hpsi) (dual_psi3 a b x0 hpsi)
            (Point.some (vX a b x0 x) (vY a b x0 x y) hns') = 0 :=
          vFun_eq0 hns' h2 (velu_disc_ne0 h2 hd hpsi) (dual_psi3 a b x0 hpsi) hXeq
        simp only [dualVelu3Hom, AddMonoidHom.comp_apply]
        rw [hvelu0, map_zero, map_zero]; exact (nsmul3_eq0 h h2 hy0 hpsix).symm
      · have hXne : vX a b x0 x ≠ -3*x0 := fun hXeq =>
          hpsix ((div_eq_zero_iff.mp (by rw [← hsub_x0p, hXeq, sub_self])).resolve_right
            (mul_ne_zero h3 (pow_ne_zero 3 hz)))
        rw [hphi_ne]; obtain ⟨hres, hdual⟩ := dVelu3_ne _ h2 h3 hd hpsi hXne; rw [hdual]
        set z := x - x0; set T := 3*x0^2 + a; set U := x0^3 + a * x0 + b
        set fz := z^3 + 3*x0*z^2 + T * z + U
        set P3 := z^4 + 4*x0*z^3 + 2*T * z^2 + 4*U * z
        set S := 3*z^2 + 6*x0*z + T
        have hx_eq : x = z + x0 := by ring
        have ha : a = T - 3*x0^2 := by ring
        have hb : b = U + 2*x0^3 - T * x0 := by linear_combination -x0*ha
        have h6a : 6*x0^2 + 2*a = 2*T := by rw [ha]; ring
        have hT2 : T^2 - 12*x0*U = 0 := sub_eq_zero.mpr (psi3_eq_T_sq a b x0 hpsi)
        have hpsi_P3 : psi3Val a b x = 3*P3 := by
          unfold psi3Val; rw [hx_eq, ha, hb]; dsimp only [P3]; linear_combination -hT2
        have hP3_ne : P3 ≠ 0 := fun h0 => hpsix (by rw [hpsi_P3, h0, mul_zero])
        have hzp_eq : vX a b x0 x - (-3*x0) = P3 / z^3 := by
          rw [hsub_x0p, hpsi_P3]; field_simp [h3, hz]
        have hy2_fz : y^2 = fz := by rw [heq, hx_eq, ha, hb]; dsimp only [fz]; ring
        set tp := vT (vA' a x0) (-3*x0)
        set up := vU (vA' a x0) (vB' a b x0) (-3*x0)
        have htp_eq : tp = 54*x0^2 + 2*(-9*T - 3*x0^2) := by
          dsimp only [tp]; unfold vT vA' vT; rw [ha]; ring
        have hup_eq : up = 4*((-3*x0)^3 + (-9*T - 3*x0^2) * (-3*x0) +
            (-27*U + 2*x0^3 - 15*x0*T)) := by
          dsimp only [up]; unfold vU vA' vB' vW vU vT; rw [ha, hb]; ring
        have hX_eq : vX a b x0 x = (z^3 + x0*z^2 + 2*T * z + 4*U) / z^2 := by
          unfold vX vT vU; change x + (6*x0^2 + 2*a) / z + 4*U / z^2 = _
          rw [h6a, hx_eq]; field_simp [hz]
        have hY_eq : vY a b x0 x y = y * (z^3 - 2*T * z - 8*U) / z^3 := by
          unfold vY vT vU; change y * (1-(6*x0^2+2*a) / z^2-2*(4*U) / z^3) = _
          rw [h6a]; field_simp [hz]; ring
        have hxhat_eq : vX (vA' a x0) (vB' a b x0) (-3*x0) (vX a b x0 x) / 9 =
            (P3^2*(z^3+x0*z^2+2*T*z+4*U)+tp*z^5*P3+up*z^8) /
              (9*z^2*P3^2) := by
          unfold vX; change (vX a b x0 x + tp / (vX a b x0 x - (-3*x0)) +
            up / (vX a b x0 x - (-3*x0))^2) / 9 = _
          rw [hzp_eq, hX_eq]; field_simp [h9, hz, hP3_ne]
        by_cases hy : y = 0
        · have hyn : y = (swCurve a b).negY x y := by rw [sw_negY, hy, neg_zero]
          have h2P0 : 2 • (Point.some x y h : (swCurve a b).Point) = 0 := by
            rw [two_nsmul]; exact Point.add_of_Y_eq rfl hyn
          have h3P : 3 • (Point.some x y h : (swCurve a b).Point) = Point.some x y h := by
            calc 3 • (Point.some x y h : (swCurve a b).Point) = (2 + 1) • Point.some x y h := rfl
              _ = 2 • Point.some x y h + 1 • Point.some x y h := add_nsmul _ 2 1
              _ = Point.some x y h := by rw [h2P0, one_nsmul, zero_add]
          rw [h3P]; have hfz0 : fz = 0 := by rw [← hy2_fz, hy]; ring
          refine pt_ext ?_ (by rw [hY_eq, hy, zero_mul, zero_div]; unfold vY; simp)
          rw [hxhat_eq, hx_eq, div_eq_iff (mul_ne_zero (mul_ne_zero h9 (pow_ne_zero 2 hz)) (pow_ne_zero 2 hP3_ne)), htp_eq, hup_eq]
          dsimp only [P3, fz] at hfz0 ⊢
          linear_combination (-36*z^7-8*T * z^5-48*x0*z^6) * hT2 +
            (-8*z^8-160*U * z^5+64*U^2*z^2-40*T * z^6 +
              32*T*U*z^3+16*T^2*z^4-48*x0*z^7-192*x0*U*z^4)*hfz0
        · have h2y : 2*y ≠ 0 := mul_ne_zero h2 hy
          have hfz_ne : fz ≠ 0 := by rw [← hy2_fz]; exact pow_ne_zero 2 hy
          have h4fz : 4*fz ≠ 0 := mul_ne_zero (ne4 h2) hfz_ne
          have h6fzP3 : 6*fz * P3 ≠ 0 := mul_ne_zero (mul_ne_zero (ne6 h2 h3) hfz_ne) hP3_ne
          have h8fz2 : 8*fz^2 ≠ 0 := mul_ne_zero (ne8 h2) (pow_ne_zero 2 hfz_ne)
          have h36 : 36*fz * P3^2 ≠ 0 := mul_ne_zero (mul_ne_zero (ne36 h2 h3) hfz_ne) (pow_ne_zero 2 hP3_ne)
          have h216 : 216*fz^2*P3^3 ≠ 0 :=
            mul_ne_zero (mul_ne_zero (ne216 h2 h3) (pow_ne_zero 2 hfz_ne)) (pow_ne_zero 3 hP3_ne)
          have hyn : y ≠ (swCurve a b).negY x y := by
            rw [sw_negY]; intro hc; exact h2y (by linear_combination hc)
          have h2P : 2 • (Point.some x y h : (swCurve a b).Point) =
              Point.some ((swCurve a b).addX x x ((swCurve a b).slope x x y y))
                ((swCurve a b).addY x x y ((swCurve a b).slope x x y y))
                (Affine.nonsingular_add h h (fun hc => hyn hc.2)) := by
            rw [two_nsmul]; exact Point.add_of_Y_ne hyn
          set s2 := (swCurve a b).slope x x y y
          set x2 := (swCurve a b).addX x x s2; set y2 := (swCurve a b).addY x x y s2
          have hs2_eq : s2 = S / (2*y) := by
            dsimp only [s2]; rw [sw_slope_self h2 hy, hx_eq, ha]; dsimp only [S]; ring
          have hx2_sub : x2 - x = -3*P3 / (4*fz) := by
            dsimp only [x2]; simp only [Affine.addX, swCurve, zero_mul, sub_zero, add_zero]
            rw [hs2_eq, div_pow, show (2*y)^2 = 4*fz by rw [← hy2_fz]; ring]
            field_simp [ne4 h2, hfz_ne]; rw [hx_eq]; dsimp only [S, fz, P3]; linear_combination hT2
          have hx2_ne : x2 ≠ x := fun h0 => hP3_ne ((mul_eq_zero.mp
            ((div_eq_zero_iff.mp (by rw [← hx2_sub, h0, sub_self])).resolve_right h4fz)).resolve_left
              (neg_ne_zero.mpr h3))
          have h3P_eq : 3 • (Point.some x y h : (swCurve a b).Point) =
              Point.some ((swCurve a b).addX x2 x ((swCurve a b).slope x2 x y2 y))
                ((swCurve a b).addY x2 x y2 ((swCurve a b).slope x2 x y2 y))
                (Affine.nonsingular_add (Affine.nonsingular_add h h (fun hc => hyn hc.2)) h
                  (fun hc => hx2_ne hc.1)) := by
            calc 3 • (Point.some x y h : (swCurve a b).Point) = (2 + 1) • Point.some x y h := rfl
              _ = 2 • Point.some x y h + 1 • Point.some x y h := add_nsmul _ 2 1
              _ = 2 • Point.some x y h + Point.some x y h := by rw [one_nsmul]
              _ = _ := by rw [h2P]; exact Point.add_of_X_ne hx2_ne
          rw [h3P_eq]
          set Nlam := 16*fz^2 - 3*S * P3
          have hs2_y : s2 = y * S / (2*fz) := by
            rw [hs2_eq, div_eq_div_iff h2y (mul_ne_zero h2 hfz_ne)]; linear_combination (-2*S) * hy2_fz
          have hy2_eq : y2 = y * (-1 + 3*S * P3 / (8*fz^2)) := by
            dsimp only [y2]; simp only [Affine.addY, Affine.negAddY, sw_negY]
            change -(s2*(x2 - x) + y) = _; rw [hs2_y, hx2_sub]
            field_simp [h2, ne4 h2, ne8 h2, hfz_ne]; ring
          have hlam_eq : (swCurve a b).slope x2 x y2 y = y * Nlam / (6*fz * P3) := by
            rw [sw_slope_ne hx2_ne, hy2_eq, hx2_sub]
            field_simp [h2, h3, ne4 h2, ne6 h2 h3, ne8 h2, hfz_ne, hP3_ne]
            dsimp only [Nlam]; ring
          set x3s := Nlam^2 - 72*fz * (z + x0) * P3^2 + 27*P3^3
          have hx3_eq : (swCurve a b).addX x2 x ((swCurve a b).slope x2 x y2 y) = x3s / (36*fz * P3^2) := by
            rw [hlam_eq]; simp only [Affine.addX, swCurve]
            have hx2_val : x2 = (z + x0) - 3*P3 / (4*fz) := by rw [← hx_eq]; linear_combination hx2_sub
            rw [hx2_val, hx_eq, div_pow, mul_pow, hy2_fz]
            field_simp [ne4 h2, ne6 h2 h3, ne36 h2 h3, hfz_ne, hP3_ne]; dsimp only [x3s]; ring
          have hy3_eq : (swCurve a b).addY x2 x y2 ((swCurve a b).slope x2 x y2 y) =
              y*(Nlam*(36*fz*(z+x0)*P3^2-x3s)-216*fz^2*P3^3) /
                (216*fz^2*P3^3) := by
            have hline_x : (swCurve a b).slope x2 x y2 y * (x2 - x) = y2 - y := by
              rw [sw_slope_ne hx2_ne]; exact div_mul_cancel₀ _ (sub_ne_zero.mpr hx2_ne)
            have hay_x : (swCurve a b).addY x2 x y2 ((swCurve a b).slope x2 x y2 y) =
                (swCurve a b).slope x2 x y2 y * (x - (swCurve a b).addX x2 x ((swCurve a b).slope x2 x y2 y)) - y := by
              simp only [Affine.addY, Affine.negAddY, sw_negY]; linear_combination hline_x
            rw [hay_x, hx3_eq, hlam_eq, hx_eq]
            exact hy3_alg (ne6 h2 h3) (ne36 h2 h3) (ne216 h2 h3) hfz_ne hP3_ne
          refine pt_ext ?_ ?_
          · rw [hxhat_eq, hx3_eq, htp_eq, hup_eq]
            exact dual_comp_x_div h9 hz hP3_ne h36 (dual_comp_x_poly x0 T U z hT2)
          · rw [hy3_eq]
            have hyhat_eq : vY (vA' a x0) (vB' a b x0) (-3*x0)
                (vX a b x0 x) (vY a b x0 x y) / 27 =
                y*((z^3-2*T*z-8*U)*(P3^3-tp*z^6*P3-2*up*z^9)) / (27*z^3*P3^3) := by
              unfold vY
              change (vY a b x0 x y*(1-tp/(vX a b x0 x-(-3*x0))^2-2*up/(vX a b x0 x-(-3*x0))^3))/27 = _
              rw [hY_eq, hzp_eq]; field_simp [h27, hz, hP3_ne]
            rw [hyhat_eq, htp_eq, hup_eq]
            exact dual_comp_y_div h27 hz hP3_ne h216 (dual_comp_y_poly x0 T U z hT2)
theorem velu3Hom_comp_dualVelu3Hom (a b x0 : F) (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0)
    (hd : swDisc a b ≠ 0) (hpsi : psi3Val a b x0 = 0)
    (P' : (swCurve (vA' a x0) (vB' a b x0)).Point) :
    velu3Hom a b x0 h2 h3 hd hpsi (dualVelu3Hom a b x0 h2 h3 hd hpsi P') = 3 • P' := by
  have h9 := ne9 h3; have h27 := ne27 h3
  let a' := vA' a x0; let b' := vB' a b x0
  have hd' : swDisc a' b' ≠ 0 := velu_disc_ne0 h2 hd hpsi
  have hpsi' : psi3Val a' b' (-3*x0) = 0 := dual_psi3 a b x0 hpsi
  rw [← dualVelu3Hom_comp_velu3Hom a' b' (-3*x0) h2 h3 hd' hpsi' P']
  set R := velu3Hom a' b' (-3*x0) h2 h3 hd' hpsi' P'
  have ha'' := dual_a'' a x0; have hb'' := dual_b'' a b x0
  have hneg3 : -3*(-3*x0) = 9*x0 := by ring
  have hd'' := velu_disc_ne0 h2 hd' hpsi'
  have hpsi'' := dual_psi3 a' b' (-3*x0) hpsi'
  change velu3Hom a b x0 h2 h3 hd hpsi (rescaleHom a b h2 h3 hd (dCast a b x0 R)) =
    rescaleHom a' b' h2 h3 hd' (dCast a' b' (-3*x0)
      (velu3Hom (vA' a' (-3*x0)) (vB' a' b' (-3*x0)) (-3*(-3*x0)) h2 h3 hd'' hpsi'' R))
  cases R with
  | zero =>
    change velu3Hom a b x0 h2 h3 hd hpsi (rescaleHom a b h2 h3 hd (dCast a b x0 0)) =
      rescaleHom a' b' h2 h3 hd' (dCast a' b' (-3*x0) (velu3Hom _ _ _ _ _ _ _ 0))
    simp
  | some X Y hR =>
    simp only [velu3Hom_apply, rescaleHom_apply, dCast]
    rw [swCast_some]
    dsimp only [rFun]
    by_cases hX : X / 9 = x0
    · have hX9 : X = -3*(-3*x0) := by
        have := congrArg (· * 9) hX; field_simp [h9] at this; linear_combination this
      rw [vFun_eq0 _ h2 hd hpsi hX, vFun_eq0 _ h2 hd'' hpsi'' hX9, map_zero]
    · have hX9 : X ≠ -3*(-3*x0) := fun hc => hX (by rw [hc]; field_simp [h9]; ring)
      rw [vFun_ne _ h2 hd hpsi hX, vFun_ne _ h2 hd'' hpsi'' hX9, swCast_some]
      dsimp only [rFun]
      have hsub1 : X / 9 - x0 ≠ 0 := sub_ne_zero.mpr hX
      have hsub2 : X - 9*x0 ≠ 0 := by rw [← hneg3]; exact sub_ne_zero.mpr hX9
      exact pt_ext
        (by unfold vX vT vU; rw [ha'', hb'', hneg3]; field_simp [h9, hsub1, hsub2]; ring)
        (by unfold vY vT vU; rw [ha'', hb'', hneg3]; field_simp [h9, h27, hsub1, hsub2]; ring)

end RescalingAndDualIsogeny

end VeluThreeIsogeny
