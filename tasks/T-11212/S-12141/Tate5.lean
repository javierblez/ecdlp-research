import Mathlib.Tactic

namespace ECDLP
namespace Tate5

noncomputable section

variable {K : Type*} [Field K]

/-- Tate normal form curve `E_b : y^2 + (1-b)xy - by = x^3 - b x^2`. -/
def curveE (b x y : K) : Prop :=
  y ^ 2 + (1 - b) * x * y - b * y = x ^ 3 - b * x ^ 2

/-- Level-5 codomain coefficients `A_4, A_6`. -/
def A4 (b : K) : K := -5 * b ^ 3 - 10 * b ^ 2 + 5 * b
def A6 (b : K) : K :=
  -b ^ 5 - 10 * b ^ 4 + 5 * b ^ 3 - 15 * b ^ 2 + b

/-- Codomain curve `E'_b : Y^2 + (1-b)XY - bY = X^3 - bX^2 + A4 X + A6`. -/
def curveEp (b X Y : K) : Prop :=
  Y ^ 2 + (1 - b) * X * Y - b * Y =
    X ^ 3 - b * X ^ 2 + A4 b * X + A6 b

/-- Velu half-kernel parameters. -/
def v1 (b : K) : K := -b * (1 - b)
def u1 (b : K) : K := b ^ 2
def v2 (b : K) : K := b ^ 3 + b ^ 2
def u2 (b : K) : K := b ^ 4

/-- Explicit affine Velu 5-isogeny x-coordinate. -/
def phiX (b x : K) : K :=
  x + v1 b / x + u1 b / x ^ 2 + v2 b / (x - b) + u2 b / (x - b) ^ 2

/-- Explicit affine Velu 5-isogeny y-coordinate. -/
def phiY (b x y : K) : K :=
  y - (u1 b * (2 * y + (1 - b) * x - b) / x ^ 3 +
       v1 b * ((1 - b) * x + y) / x ^ 2 +
       (1 - b) * u1 b / x ^ 2) -
    (u2 b * (2 * y + (1 - b) * x - b) / (x - b) ^ 3 +
     v2 b * ((1 - b) * (x - b) + y - b ^ 2) / (x - b) ^ 2 +
     ((1 - b) * u2 b + b ^ 5) / (x - b) ^ 2)

/-- `X_0(5)` Hauptmodul `s = (b^2 - 11b - 1)/b`. -/
def hauptmodul (b : K) : K := (b ^ 2 - 11 * b - 1) / b

/-- Rational `j`-invariant of `E_b` in Hauptmodul coordinates. -/
def jE_s (s : K) : K := (s ^ 2 + 10 * s + 5) ^ 3 / s

/-- Rational `j`-invariant of `E'_b` in Hauptmodul coordinates. -/
def jEp_s (s : K) : K :=
  (s ^ 2 + 250 * s + 3125) ^ 3 / s ^ 5

/-- Fricke involution `w_5(s) = 125/s`. -/
def w5 (s : K) : K := 125 / s

/-- General short/long Weierstrass invariants. -/
def wB2 (a1 a2 : K) : K := a1 ^ 2 + 4 * a2
def wB4 (a1 _a2 a3 a4 : K) : K := 2 * a4 + a1 * a3
def wB6 (a3 a6 : K) : K := a3 ^ 2 + 4 * a6
def wB8 (a1 a2 a3 a4 a6 : K) : K :=
  a1 ^ 2 * a6 + 4 * a2 * a6 - a1 * a3 * a4 + a2 * a3 ^ 2 - a4 ^ 2
def wC4 (a1 a2 a3 a4 : K) : K := wB2 a1 a2 ^ 2 - 24 * wB4 a1 a2 a3 a4
def wDisc (a1 a2 a3 a4 a6 : K) : K :=
  -(wB2 a1 a2) ^ 2 * wB8 a1 a2 a3 a4 a6 -
    8 * (wB4 a1 a2 a3 a4) ^ 3 -
    27 * (wB6 a3 a6) ^ 2 +
    9 * (wB2 a1 a2) * (wB4 a1 a2 a3 a4) * (wB6 a3 a6)
def wJ (a1 a2 a3 a4 a6 : K) : K :=
  (wC4 a1 a2 a3 a4) ^ 3 / wDisc a1 a2 a3 a4 a6

/-- Coefficients of `E_b`. -/
def a1E (b : K) : K := 1 - b
def a2E (b : K) : K := -b
def a3E (b : K) : K := -b

lemma disc_E_eq (b : K) :
    wDisc (a1E b) (a2E b) (a3E b) 0 0 =
      b ^ 5 * (b ^ 2 - 11 * b - 1) := by
  unfold wDisc wB2 wB4 wB6 wB8 a1E a2E a3E
  ring

lemma disc_Ep_eq (b : K) :
    wDisc (a1E b) (a2E b) (a3E b) (A4 b) (A6 b) =
      b * (b ^ 2 - 11 * b - 1) ^ 5 := by
  unfold wDisc wB2 wB4 wB6 wB8 a1E a2E a3E A4 A6
  ring

lemma disc_E_ne_zero {b : K} (hb : b ≠ 0)
    (hdisc : b ^ 2 - 11 * b - 1 ≠ 0) :
    wDisc (a1E b) (a2E b) (a3E b) 0 0 ≠ 0 := by
  rw [disc_E_eq]
  exact mul_ne_zero (pow_ne_zero 5 hb) hdisc

lemma disc_Ep_ne_zero {b : K} (hb : b ≠ 0)
    (hdisc : b ^ 2 - 11 * b - 1 ≠ 0) :
    wDisc (a1E b) (a2E b) (a3E b) (A4 b) (A6 b) ≠ 0 := by
  rw [disc_Ep_eq]
  exact mul_ne_zero hb (pow_ne_zero 5 hdisc)

lemma four_torsion_points_on_curve (b : K) :
    curveE b 0 0 ∧ curveE b b (b ^ 2) ∧
      curveE b b 0 ∧ curveE b 0 b := by
  unfold curveE
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

lemma phi_maps_to_codomain {b x y : K} (hx : x ≠ 0) (hxb : x ≠ b)
    (hpt : curveE b x y) :
    curveEp b (phiX b x) (phiY b x y) := by
  unfold curveEp curveE phiX phiY v1 u1 v2 u2 A4 A6 at *
  have hxb' : x - b ≠ 0 := sub_ne_zero.mpr hxb
  field_simp [hx, hxb']
  ring_nf
  have hy2 : y ^ 2 =
      x ^ 3 - b * x ^ 2 - (1 - b) * x * y + b * y := by
    linear_combination hpt
  rw [hy2]
  ring

lemma hauptmodul_ne_zero {b : K} (hb : b ≠ 0)
    (hdisc : b ^ 2 - 11 * b - 1 ≠ 0) :
    hauptmodul b ≠ 0 := by
  unfold hauptmodul
  exact div_ne_zero hdisc hb

lemma c4_E_eq (b : K) :
    wC4 (a1E b) (a2E b) (a3E b) 0 =
      b ^ 4 - 12 * b ^ 3 + 14 * b ^ 2 + 12 * b + 1 := by
  unfold wC4 wB2 wB4 a1E a2E a3E
  ring

lemma c4_Ep_eq (b : K) :
    wC4 (a1E b) (a2E b) (a3E b) (A4 b) =
      b ^ 4 + 228 * b ^ 3 + 494 * b ^ 2 - 228 * b + 1 := by
  unfold wC4 wB2 wB4 a1E a2E a3E A4
  ring

lemma jE_hauptmodul {b : K} (hb : b ≠ 0)
    (hdisc : b ^ 2 - 11 * b - 1 ≠ 0) :
    wJ (a1E b) (a2E b) (a3E b) 0 0 =
      jE_s (hauptmodul b) := by
  have _ := hdisc
  rw [wJ, c4_E_eq, disc_E_eq]
  unfold jE_s hauptmodul
  field_simp [hb]
  ring

lemma jEp_hauptmodul {b : K} (hb : b ≠ 0)
    (hdisc : b ^ 2 - 11 * b - 1 ≠ 0) :
    wJ (a1E b) (a2E b) (a3E b) (A4 b) (A6 b) =
      jEp_s (hauptmodul b) := by
  have _ := hdisc
  rw [wJ, c4_Ep_eq, disc_Ep_eq]
  unfold jEp_s hauptmodul
  field_simp [hb]
  ring

lemma w5_involution {s : K} (h125 : (125 : K) ≠ 0) (hs : s ≠ 0) :
    w5 (w5 s) = s := by
  unfold w5
  field_simp [hs, h125]

lemma jE_w5_eq_jEp_s {s : K} (h125 : (125 : K) ≠ 0) (hs : s ≠ 0) :
    jE_s (w5 s) = jEp_s s := by
  unfold jE_s jEp_s w5
  field_simp [hs, h125]
  ring

lemma jEp_w5_eq_jE_s {s : K} (h125 : (125 : K) ≠ 0) (hs : s ≠ 0) :
    jEp_s (w5 s) = jE_s s := by
  unfold jE_s jEp_s w5
  field_simp [hs, h125]
  ring

lemma fricke_identities {s : K} (h125 : (125 : K) ≠ 0) (hs : s ≠ 0) :
    w5 (w5 s) = s ∧
      jE_s (w5 s) = jEp_s s ∧
      jEp_s (w5 s) = jE_s s :=
  ⟨w5_involution h125 hs, jE_w5_eq_jEp_s h125 hs,
    jEp_w5_eq_jE_s h125 hs⟩

end
end Tate5
end ECDLP
