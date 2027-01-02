import Mathlib.Tactic

/-!
# Tate 5-torsion Vélu 5-isogeny, `X_0(5)` Hauptmodul, and Fricke involution

Over an arbitrary field `K`, define the Tate normal form
`E_b : y^2 + (1-b)xy - by = x^3 - bx^2`.  We prove the four nontrivial
5-torsion points `(0,0)`, `(b,b^2)`, `(b,0)`, `(0,b)` lie on `E_b`, compute
the exact discriminants `Δ(E_b)=b^5(b^2-11b-1)` and
`Δ(E'_b)=b(b^2-11b-1)^5`, construct the explicit Vélu 5-isogeny from the
half-system `{(0,0),(b,b^2)}` and prove it maps every affine point with
`x ∉ {0,b}` to the codomain `E'_b`, and prove the `X_0(5)` Hauptmodul
`j`-invariant and Fricke involution `w_5(s)=125/s` identities.

All proofs are algebraic over `K`; no ECDLP security or complexity claim is
made.
-/

namespace ECDLP
namespace Tate5

noncomputable section

variable {K : Type*} [Field K]

/-- Main Tate 5-torsion polynomial `shape(b) = b^2 - 11b - 1`. -/
def shape (b : K) : K := b ^ 2 - 11 * b - 1

/-- Curve equation of `E_b : y^2 + (1-b)xy - by = x^3 - bx^2`. -/
def curveE (b x y : K) : Prop :=
  y ^ 2 + (1 - b) * x * y - b * y = x ^ 3 - b * x ^ 2

/-- Codomain `A_4 = -5v = -5b(b^2 + 2b - 1)`. -/
def A4 (b : K) : K := -5 * b * (b ^ 2 + 2 * b - 1)

/-- Codomain `A_6 = -b(b^4 + 10b^3 - 5b^2 + 15b - 1)`. -/
def A6 (b : K) : K :=
  -b * (b ^ 4 + 10 * b ^ 3 - 5 * b ^ 2 + 15 * b - 1)

/-- Curve equation of codomain `E'_b`. -/
def curveEp (b X Y : K) : Prop :=
  Y ^ 2 + (1 - b) * X * Y - b * Y =
    X ^ 3 - b * X ^ 2 + A4 b * X + A6 b

/-- Auxiliary Vélu function
`g_x(Q) = 3 x_Q^2 - 2 b x_Q - (1-b) y_Q`. -/
def gx (b qx qy : K) : K :=
  3 * qx ^ 2 - 2 * b * qx - (1 - b) * qy

/-- Auxiliary Vélu function
`g_y(Q) = -(2 y_Q + (1-b) x_Q - b)`. -/
def gy (b qx qy : K) : K :=
  -(2 * qy + (1 - b) * qx - b)

/-- `v_Q = 2 g_x(Q) - (1-b) g_y(Q)`. -/
def vQ (b qx qy : K) : K :=
  2 * gx b qx qy - (1 - b) * gy b qx qy

/-- `u_Q = g_y(Q)^2`. -/
def uQ (b qx qy : K) : K :=
  (gy b qx qy) ^ 2

/-- Half-system sum `v = v_Q(0,0) + v_Q(b,b^2)`. -/
def vSum (b : K) : K :=
  vQ b 0 0 + vQ b b (b ^ 2)

/-- Half-system sum `w = (u_Q + x_Q v_Q)` over `{(0,0),(b,b^2)}`. -/
def wSum (b : K) : K :=
  uQ b 0 0 + (uQ b b (b ^ 2) + b * vQ b b (b ^ 2))

/-- Simplified `v_Q` at `(0,0)`: `b(b-1)`. -/
def V1 (b : K) : K := b * (b - 1)

/-- Simplified `u_Q` at `(0,0)`: `b^2`. -/
def U1 (b : K) : K := b ^ 2

/-- Simplified `v_Q` at `(b,b^2)`: `b^2(b+1)`. -/
def V2 (b : K) : K := b ^ 2 * (b + 1)

/-- Simplified `u_Q` at `(b,b^2)`: `b^4`. -/
def U2 (b : K) : K := b ^ 4

/-- Explicit Vélu `x`-coordinate map from the half-system. -/
def phiXv (b x : K) : K :=
  x + vQ b 0 0 / x + uQ b 0 0 / x ^ 2 +
    vQ b b (b ^ 2) / (x - b) + uQ b b (b ^ 2) / (x - b) ^ 2

/-- Explicit Vélu `y`-coordinate map from the half-system. -/
def phiYv (b x y : K) : K :=
  y -
    (uQ b 0 0 * (2 * y + (1 - b) * x - b) / x ^ 3 +
      vQ b 0 0 * ((1 - b) * x + y) / x ^ 2 +
      ((1 - b) * uQ b 0 0 - gx b 0 0 * gy b 0 0) / x ^ 2) -
    (uQ b b (b ^ 2) * (2 * y + (1 - b) * x - b) / (x - b) ^ 3 +
      vQ b b (b ^ 2) * ((1 - b) * (x - b) + y - b ^ 2) / (x - b) ^ 2 +
      ((1 - b) * uQ b b (b ^ 2) -
          gx b b (b ^ 2) * gy b b (b ^ 2)) / (x - b) ^ 2)

/-- Simplified fraction form of `phiXv`. -/
def phiX (b x : K) : K :=
  x + V1 b / x + U1 b / x ^ 2 + V2 b / (x - b) + U2 b / (x - b) ^ 2

/-- Simplified fraction form of `phiYv`. -/
def phiY (b x y : K) : K :=
  y -
    (U1 b * (2 * y + (1 - b) * x - b) / x ^ 3 +
      V1 b * ((1 - b) * x + y) / x ^ 2 +
      (1 - b) * U1 b / x ^ 2) -
    (U2 b * (2 * y + (1 - b) * x - b) / (x - b) ^ 3 +
      V2 b * ((1 - b) * (x - b) + y - b ^ 2) / (x - b) ^ 2 +
      U2 b / (x - b) ^ 2)

/-- Numerator polynomial `Xn` of `phiX = Xn / D^2`, where `D = x(x-b)`. -/
def Xn (b x : K) : K :=
  b ^ 4 * x + b ^ 4 + b ^ 3 * x ^ 3 - 3 * b ^ 3 * x ^ 2 -
    3 * b ^ 3 * x + 3 * b ^ 2 * x ^ 3 + 3 * b ^ 2 * x ^ 2 -
    2 * b * x ^ 4 - b * x ^ 3 + x ^ 5

/-- Denominator polynomial `D = x(x-b)`. -/
def den (b x : K) : K := x * (x - b)

/-- First factor of the `y`-coefficient polynomial `S`. -/
def S1 (b x : K) : K :=
  -b ^ 2 + b * x ^ 2 + b * x + x ^ 3

/-- Second factor of the `y`-coefficient polynomial `S`. -/
def S2 (b x : K) : K :=
  -b ^ 3 * x - 2 * b ^ 3 + 5 * b ^ 2 * x - 4 * b * x ^ 2 + x ^ 3

/-- `y`-coefficient numerator `S = S1 S2` of `phiY = (S y + T)/D^3`. -/
def S (b x : K) : K := S1 b x * S2 b x

/-- Inner factor of the constant numerator `T` of `phiY`. -/
def Tinner (b x : K) : K :=
  -b ^ 5 * x ^ 2 - 2 * b ^ 5 * x - b ^ 5 + 4 * b ^ 4 * x ^ 3 +
    8 * b ^ 4 * x ^ 2 + 5 * b ^ 4 * x + b ^ 3 * x ^ 5 -
    4 * b ^ 3 * x ^ 4 - 13 * b ^ 3 * x ^ 3 - 10 * b ^ 3 * x ^ 2 +
    b ^ 2 * x ^ 5 + 10 * b ^ 2 * x ^ 4 + 10 * b ^ 2 * x ^ 3 -
    3 * b * x ^ 5 - 5 * b * x ^ 4 + x ^ 5

/-- Constant numerator `T = b * Tinner` of `phiY`. -/
def T (b x : K) : K := b * Tinner b x

/-- Linear-in-`y` numerator `Yn = S y + T` of `phiY`. -/
def Yn (b x y : K) : K := S b x * y + T b x

/-- `X_0(5)` Hauptmodul `s = (b^2 - 11b - 1)/b`. -/
def hauptmodul (b : K) : K := shape b / b

/-- Hauptmodul `j`-invariant `j_5(s) = (s^2 + 10s + 5)^3 / s`. -/
def j5 (s : K) : K := (s ^ 2 + 10 * s + 5) ^ 3 / s

/-- Codomain Fricke `j`-invariant
`(s^2 + 250s + 3125)^3 / s^5`. -/
def j5Codomain (s : K) : K :=
  (s ^ 2 + 250 * s + 3125) ^ 3 / s ^ 5

/-- Fricke involution `w_5(s) = 125/s`. -/
def w5 (s : K) : K := 125 / s

/-- General long-Weierstrass invariants. -/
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

/-- All four nontrivial 5-torsion points lie on `E_b`. -/
lemma kernel_points_on_curve (b : K) :
    curveE b 0 0 ∧ curveE b b (b ^ 2) ∧
      curveE b b 0 ∧ curveE b 0 b := by
  unfold curveE
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ring

lemma vQ_P1 (b : K) : vQ b 0 0 = V1 b := by
  unfold vQ gx gy V1
  ring

lemma uQ_P1 (b : K) : uQ b 0 0 = U1 b := by
  unfold uQ gy U1
  ring

lemma vQ_P2 (b : K) : vQ b b (b ^ 2) = V2 b := by
  unfold vQ gx gy V2
  ring

lemma uQ_P2 (b : K) : uQ b b (b ^ 2) = U2 b := by
  unfold uQ gy U2
  ring

lemma const_P1 (b : K) :
    (1 - b) * uQ b 0 0 - gx b 0 0 * gy b 0 0 = (1 - b) * U1 b := by
  unfold uQ gx gy U1
  ring

lemma const_P2 (b : K) :
    (1 - b) * uQ b b (b ^ 2) -
        gx b b (b ^ 2) * gy b b (b ^ 2) = U2 b := by
  unfold uQ gx gy U2
  ring

lemma vSum_eq (b : K) : vSum b = b * (b ^ 2 + 2 * b - 1) := by
  unfold vSum vQ gx gy
  ring

lemma wSum_eq (b : K) : wSum b = b ^ 2 * (2 * b ^ 2 + b + 1) := by
  unfold wSum uQ vQ gx gy
  ring

lemma A4_eq_vSum (b : K) : A4 b = -5 * vSum b := by
  rw [vSum_eq]
  unfold A4
  ring

lemma A6_eq_wSum (b : K) :
    A6 b = -((1 - b) ^ 2 - 4 * b) * vSum b - 7 * wSum b := by
  rw [vSum_eq, wSum_eq]
  unfold A6
  ring

lemma phiXv_eq_phiX (b x : K) : phiXv b x = phiX b x := by
  unfold phiXv phiX
  rw [vQ_P1, uQ_P1, vQ_P2, uQ_P2]

lemma phiYv_eq_phiY (b x y : K) : phiYv b x y = phiY b x y := by
  unfold phiYv phiY
  rw [const_P1, const_P2, vQ_P1, uQ_P1, vQ_P2, uQ_P2]

/-- Fraction identity `phiX = Xn / D^2`. -/
lemma phiX_eq {b x : K} (hx : x ≠ 0) (hxb : x ≠ b) :
    phiX b x = Xn b x / den b x ^ 2 := by
  unfold phiX Xn den V1 U1 V2 U2
  have hxb' : x - b ≠ 0 := sub_ne_zero.mpr hxb
  field_simp [hx, hxb']
  ring

/-- Fraction identity `phiY = (S y + T) / D^3`. -/
lemma phiY_eq {b x y : K} (hx : x ≠ 0) (hxb : x ≠ b) :
    phiY b x y = Yn b x y / den b x ^ 3 := by
  unfold phiY Yn T S S1 S2 Tinner den V1 U1 V2 U2
  have hxb' : x - b ≠ 0 := sub_ne_zero.mpr hxb
  field_simp [hx, hxb']
  ring

lemma coeff_y (b x : K) :
    2 * T b x + (1 - b) * den b x * Xn b x - b * den b x ^ 3 =
      S b x * ((1 - b) * x - b) := by
  unfold S S1 S2 T Tinner Xn den
  ring

lemma const_part (b x : K) :
    T b x ^ 2 + (1 - b) * den b x * Xn b x * T b x -
        b * den b x ^ 3 * T b x -
        Xn b x ^ 3 - (-b) * den b x ^ 2 * Xn b x ^ 2 -
        A4 b * den b x ^ 4 * Xn b x - A6 b * den b x ^ 6 =
      S b x ^ 2 * (-x ^ 3 + b * x ^ 2) := by
  unfold S S1 S2 T Tinner Xn den A4 A6
  ring

lemma velu_factor (b x y : K) :
    Yn b x y ^ 2 + (1 - b) * den b x * Xn b x * Yn b x y +
        (-b) * den b x ^ 3 * Yn b x y -
        Xn b x ^ 3 - (-b) * den b x ^ 2 * Xn b x ^ 2 -
        A4 b * den b x ^ 4 * Xn b x - A6 b * den b x ^ 6 =
      S b x ^ 2 * (y ^ 2 + (1 - b) * x * y - b * y -
        x ^ 3 + b * x ^ 2) := by
  have hA := coeff_y b x
  have hB := const_part b x
  unfold Yn
  linear_combination hB + S b x * y * hA

/-- Explicit Vélu map sends every affine point with `x ∉ {0,b}` to
`E'_b`. -/
theorem phi_maps_to_codomain {b x y : K}
    (hb : b ≠ 0) (hx : x ≠ 0) (hxb : x ≠ b) (hpt : curveE b x y) :
    curveEp b (phiXv b x) (phiYv b x y) := by
  have _ := hb
  rw [phiXv_eq_phiX, phiYv_eq_phiY]
  have hxb' : x - b ≠ 0 := sub_ne_zero.mpr hxb
  have hden : den b x ≠ 0 := by
    unfold den
    exact mul_ne_zero hx hxb'
  rw [phiX_eq hx hxb, phiY_eq hx hxb]
  unfold curveEp at *
  unfold curveE at hpt
  have hfE : y ^ 2 + (1 - b) * x * y - b * y - x ^ 3 +
      b * x ^ 2 = 0 := by
    linear_combination hpt
  have hN :
      Yn b x y ^ 2 + (1 - b) * den b x * Xn b x * Yn b x y +
          (-b) * den b x ^ 3 * Yn b x y -
          Xn b x ^ 3 - (-b) * den b x ^ 2 * Xn b x ^ 2 -
          A4 b * den b x ^ 4 * Xn b x - A6 b * den b x ^ 6 = 0 := by
    rw [velu_factor, hfE, mul_zero]
  field_simp [hden]
  linear_combination hN

lemma disc_E_eq (b : K) :
    wDisc (a1E b) (a2E b) (a3E b) 0 0 = b ^ 5 * shape b := by
  unfold wDisc wB2 wB4 wB6 wB8 a1E a2E a3E shape
  ring

lemma disc_Ep_eq (b : K) :
    wDisc (a1E b) (a2E b) (a3E b) (A4 b) (A6 b) =
      b * shape b ^ 5 := by
  unfold wDisc wB2 wB4 wB6 wB8 a1E a2E a3E shape A4 A6
  ring

lemma disc_E_ne_zero {b : K} (hb : b ≠ 0) (hshape : shape b ≠ 0) :
    wDisc (a1E b) (a2E b) (a3E b) 0 0 ≠ 0 := by
  rw [disc_E_eq]
  exact mul_ne_zero (pow_ne_zero 5 hb) hshape

lemma disc_Ep_ne_zero {b : K} (hb : b ≠ 0) (hshape : shape b ≠ 0) :
    wDisc (a1E b) (a2E b) (a3E b) (A4 b) (A6 b) ≠ 0 := by
  rw [disc_Ep_eq]
  exact mul_ne_zero hb (pow_ne_zero 5 hshape)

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

lemma hauptmodul_ne_zero {b : K} (hb : b ≠ 0) (hshape : shape b ≠ 0) :
    hauptmodul b ≠ 0 := by
  unfold hauptmodul
  exact div_ne_zero hshape hb

lemma jE_hauptmodul {b : K} (hb : b ≠ 0) (hshape : shape b ≠ 0) :
    wJ (a1E b) (a2E b) (a3E b) 0 0 = j5 (hauptmodul b) := by
  rw [wJ, c4_E_eq, disc_E_eq]
  unfold j5 hauptmodul
  field_simp [hb, hshape]
  unfold shape
  ring

lemma w5_involution {s : K} (h125 : (125 : K) ≠ 0) (hs : s ≠ 0) :
    w5 (w5 s) = s := by
  unfold w5
  field_simp [h125, hs]

lemma j5_w5_eq {s : K} (h125 : (125 : K) ≠ 0) (hs : s ≠ 0) :
    j5 (w5 s) = j5Codomain s := by
  unfold j5 j5Codomain w5
  field_simp [h125, hs]
  ring

/-- Codomain Fricke formula in denominator-cleared Hauptmodul form,
valid in every characteristic (including characteristic 5). -/
lemma jEp_hauptmodul_codomain {b : K} (hb : b ≠ 0) (hshape : shape b ≠ 0) :
    wJ (a1E b) (a2E b) (a3E b) (A4 b) (A6 b) =
      j5Codomain (hauptmodul b) := by
  rw [wJ, c4_Ep_eq, disc_Ep_eq]
  unfold j5Codomain hauptmodul
  field_simp [hb, hshape]
  unfold shape
  ring

lemma jEp_hauptmodul_w5 {b : K} (hb : b ≠ 0) (hshape : shape b ≠ 0)
    (h125 : (125 : K) ≠ 0) :
    wJ (a1E b) (a2E b) (a3E b) (A4 b) (A6 b) =
      j5 (w5 (hauptmodul b)) := by
  rw [wJ, c4_Ep_eq, disc_Ep_eq]
  unfold j5 w5 hauptmodul
  field_simp [hb, hshape, h125]
  unfold shape
  ring

lemma jEp_hauptmodul {b : K} (hb : b ≠ 0) (hshape : shape b ≠ 0)
    (h125 : (125 : K) ≠ 0) :
    wJ (a1E b) (a2E b) (a3E b) (A4 b) (A6 b) =
      j5Codomain (hauptmodul b) := by
  rw [jEp_hauptmodul_w5 hb hshape h125]
  exact j5_w5_eq h125 (hauptmodul_ne_zero hb hshape)

lemma fricke_identities {b : K} (hb : b ≠ 0) (hshape : shape b ≠ 0)
    (h125 : (125 : K) ≠ 0) :
    w5 (w5 (hauptmodul b)) = hauptmodul b ∧
      wJ (a1E b) (a2E b) (a3E b) 0 0 = j5 (hauptmodul b) ∧
      wJ (a1E b) (a2E b) (a3E b) (A4 b) (A6 b) =
        j5Codomain (hauptmodul b) :=
  ⟨w5_involution h125 (hauptmodul_ne_zero hb hshape),
    jE_hauptmodul hb hshape, jEp_hauptmodul hb hshape h125⟩

end

end Tate5
end ECDLP
