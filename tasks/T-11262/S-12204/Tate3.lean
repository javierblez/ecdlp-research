import Mathlib.Tactic

/-!
# Tate 3-torsion Vélu 3-isogeny, `X_0(3)` Hauptmodul, and Fricke involution

Over an arbitrary field `K`, define the Tate normal form
`E_c : y^2 + xy + cy = x^3` (`c ≠ 0`, `1 - 27c ≠ 0`).  We prove:
the 3-torsion kernel points `(0,0)` and `(0,-c)` lie on `E_c` and are
negatives; exact discriminants `Δ(E_c)=c^3(1-27c)` and
`Δ(E'_c)=c(1-27c)^3`; `c4` invariants `1-24c` and `1+216c`; the explicit
Vélu map `phiX(x)=x+c/x+c^2/x^2`,
`phiY(x,y)=y-c^2(2y+x+c)/x^3-c(x+y+c)/x^2` maps every point with `x≠0`
onto `E'_c : y^2+xy+cy=x^3-5cx-c(1+7c)`, commutes with negation, and is
invariant under translation by `Q=(0,0)`; and the `X_0(3)` Hauptmodul
`u=(1-27c)/c` identities with Fricke involution `w_3(u)=729/u`.

The Fricke involution identities require `(729 : K) ≠ 0` (characteristic
not 3), since `w_3(729/u)` needs `729` invertible; other algebraic
identities hold in every characteristic under the stated nonzero
hypotheses.  No ECDLP security or complexity claim is made.
-/

namespace ECDLP
namespace Tate3

noncomputable section

variable {K : Type*} [Field K]

/-- Curve equation of `E_c : y^2 + xy + cy = x^3`. -/
def curveE (c x y : K) : Prop :=
  y ^ 2 + x * y + c * y = x ^ 3

/-- Codomain coefficients `A_4=-5c`, `A_6=-c(1+7c)`. -/
def A4 (c : K) : K := -5 * c
def A6 (c : K) : K := -c * (1 + 7 * c)

/-- Curve equation of `E'_c`. -/
def curveEp (c X Y : K) : Prop :=
  Y ^ 2 + X * Y + c * Y = X ^ 3 + A4 c * X + A6 c

/-- Explicit Vélu `x`-coordinate map. -/
def phiX (c x : K) : K := x + c / x + c ^ 2 / x ^ 2

/-- Explicit Vélu `y`-coordinate map. -/
def phiY (c x y : K) : K :=
  y - c ^ 2 * (2 * y + x + c) / x ^ 3 - c * (x + y + c) / x ^ 2

/-- Point map `(x,y) ↦ (phiX, phiY)`. -/
def phiPt (c x y : K) : K × K := (phiX c x, phiY c x y)

/-- Negation on `E_c`: `(x,y) ↦ (x, -y-x-c)`. -/
def negE (c x y : K) : K × K := (x, -y - x - c)

/-- Negation map applied to codomain coordinates. -/
def negEp (X Y c : K) : K × K := (X, -Y - X - c)

/-- Translation by `Q=(0,0)` coordinates. -/
def transQx (c x y : K) : K := -c * y / x ^ 2
def transQy (c x y : K) : K := c * y * (x + y) / x ^ 3 - c

/-- `X_0(3)` Hauptmodul `u = (1 - 27c)/c`. -/
def hauptmodul (c : K) : K := (1 - 27 * c) / c

/-- Hauptmodul `j`-invariant `(u+3)^3 (u+27) / u`. -/
def jMain (u : K) : K := (u + 3) ^ 3 * (u + 27) / u

/-- Codomain `j`-invariant `(u+243)^3 (u+27) / u^3`. -/
def jCodomain (u : K) : K := (u + 243) ^ 3 * (u + 27) / u ^ 3

/-- Fricke involution `w_3(u) = 729/u`. -/
def w3 (u : K) : K := 729 / u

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

lemma kernel_points_on_curve (c : K) :
    curveE c 0 0 ∧ curveE c 0 (-c) := by
  unfold curveE
  constructor <;> ring

lemma kernel_negatives (c : K) :
    negE c 0 0 = (0, -c) ∧ negE c 0 (-c) = (0, 0) := by
  unfold negE
  constructor <;> ring_nf

lemma disc_E_eq (c : K) :
    wDisc 1 0 c 0 0 = c ^ 3 * (1 - 27 * c) := by
  unfold wDisc wB2 wB4 wB6 wB8
  ring

lemma disc_Ep_eq (c : K) :
    wDisc 1 0 c (A4 c) (A6 c) = c * (1 - 27 * c) ^ 3 := by
  unfold wDisc wB2 wB4 wB6 wB8 A4 A6
  ring

lemma disc_E_ne_zero {c : K} (hc : c ≠ 0) (hshape : (1 - 27 * c) ≠ 0) :
    wDisc 1 0 c 0 0 ≠ 0 := by
  rw [disc_E_eq]
  exact mul_ne_zero (pow_ne_zero 3 hc) hshape

lemma disc_Ep_ne_zero {c : K} (hc : c ≠ 0) (hshape : (1 - 27 * c) ≠ 0) :
    wDisc 1 0 c (A4 c) (A6 c) ≠ 0 := by
  rw [disc_Ep_eq]
  exact mul_ne_zero hc (pow_ne_zero 3 hshape)

lemma c4_E_eq (c : K) : wC4 1 0 c 0 = 1 - 24 * c := by
  unfold wC4 wB2 wB4
  ring

lemma c4_Ep_eq (c : K) : wC4 1 0 c (A4 c) = 1 + 216 * c := by
  unfold wC4 wB2 wB4 A4
  ring

/-- The explicit Vélu map sends every point with `x ≠ 0` to `E'_c`. -/
theorem phi_maps_to_codomain {c x y : K} (hx : x ≠ 0)
    (hpt : curveE c x y) : curveEp c (phiX c x) (phiY c x y) := by
  unfold curveEp curveE at *
  unfold phiX phiY A4 A6
  set R : K := x ^ 3 - c * x - 2 * c ^ 2 with hR
  have hfE : y ^ 2 + x * y + c * y - x ^ 3 = 0 := by
    linear_combination hpt
  have hcleared :
      x ^ 6 *
        ((y - c ^ 2 * (2 * y + x + c) / x ^ 3 -
            c * (x + y + c) / x ^ 2) ^ 2 +
          (x + c / x + c ^ 2 / x ^ 2) *
            (y - c ^ 2 * (2 * y + x + c) / x ^ 3 -
              c * (x + y + c) / x ^ 2) +
          c * (y - c ^ 2 * (2 * y + x + c) / x ^ 3 -
            c * (x + y + c) / x ^ 2) -
          ((x + c / x + c ^ 2 / x ^ 2) ^ 3 -
            5 * c * (x + c / x + c ^ 2 / x ^ 2) -
            c * (1 + 7 * c))) =
        R ^ 2 * (y ^ 2 + x * y + c * y - x ^ 3) := by
    rw [hR]
    field_simp [hx]
    ring
  have hzero :
      x ^ 6 *
        ((y - c ^ 2 * (2 * y + x + c) / x ^ 3 -
            c * (x + y + c) / x ^ 2) ^ 2 +
          (x + c / x + c ^ 2 / x ^ 2) *
            (y - c ^ 2 * (2 * y + x + c) / x ^ 3 -
              c * (x + y + c) / x ^ 2) +
          c * (y - c ^ 2 * (2 * y + x + c) / x ^ 3 -
            c * (x + y + c) / x ^ 2) -
          ((x + c / x + c ^ 2 / x ^ 2) ^ 3 -
            5 * c * (x + c / x + c ^ 2 / x ^ 2) -
            c * (1 + 7 * c))) = 0 := by
    rw [hcleared, hfE, mul_zero]
  have hpow : x ^ 6 ≠ 0 := pow_ne_zero 6 hx
  have hfEp :
      (y - c ^ 2 * (2 * y + x + c) / x ^ 3 -
          c * (x + y + c) / x ^ 2) ^ 2 +
        (x + c / x + c ^ 2 / x ^ 2) *
          (y - c ^ 2 * (2 * y + x + c) / x ^ 3 -
            c * (x + y + c) / x ^ 2) +
        c * (y - c ^ 2 * (2 * y + x + c) / x ^ 3 -
          c * (x + y + c) / x ^ 2) =
        (x + c / x + c ^ 2 / x ^ 2) ^ 3 -
          5 * c * (x + c / x + c ^ 2 / x ^ 2) -
          c * (1 + 7 * c) := by
    exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left hpow)
  linear_combination hfEp

/-- Vélu map commutes with negation on `E_c`. -/
theorem phi_neg {c x y : K} (hx : x ≠ 0) :
    phiPt c x (-y - x - c) = negEp (phiX c x) (phiY c x y) c := by
  unfold phiPt negEp
  apply Prod.ext
  · simp [phiX]
  · unfold phiY phiX
    field_simp [hx]
    ring

/-- Coordinate translation by `Q=(0,0)` remains on `E_c`. -/
lemma transQ_on_curve {c x y : K} (hx : x ≠ 0)
    (hpt : curveE c x y) :
    curveE c (transQx c x y) (transQy c x y) := by
  unfold curveE transQx transQy at *
  have hfE : y ^ 2 + x * y + c * y - x ^ 3 = 0 := by
    linear_combination hpt
  have hcleared :
      x ^ 6 * ((c * y * (x + y) / x ^ 3 - c) ^ 2 +
          (-c * y / x ^ 2) * (c * y * (x + y) / x ^ 3 - c) +
          c * (c * y * (x + y) / x ^ 3 - c) -
          (-c * y / x ^ 2) ^ 3) =
        c ^ 2 * y ^ 2 * (y ^ 2 + x * y + c * y - x ^ 3) := by
    field_simp [hx]
    ring
  have hzero :
      x ^ 6 * ((c * y * (x + y) / x ^ 3 - c) ^ 2 +
          (-c * y / x ^ 2) * (c * y * (x + y) / x ^ 3 - c) +
          c * (c * y * (x + y) / x ^ 3 - c) -
          (-c * y / x ^ 2) ^ 3) = 0 := by
    rw [hcleared, hfE, mul_zero]
  have hpow : x ^ 6 ≠ 0 := pow_ne_zero 6 hx
  have hf : (c * y * (x + y) / x ^ 3 - c) ^ 2 +
      (-c * y / x ^ 2) * (c * y * (x + y) / x ^ 3 - c) +
      c * (c * y * (x + y) / x ^ 3 - c) =
      (-c * y / x ^ 2) ^ 3 := by
    exact sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left hpow)
  linear_combination hf

/-- Vélu map is invariant under translation by `Q=(0,0)` for `x,y ≠ 0`. -/
theorem phi_trans_Q {c x y : K} (hc : c ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0)
    (hpt : curveE c x y) :
    phiPt c (transQx c x y) (transQy c x y) = phiPt c x y := by
  unfold phiPt transQx transQy
  have hfE : y ^ 2 + x * y + c * y - x ^ 3 = 0 := by
    unfold curveE at hpt
    linear_combination hpt
  have hpy : c * y * (x + y) / x ^ 3 - c = -c ^ 2 * y / x ^ 3 := by
    have hdiff : c * y * (x + y) / x ^ 3 - c - (-c ^ 2 * y / x ^ 3) =
        c * (y ^ 2 + x * y + c * y - x ^ 3) / x ^ 3 := by
      field_simp [hx]
      ring
    rw [hfE] at hdiff
    exact sub_eq_zero.mp (by simpa using hdiff)
  rw [hpy]
  have hxq : -c * y / x ^ 2 ≠ 0 := by
    exact div_ne_zero (mul_ne_zero (neg_ne_zero.mpr hc) hy) (pow_ne_zero 2 hx)
  have hXd :
      phiX c (-c * y / x ^ 2) = phiX c x := by
    have hmul : x ^ 2 * y ^ 2 *
        (phiX c (-c * y / x ^ 2) - phiX c x) = 0 := by
      have hid : x ^ 2 * y ^ 2 *
          (phiX c (-c * y / x ^ 2) - phiX c x) =
          -(c * y + x ^ 3) * (y ^ 2 + x * y + c * y - x ^ 3) := by
        unfold phiX
        field_simp [hx, hy]
        ring
      rw [hid, hfE, mul_zero]
    have hfac : x ^ 2 * y ^ 2 ≠ 0 :=
      mul_ne_zero (pow_ne_zero 2 hx) (pow_ne_zero 2 hy)
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hfac)
  have hYd :
      phiY c (-c * y / x ^ 2) (-c ^ 2 * y / x ^ 3) = phiY c x y := by
    have hmul : x ^ 3 * y ^ 3 *
        (phiY c (-c * y / x ^ 2) (-c ^ 2 * y / x ^ 3) -
          phiY c x y) = 0 := by
      have hid : x ^ 3 * y ^ 3 *
          (phiY c (-c * y / x ^ 2) (-c ^ 2 * y / x ^ 3) -
            phiY c x y) =
          (c ^ 2 * y ^ 2 + c * x ^ 3 * y + c * x * y ^ 2 -
            x ^ 6 + x ^ 4 * y - x ^ 3 * y ^ 2) *
            (y ^ 2 + x * y + c * y - x ^ 3) := by
        unfold phiY
        field_simp [hx, hy, hxq]
        ring
      rw [hid, hfE, mul_zero]
    have hfac : x ^ 3 * y ^ 3 ≠ 0 :=
      mul_ne_zero (pow_ne_zero 3 hx) (pow_ne_zero 3 hy)
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hfac)
  exact Prod.ext hXd hYd

lemma hauptmodul_ne_zero {c : K} (hc : c ≠ 0) (hshape : 1 - 27 * c ≠ 0) :
    hauptmodul c ≠ 0 := by
  unfold hauptmodul
  exact div_ne_zero hshape hc

lemma jE_hauptmodul {c : K} (hc : c ≠ 0) (hshape : 1 - 27 * c ≠ 0) :
    wJ 1 0 c 0 0 = jMain (hauptmodul c) := by
  have _ := hshape
  rw [wJ, c4_E_eq, disc_E_eq]
  unfold jMain hauptmodul
  field_simp [hc, hshape]
  ring

lemma jEp_hauptmodul {c : K} (hc : c ≠ 0) (hshape : 1 - 27 * c ≠ 0) :
    wJ 1 0 c (A4 c) (A6 c) = jCodomain (hauptmodul c) := by
  have _ := hshape
  rw [wJ, c4_Ep_eq, disc_Ep_eq]
  unfold jCodomain hauptmodul
  field_simp [hc, hshape]
  ring

lemma jMain_w3_eq {u : K} (h729 : (729 : K) ≠ 0) (hu : u ≠ 0) :
    jMain (w3 u) = jCodomain u := by
  unfold jMain jCodomain w3
  field_simp [h729, hu]
  ring

lemma w3_involution {u : K} (h729 : (729 : K) ≠ 0) (hu : u ≠ 0) :
    w3 (w3 u) = u := by
  unfold w3
  field_simp [h729, hu]

lemma jE_w3_eq_jEp {c : K} (hc : c ≠ 0) (hshape : 1 - 27 * c ≠ 0)
    (h729 : (729 : K) ≠ 0) :
    jMain (w3 (hauptmodul c)) = jCodomain (hauptmodul c) :=
  jMain_w3_eq h729 (hauptmodul_ne_zero hc hshape)

lemma fricke_identities {c : K} (hc : c ≠ 0) (hshape : 1 - 27 * c ≠ 0)
    (h729 : (729 : K) ≠ 0) :
    w3 (w3 (hauptmodul c)) = hauptmodul c ∧
      wJ 1 0 c 0 0 = jMain (hauptmodul c) ∧
      wJ 1 0 c (A4 c) (A6 c) = jMain (w3 (hauptmodul c)) :=
  ⟨w3_involution h729 (hauptmodul_ne_zero hc hshape),
    jE_hauptmodul hc hshape,
    by rw [jEp_hauptmodul hc hshape, jMain_w3_eq h729
      (hauptmodul_ne_zero hc hshape)]⟩

end

end Tate3
end ECDLP
