import Mathlib.Tactic

namespace ECDLP
namespace Velu3Level

noncomputable section

variable {K : Type*} [Field K]

/-- Domain curve `E_{u,v} : y^2 + u x y + v y = x^3`. -/
def curveE (u v x y : K) : Prop :=
  y ^ 2 + u * x * y + v * y = x ^ 3

/-- Codomain curve `E'_{u,v} : Y^2 + u X Y + v Y = X^3 - 5 u v X - u^3 v - 7 v^2`. -/
def curveEp (u v X Y : K) : Prop :=
  Y ^ 2 + u * X * Y + v * Y =
    X ^ 3 - 5 * u * v * X - u ^ 3 * v - 7 * v ^ 2

/-- Discriminant of `E_{u,v}`. -/
def deltaE (u v : K) : K := v ^ 3 * (u ^ 3 - 27 * v)

/-- Discriminant of `E'_{u,v}`. -/
def deltaEp (u v : K) : K := v * (u ^ 3 - 27 * v) ^ 3

/-- Explicit Vélu 3-isogeny x-coordinate. -/
def phiX (u v x : K) : K :=
  x + u * v / x + v ^ 2 / x ^ 2

/-- Explicit Vélu 3-isogeny y-coordinate. -/
def phiY (u v x y : K) : K :=
  y - v ^ 2 * (2 * y + u * x + v) / x ^ 3 -
    u * v * (u * x + y + v) / x ^ 2

/-- `X_0(3)` Hauptmodul `s = (u^3 - 27v)/v`. -/
def hauptmodul (u v : K) : K := (u ^ 3 - 27 * v) / v

/-- Fricke involution `w_3(s) = 729/s`. -/
def w3 (s : K) : K := 729 / s

/-- Rational j-invariant parametrized by the Hauptmodul. -/
def jE_s (s : K) : K := (s + 27) * (s + 3) ^ 3 / s

/-- Rational j-invariant of the 3-isogenous curve. -/
def jEp_s (s : K) : K := (s + 27) * (s + 243) ^ 3 / s ^ 3

/-- Explicit Weierstrass-invariant j expression for `E_{u,v}`. -/
def jE_uv (u v : K) : K :=
  u ^ 3 * (u ^ 3 - 24 * v) ^ 3 / (v ^ 3 * (u ^ 3 - 27 * v))

/-- Explicit Weierstrass-invariant j expression for `E'_{u,v}`. -/
def jEp_uv (u v : K) : K :=
  u ^ 3 * (u ^ 3 + 216 * v) ^ 3 / (v * (u ^ 3 - 27 * v) ^ 3)

/-- Classical level-3 modular polynomial `Phi_3(X,Y)`. -/
def Phi3 (X Y : K) : K :=
  X ^ 4 + Y ^ 4 - X ^ 3 * Y ^ 3 +
    2232 * (X ^ 3 * Y ^ 2 + X ^ 2 * Y ^ 3) -
    1069956 * (X ^ 3 * Y + X * Y ^ 3) +
    36864000 * (X ^ 3 + Y ^ 3) +
    2587918086 * X ^ 2 * Y ^ 2 +
    8900222976000 * (X ^ 2 * Y + X * Y ^ 2) +
    452984832000000 * (X ^ 2 + Y ^ 2) -
    770845966336000000 * X * Y +
    1855425871872000000000 * (X + Y)

lemma deltaE_ne_zero {u v : K} (hv : v ≠ 0) (hdisc : u ^ 3 - 27 * v ≠ 0) :
    deltaE u v ≠ 0 := by
  unfold deltaE
  exact mul_ne_zero (pow_ne_zero 3 hv) hdisc

lemma deltaEp_ne_zero {u v : K} (hv : v ≠ 0) (hdisc : u ^ 3 - 27 * v ≠ 0) :
    deltaEp u v ≠ 0 := by
  unfold deltaEp
  exact mul_ne_zero hv (pow_ne_zero 3 hdisc)

lemma phi_maps_to_codomain {u v x y : K} (hx : x ≠ 0)
    (hpt : curveE u v x y) :
    curveEp u v (phiX u v x) (phiY u v x y) := by
  unfold curveEp curveE phiX phiY at *
  field_simp [hx]
  ring_nf
  rw [show y ^ 2 = x ^ 3 - u * x * y - v * y from by linear_combination hpt]
  ring

lemma hauptmodul_ne_zero {u v : K} (hv : v ≠ 0) (hdisc : u ^ 3 - 27 * v ≠ 0) :
    hauptmodul u v ≠ 0 := by
  unfold hauptmodul
  exact div_ne_zero hdisc hv

lemma jE_uv_eq_jE_s {u v : K} (hv : v ≠ 0) (hdisc : u ^ 3 - 27 * v ≠ 0) :
    jE_uv u v = jE_s (hauptmodul u v) := by
  have hv2 : v ^ 2 ≠ 0 := pow_ne_zero 2 hv
  have hv3 : v ^ 3 ≠ 0 := pow_ne_zero 3 hv
  have hv4 : v ^ 4 ≠ 0 := pow_ne_zero 4 hv
  have hs : hauptmodul u v ≠ 0 := hauptmodul_ne_zero hv hdisc
  have hv' : v ≠ 0 := hv
  have hdisc' : u ^ 3 - v * 27 ≠ 0 := by simpa [mul_comm] using hdisc
  unfold jE_uv jE_s hauptmodul
  field_simp [hv, hv2, hv3, hv4, hdisc, hdisc', hs]
  ring

lemma jEp_uv_eq_jEp_s {u v : K} (hv : v ≠ 0) (hdisc : u ^ 3 - 27 * v ≠ 0) :
    jEp_uv u v = jEp_s (hauptmodul u v) := by
  have hv2 : v ^ 2 ≠ 0 := pow_ne_zero 2 hv
  have hv3 : v ^ 3 ≠ 0 := pow_ne_zero 3 hv
  have hv4 : v ^ 4 ≠ 0 := pow_ne_zero 4 hv
  have hs : hauptmodul u v ≠ 0 := hauptmodul_ne_zero hv hdisc
  have hs2 : (hauptmodul u v) ^ 2 ≠ 0 := pow_ne_zero 2 hs
  have hs3 : (hauptmodul u v) ^ 3 ≠ 0 := pow_ne_zero 3 hs
  have hdisc' : u ^ 3 - v * 27 ≠ 0 := by simpa [mul_comm] using hdisc
  unfold jEp_uv jEp_s hauptmodul
  field_simp [hv, hv2, hv3, hv4, hdisc, hdisc', hs, hs2, hs3]
  ring

lemma w3_involution {s : K} (h3 : (3 : K) ≠ 0) (hs : s ≠ 0) :
    w3 (w3 s) = s := by
  have h729 : (729 : K) ≠ 0 := by
    have h : (3 : K) ^ 6 ≠ 0 := pow_ne_zero 6 h3
    norm_num at h ⊢
    exact h
  unfold w3
  field_simp [hs, h729]

lemma jE_w3_eq_jEp_s {s : K} (h3 : (3 : K) ≠ 0) (hs : s ≠ 0) :
    jE_s (w3 s) = jEp_s s := by
  have h729 : (729 : K) ≠ 0 := by
    have h : (3 : K) ^ 6 ≠ 0 := pow_ne_zero 6 h3
    norm_num at h ⊢
    exact h
  have hs2 : s ^ 2 ≠ 0 := pow_ne_zero 2 hs
  have hs3 : s ^ 3 ≠ 0 := pow_ne_zero 3 hs
  unfold jE_s jEp_s w3
  field_simp [hs, hs2, hs3, h729]
  ring

lemma phi3_rational_identity {s : K} (hs : s ≠ 0) :
    Phi3 (jE_s s) (jEp_s s) = 0 := by
  have hs2 : s ^ 2 ≠ 0 := pow_ne_zero 2 hs
  have hs3 : s ^ 3 ≠ 0 := pow_ne_zero 3 hs
  have hs4 : s ^ 4 ≠ 0 := pow_ne_zero 4 hs
  have hs5 : s ^ 5 ≠ 0 := pow_ne_zero 5 hs
  have hs6 : s ^ 6 ≠ 0 := pow_ne_zero 6 hs
  have hs7 : s ^ 7 ≠ 0 := pow_ne_zero 7 hs
  have hs8 : s ^ 8 ≠ 0 := pow_ne_zero 8 hs
  have hs9 : s ^ 9 ≠ 0 := pow_ne_zero 9 hs
  have hs10 : s ^ 10 ≠ 0 := pow_ne_zero 10 hs
  have hs11 : s ^ 11 ≠ 0 := pow_ne_zero 11 hs
  have hs12 : s ^ 12 ≠ 0 := pow_ne_zero 12 hs
  unfold Phi3 jE_s jEp_s
  field_simp [hs, hs2, hs3, hs4, hs5, hs6, hs7, hs8, hs9, hs10, hs11, hs12]
  ring

lemma modular_polynomial_identity {u v : K} (hv : v ≠ 0)
    (hdisc : u ^ 3 - 27 * v ≠ 0) :
    Phi3 (jE_uv u v) (jEp_uv u v) = 0 := by
  have hs : hauptmodul u v ≠ 0 := hauptmodul_ne_zero hv hdisc
  rw [jE_uv_eq_jE_s hv hdisc, jEp_uv_eq_jEp_s hv hdisc]
  exact phi3_rational_identity hs

lemma phi3_zero_zero : Phi3 (0 : K) (0 : K) = 0 := by
  unfold Phi3
  norm_num

lemma jE_at_u_zero {v : K} (hv : v ≠ 0)
    (hdisc0 : (0 : K) ^ 3 - 27 * v ≠ 0) :
    jE_uv (0 : K) v = 0 ∧ jEp_uv (0 : K) v = 0 := by
  have _ := hv
  have _ := hdisc0
  constructor
  · unfold jE_uv
    field_simp [hv, hdisc0]
    ring
  · unfold jEp_uv
    field_simp [hv, hdisc0]
    ring

lemma fricke_identities {s : K} (h3 : (3 : K) ≠ 0) (hs : s ≠ 0) :
    w3 (w3 s) = s ∧ jE_s (w3 s) = jEp_s s :=
  ⟨w3_involution h3 hs, jE_w3_eq_jEp_s h3 hs⟩

end
end Velu3Level
end ECDLP
