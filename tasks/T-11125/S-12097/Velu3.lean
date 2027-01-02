import Mathlib.Tactic

namespace ECDLP
namespace Velu3

noncomputable section

variable {K : Type*} [Field K]

/-- Domain curve `E_{u,v} : y^2 = x^3 + (u x + v)^2`. -/
def curveE (u v x y : K) : Prop :=
  y ^ 2 = x ^ 3 + u ^ 2 * x ^ 2 + 2 * u * v * x + v ^ 2

/-- Codomain curve `E'_{u,v}`. -/
def curveEp (u v X Y : K) : Prop :=
  Y ^ 2 = X ^ 3 + u ^ 2 * X ^ 2 - 18 * u * v * X - 27 * v ^ 2 -
    16 * u ^ 3 * v

def deltaE (u v : K) : K := -16 * v ^ 3 * (27 * v - 4 * u ^ 3)
def deltaEp (u v : K) : K := -16 * v * (27 * v - 4 * u ^ 3) ^ 3

def phiX (u v x : K) : K := x + 4 * u * v / x + 4 * v ^ 2 / x ^ 2
def phiY (u v x y : K) : K :=
  y * (1 - 4 * u * v / x ^ 2 - 8 * v ^ 2 / x ^ 3)

def tCoeff (u v : K) : K := (16 / 3) * u ^ 4 - 36 * u * v
def wCoeff (u v : K) : K := -(4 / 27) * (27 * v - 4 * u ^ 3) ^ 2
def Dfunc (u X : K) : K := X + (4 / 3) * u ^ 2

def phiDualX (u v X : K) : K :=
  (1 / 9) * (X + tCoeff u v / Dfunc u X +
    wCoeff u v / (Dfunc u X) ^ 2 - (8 / 3) * u ^ 2)
def phiDualY (u v X Y : K) : K :=
  Y / 27 * (1 - tCoeff u v / (Dfunc u X) ^ 2 -
    2 * wCoeff u v / (Dfunc u X) ^ 3)

lemma deltaE_ne_zero {u v : K} (h2 : (2 : K) ≠ 0)
    (hv : v ≠ 0) (hdisc : 27 * v - 4 * u ^ 3 ≠ 0) :
    deltaE u v ≠ 0 := by
  unfold deltaE
  have h16 : (16 : K) ≠ 0 := by
    have : (2 : K) ^ 4 ≠ 0 := pow_ne_zero 4 h2
    norm_num at this ⊢
    exact this
  exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr h16) (pow_ne_zero 3 hv)) hdisc

lemma deltaEp_ne_zero {u v : K} (h2 : (2 : K) ≠ 0)
    (hv : v ≠ 0) (hdisc : 27 * v - 4 * u ^ 3 ≠ 0) :
    deltaEp u v ≠ 0 := by
  unfold deltaEp
  have h16 : (16 : K) ≠ 0 := by
    have : (2 : K) ^ 4 ≠ 0 := pow_ne_zero 4 h2
    norm_num at this ⊢
    exact this
  exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr h16) hv)
    (pow_ne_zero 3 hdisc)

lemma phi_maps_to_codomain {u v x y : K} (hx : x ≠ 0)
    (hpt : curveE u v x y) :
    curveEp u v (phiX u v x) (phiY u v x y) := by
  unfold curveEp phiX phiY at *
  unfold curveE at hpt
  field_simp [hx]
  rw [hpt]
  ring

lemma D3_ne_zero {u X : K} (h3 : (3 : K) ≠ 0)
    (hD : Dfunc u X ≠ 0) : 3 * X + 4 * u ^ 2 ≠ 0 := by
  have h3D : (3 : K) * Dfunc u X ≠ 0 := mul_ne_zero h3 hD
  have heq : (3 : K) * Dfunc u X = 3 * X + 4 * u ^ 2 := by
    unfold Dfunc
    field_simp [h3]
  rw [heq] at h3D
  exact h3D

lemma phiDualX_eq {u v X : K} (h3 : (3 : K) ≠ 0)
    (hD : Dfunc u X ≠ 0) :
    phiDualX u v X =
      (X ^ 3 - 36 * X * u * v - 16 * u ^ 3 * v - 108 * v ^ 2) /
        (3 * X + 4 * u ^ 2) ^ 2 := by
  have hD3 : 3 * X + 4 * u ^ 2 ≠ 0 := D3_ne_zero h3 hD
  have hD3a : X * 3 + u ^ 2 * 4 ≠ 0 := by
    simpa [mul_comm, mul_left_comm, mul_assoc] using hD3
  have hD3sq : (3 * X + 4 * u ^ 2) ^ 2 ≠ 0 := pow_ne_zero 2 hD3
  have hD3sq' : (X * u ^ 2 * 24 + X ^ 2 * 9 + u ^ 4 * 16) ≠ 0 := by
    have : (3 * X + 4 * u ^ 2) ^ 2 = X * u ^ 2 * 24 + X ^ 2 * 9 + u ^ 4 * 16 := by ring
    rwa [← this]
  have h9 : (9 : K) ≠ 0 := by
    have h : (3 : K) * (3 : K) ≠ 0 := mul_ne_zero h3 h3
    norm_num at h ⊢
    exact h
  have h27 : (27 : K) ≠ 0 := by
    have h : (3 : K) * (3 : K) * (3 : K) ≠ 0 :=
      mul_ne_zero (mul_ne_zero h3 h3) h3
    norm_num at h ⊢
    exact h
  unfold phiDualX tCoeff wCoeff Dfunc
  field_simp [h3, h9, h27, hD3, hD3a, hD3sq, hD3sq']
  ring

lemma phiDualY_eq {u v X Y : K} (h3 : (3 : K) ≠ 0)
    (hD : Dfunc u X ≠ 0) :
    phiDualY u v X Y =
      Y * (X ^ 3 + 4 * X ^ 2 * u ^ 2 + 36 * X * u * v -
        16 * u ^ 3 * v + 216 * v ^ 2) /
        (3 * X + 4 * u ^ 2) ^ 3 := by
  have hD3 : 3 * X + 4 * u ^ 2 ≠ 0 := D3_ne_zero h3 hD
  have hD3cu : (3 * X + 4 * u ^ 2) ^ 3 ≠ 0 := pow_ne_zero 3 hD3
  have h9 : (9 : K) ≠ 0 := by
    have h : (3 : K) * (3 : K) ≠ 0 := mul_ne_zero h3 h3
    norm_num at h ⊢
    exact h
  have h27 : (27 : K) ≠ 0 := by
    have h : (3 : K) * (3 : K) * (3 : K) ≠ 0 :=
      mul_ne_zero (mul_ne_zero h3 h3) h3
    norm_num at h ⊢
    exact h
  have hmain : phiDualY u v X Y * (3 * X + 4 * u ^ 2) ^ 3 =
      Y * (X ^ 3 + 4 * X ^ 2 * u ^ 2 + 36 * X * u * v -
        16 * u ^ 3 * v + 216 * v ^ 2) := by
    unfold phiDualY tCoeff wCoeff
    field_simp [h3, h9, h27, hD]
    unfold Dfunc
    field_simp [h3]
    ring
  rw [eq_div_iff hD3cu]
  exact hmain

lemma phi_dual_maps_to_domain {u v X Y : K} (h3 : (3 : K) ≠ 0)
    (hD : Dfunc u X ≠ 0) (hpt : curveEp u v X Y) :
    curveE u v (phiDualX u v X) (phiDualY u v X Y) := by
  have hD3 : 3 * X + 4 * u ^ 2 ≠ 0 := D3_ne_zero h3 hD
  have hD3a : X * 3 + 4 * u ^ 2 ≠ 0 := by
    simpa [mul_comm] using hD3
  have hD3six : (3 * X + 4 * u ^ 2) ^ 6 ≠ 0 := pow_ne_zero 6 hD3
  have hD3sixa : (X * 3 + 4 * u ^ 2) ^ 6 ≠ 0 := pow_ne_zero 6 hD3a
  unfold curveE
  rw [phiDualX_eq h3 hD, phiDualY_eq h3 hD]
  refine mul_right_cancel₀ (b := (3 * X + 4 * u ^ 2) ^ 6) hD3six ?_
  have hnx :
      X ^ 3 - 36 * X * u * v - 16 * u ^ 3 * v - 108 * v ^ 2 =
        X ^ 3 - 36 * X * u * v - 16 * u ^ 3 * v - 108 * v ^ 2 := by rfl
  have hny :
      X ^ 3 + 4 * X ^ 2 * u ^ 2 + 36 * X * u * v -
          16 * u ^ 3 * v + 216 * v ^ 2 =
        X ^ 3 + 4 * X ^ 2 * u ^ 2 + 36 * X * u * v -
          16 * u ^ 3 * v + 216 * v ^ 2 := by rfl
  have hpoly :
      (X ^ 3 + u ^ 2 * X ^ 2 - 18 * u * v * X - 27 * v ^ 2 -
          16 * u ^ 3 * v) *
          (X ^ 3 + 4 * X ^ 2 * u ^ 2 + 36 * X * u * v -
            16 * u ^ 3 * v + 216 * v ^ 2) ^ 2 =
        (X ^ 3 - 36 * X * u * v - 16 * u ^ 3 * v - 108 * v ^ 2) ^ 3 +
          u ^ 2 * (X ^ 3 - 36 * X * u * v - 16 * u ^ 3 * v -
            108 * v ^ 2) ^ 2 * (3 * X + 4 * u ^ 2) ^ 2 +
          2 * u * v * (X ^ 3 - 36 * X * u * v - 16 * u ^ 3 * v -
            108 * v ^ 2) * (3 * X + 4 * u ^ 2) ^ 4 +
          v ^ 2 * (3 * X + 4 * u ^ 2) ^ 6 := by ring
  unfold curveEp at hpt
  rw [div_pow, div_pow]
  field_simp [hD3, hD3six]
  rw [hpt]
  convert hpoly using 1 <;> ring

def slopeDouble (u v x y : K) : K :=
  (3 * x ^ 2 + 2 * u ^ 2 * x + 2 * u * v) / (2 * y)
def twoX (u v x y : K) : K :=
  (slopeDouble u v x y) ^ 2 - u ^ 2 - 2 * x
def twoY (u v x y : K) : K :=
  slopeDouble u v x y * (x - twoX u v x y) - y
def slopeAdd (u v x y : K) : K :=
  (twoY u v x y - y) / (twoX u v x y - x)
def threeX (u v x y : K) : K :=
  (slopeAdd u v x y) ^ 2 - u ^ 2 - twoX u v x y - x
def threeY (u v x y : K) : K :=
  slopeAdd u v x y * (twoX u v x y - threeX u v x y) - twoY u v x y

lemma compX_formula {u v x : K}
    (h3 : (3 : K) ≠ 0) (hx : x ≠ 0)
    (hD : Dfunc u (phiX u v x) ≠ 0) :
    phiDualX u v (phiX u v x) =
      (64 * u ^ 3 * v ^ 3 * x ^ 3 - 16 * u ^ 3 * v * x ^ 6 +
        192 * u ^ 2 * v ^ 4 * x ^ 2 - 96 * u ^ 2 * v ^ 2 * x ^ 5 +
        192 * u * v ^ 5 * x - 48 * u * v ^ 3 * x ^ 4 -
        24 * u * v * x ^ 7 + 64 * v ^ 6 + 48 * v ^ 4 * x ^ 3 -
        96 * v ^ 2 * x ^ 6 + x ^ 9) /
      (x ^ 2 * (4 * u ^ 2 * x ^ 2 + 12 * u * v * x + 12 * v ^ 2 +
        3 * x ^ 3) ^ 2) := by
  have hD3phi : 3 * phiX u v x + 4 * u ^ 2 ≠ 0 := D3_ne_zero h3 hD
  have hD3x : 4 * u ^ 2 * x ^ 2 + 12 * u * v * x + 12 * v ^ 2 +
      3 * x ^ 3 ≠ 0 := by
    have heq : 4 * u ^ 2 * x ^ 2 + 12 * u * v * x + 12 * v ^ 2 +
        3 * x ^ 3 = x ^ 2 * (3 * phiX u v x + 4 * u ^ 2) := by
      unfold phiX
      field_simp [hx]
      ring
    rw [heq]
    exact mul_ne_zero (pow_ne_zero 2 hx) hD3phi
  rw [phiDualX_eq h3 hD]
  have hD3phi_eq : 3 * phiX u v x + 4 * u ^ 2 =
      (4 * u ^ 2 * x ^ 2 + 12 * u * v * x + 12 * v ^ 2 + 3 * x ^ 3) /
        x ^ 2 := by
    unfold phiX
    field_simp [hx]
    ring
  rw [hD3phi_eq]
  unfold phiX
  field_simp [hx, hD3x]
  ring

lemma compY_formula {u v x y : K}
    (h3 : (3 : K) ≠ 0) (hx : x ≠ 0)
    (hD : Dfunc u (phiX u v x) ≠ 0) :
    phiDualY u v (phiX u v x) (phiY u v x y) =
      y * (x ^ 3 - 4 * u * v * x - 8 * v ^ 2) *
        (64 * u ^ 4 * v ^ 2 * x ^ 4 + 192 * u ^ 3 * v ^ 3 * x ^ 3 +
          16 * u ^ 3 * v * x ^ 6 + 256 * u ^ 2 * v ^ 4 * x ^ 2 +
          224 * u ^ 2 * v ^ 2 * x ^ 5 + 4 * u ^ 2 * x ^ 8 +
          192 * u * v ^ 5 * x + 240 * u * v ^ 3 * x ^ 4 +
          48 * u * v * x ^ 7 + 64 * v ^ 6 + 48 * v ^ 4 * x ^ 3 +
          228 * v ^ 2 * x ^ 6 + x ^ 9) /
      (x ^ 3 * (4 * u ^ 2 * x ^ 2 + 12 * u * v * x + 12 * v ^ 2 +
        3 * x ^ 3) ^ 3) := by
  have hD3phi : 3 * phiX u v x + 4 * u ^ 2 ≠ 0 := D3_ne_zero h3 hD
  have hD3x : 4 * u ^ 2 * x ^ 2 + 12 * u * v * x + 12 * v ^ 2 +
      3 * x ^ 3 ≠ 0 := by
    have heq : 4 * u ^ 2 * x ^ 2 + 12 * u * v * x + 12 * v ^ 2 +
        3 * x ^ 3 = x ^ 2 * (3 * phiX u v x + 4 * u ^ 2) := by
      unfold phiX
      field_simp [hx]
      ring
    rw [heq]
    exact mul_ne_zero (pow_ne_zero 2 hx) hD3phi
  rw [phiDualY_eq h3 hD]
  have hD3phi_eq : 3 * phiX u v x + 4 * u ^ 2 =
      (4 * u ^ 2 * x ^ 2 + 12 * u * v * x + 12 * v ^ 2 + 3 * x ^ 3) /
        x ^ 2 := by
    unfold phiX
    field_simp [hx]
    ring
  rw [hD3phi_eq]
  unfold phiX phiY
  field_simp [hx, hD3x]
  ring

lemma threeX_formula {u v x y : K}
    (h2 : (2 : K) ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0)
    (hpt : curveE u v x y) (hx2 : twoX u v x y ≠ x)
    (hD3x : 4 * u ^ 2 * x ^ 2 + 12 * u * v * x + 12 * v ^ 2 +
      3 * x ^ 3 ≠ 0) :
    threeX u v x y =
      (64 * u ^ 3 * v ^ 3 * x ^ 3 - 16 * u ^ 3 * v * x ^ 6 +
        192 * u ^ 2 * v ^ 4 * x ^ 2 - 96 * u ^ 2 * v ^ 2 * x ^ 5 +
        192 * u * v ^ 5 * x - 48 * u * v ^ 3 * x ^ 4 -
        24 * u * v * x ^ 7 + 64 * v ^ 6 + 48 * v ^ 4 * x ^ 3 -
        96 * v ^ 2 * x ^ 6 + x ^ 9) /
      (x ^ 2 * (4 * u ^ 2 * x ^ 2 + 12 * u * v * x + 12 * v ^ 2 +
        3 * x ^ 3) ^ 2) := by
  have h2y : 2 * y ≠ 0 := mul_ne_zero h2 hy
  have hden3 : twoX u v x y - x ≠ 0 := sub_ne_zero.mpr hx2
  have hDen : x ^ 2 * (4 * u ^ 2 * x ^ 2 + 12 * u * v * x + 12 * v ^ 2 +
      3 * x ^ 3) ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 hx) (pow_ne_zero 2 hD3x)
  rw [eq_div_iff hDen]
  simp only [threeX, slopeAdd]
  field_simp [hden3]
  simp only [twoY, slopeDouble, twoX]
  field_simp [h2y]
  unfold curveE at hpt
  rw [hpt]
  have h4 : y ^ 4 = (x ^ 3 + u ^ 2 * x ^ 2 + 2 * u * v * x + v ^ 2) ^ 2 := by
    rw [show y ^ 4 = (y ^ 2) ^ 2 by ring, hpt]
  rw [h4]
  ring

lemma threeY_formula {u v x y : K}
    (h2 : (2 : K) ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0)
    (hpt : curveE u v x y) (hx2 : twoX u v x y ≠ x)
    (hD3x : 4 * u ^ 2 * x ^ 2 + 12 * u * v * x + 12 * v ^ 2 +
      3 * x ^ 3 ≠ 0) :
    threeY u v x y =
      y * (x ^ 3 - 4 * u * v * x - 8 * v ^ 2) *
        (64 * u ^ 4 * v ^ 2 * x ^ 4 + 192 * u ^ 3 * v ^ 3 * x ^ 3 +
          16 * u ^ 3 * v * x ^ 6 + 256 * u ^ 2 * v ^ 4 * x ^ 2 +
          224 * u ^ 2 * v ^ 2 * x ^ 5 + 4 * u ^ 2 * x ^ 8 +
          192 * u * v ^ 5 * x + 240 * u * v ^ 3 * x ^ 4 +
          48 * u * v * x ^ 7 + 64 * v ^ 6 + 48 * v ^ 4 * x ^ 3 +
          228 * v ^ 2 * x ^ 6 + x ^ 9) /
      (x ^ 3 * (4 * u ^ 2 * x ^ 2 + 12 * u * v * x + 12 * v ^ 2 +
        3 * x ^ 3) ^ 3) := by
  have h2y : 2 * y ≠ 0 := mul_ne_zero h2 hy
  have hden3 : twoX u v x y - x ≠ 0 := sub_ne_zero.mpr hx2
  have hDen : x ^ 3 * (4 * u ^ 2 * x ^ 2 + 12 * u * v * x + 12 * v ^ 2 +
      3 * x ^ 3) ^ 3 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 3 hx) (pow_ne_zero 3 hD3x)
  rw [eq_div_iff hDen]
  simp only [threeY, slopeAdd]
  field_simp [hden3]
  simp only [threeX, slopeAdd]
  field_simp [hden3]
  simp only [twoY, slopeDouble, twoX]
  field_simp [h2y]
  unfold curveE at hpt
  rw [hpt]
  have h4 : y ^ 4 = (x ^ 3 + u ^ 2 * x ^ 2 + 2 * u * v * x + v ^ 2) ^ 2 := by
    rw [show y ^ 4 = (y ^ 2) ^ 2 by ring, hpt]
  rw [h4]
  ring

lemma phi_dual_phi_eq_tripling {u v x y : K}
    (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
    (hx : x ≠ 0) (hy : y ≠ 0)
    (hpt : curveE u v x y)
    (hD : Dfunc u (phiX u v x) ≠ 0)
    (hx2 : twoX u v x y ≠ x) :
    phiDualX u v (phiX u v x) = threeX u v x y ∧
      phiDualY u v (phiX u v x) (phiY u v x y) = threeY u v x y := by
  have hD3phi : 3 * phiX u v x + 4 * u ^ 2 ≠ 0 := D3_ne_zero h3 hD
  have hD3x : 4 * u ^ 2 * x ^ 2 + 12 * u * v * x + 12 * v ^ 2 +
      3 * x ^ 3 ≠ 0 := by
    have heq : 4 * u ^ 2 * x ^ 2 + 12 * u * v * x + 12 * v ^ 2 +
        3 * x ^ 3 = x ^ 2 * (3 * phiX u v x + 4 * u ^ 2) := by
      unfold phiX
      field_simp [hx]
      ring
    rw [heq]
    exact mul_ne_zero (pow_ne_zero 2 hx) hD3phi
  constructor
  · rw [compX_formula h3 hx hD, threeX_formula h2 hx hy hpt hx2 hD3x]
  · rw [compY_formula h3 hx hD, threeY_formula h2 hx hy hpt hx2 hD3x]

theorem coprime_degree_ecdlp_transfer {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (f : G →+ H) (g : H →+ G) (P : G) (r : ℕ)
    (hgf : g (f P) = (3 : ℕ) • P) (hord : addOrderOf P = r)
    (hcop : Nat.Coprime 3 r) :
    (∀ a b : ℤ, f (a • P) = f (b • P) → a • P = b • P) ∧
      addOrderOf (f P) = r ∧
      (∀ (n : ℤ) (Q : G), Q ∈ AddSubgroup.zmultiples P →
        (Q = n • P ↔ f Q = n • f P)) := by
  have h3 : g (f P) = (3 : ℤ) • P := by
    rw [hgf]
    exact (natCast_zsmul P 3).symm
  have key : ∀ a b : ℤ, f (a • P) = f (b • P) → a • P = b • P := by
    intro a b hab
    have h := congrArg g hab
    rw [map_zsmul f a P, map_zsmul f b P] at h
    rw [map_zsmul g a (f P), map_zsmul g b (f P), h3] at h
    have hEq : (a * 3) • P = (b * 3) • P := by
      simpa [smul_smul] using h
    have hzero0 : ((a - b) * 3) • P = 0 := by
      rw [sub_mul, sub_smul, hEq, sub_self]
    have hzero : ((3 : ℤ) * (a - b)) • P = 0 := by
      simpa [mul_comm] using hzero0
    have hdvdZ : (r : ℤ) ∣ (3 : ℤ) * (a - b) := by
      have hdvdO : (addOrderOf P : ℤ) ∣ (3 : ℤ) * (a - b) :=
        (addOrderOf_dvd_iff_zsmul_eq_zero).2 hzero
      simpa [hord] using hdvdO
    have hdvdAbs : r ∣ (3 * (a - b).natAbs) := by
      have h := (Int.natCast_dvd (n := (3 : ℤ) * (a - b)) (m := r)).1 hdvdZ
      simpa [Int.natAbs_mul] using h
    have hdvdAbs2 : r ∣ (a - b).natAbs := by
      have hcomm : r ∣ (a - b).natAbs * 3 := by
        simpa [mul_comm] using hdvdAbs
      exact hcop.symm.dvd_of_dvd_mul_right hcomm
    have hdvdInt : (r : ℤ) ∣ (a - b) := by
      exact (Int.natCast_dvd (n := a - b) (m := r)).2 hdvdAbs2
    have hzero_ab : ((a - b) • P) = 0 := by
      have hdvdO : (addOrderOf P : ℤ) ∣ (a - b) := by
        simpa [hord] using hdvdInt
      exact (addOrderOf_dvd_iff_zsmul_eq_zero).1 hdvdO
    rw [sub_smul] at hzero_ab
    exact sub_eq_zero.mp hzero_ab
  have hf_dvd_r : addOrderOf (f P) ∣ r := by
    have hPzero : r • P = 0 := by
      rw [← hord]
      exact (addOrderOf_dvd_iff_nsmul_eq_zero).1 dvd_rfl
    have hfPzero : r • f P = 0 := by
      rw [← map_nsmul]
      rw [hPzero, map_zero]
    exact (addOrderOf_dvd_iff_nsmul_eq_zero).2 hfPzero
  have hr_dvd_f : r ∣ addOrderOf (f P) := by
    let m := addOrderOf (f P)
    have hm_int_zero : ((m : ℤ) • P) = 0 := by
      have hm_nat_zero : m • f P = 0 :=
        (addOrderOf_dvd_iff_nsmul_eq_zero).1 dvd_rfl
      have hf_left : f ((m : ℤ) • P) = 0 := by
        rw [natCast_zsmul, map_nsmul]
        exact hm_nat_zero
      have hf_right : f ((0 : ℤ) • P) = 0 := by
        rw [map_zsmul]
        simp
      have hf_zero : f ((m : ℤ) • P) = f ((0 : ℤ) • P) :=
        hf_left.trans hf_right.symm
      have hk := key (m : ℤ) 0 hf_zero
      have hm_zero : ((m : ℤ) • P) = 0 := by
        simpa using hk
      exact hm_zero
    have hm_nat_zero : m • P = 0 := by
      have h := hm_int_zero
      rwa [natCast_zsmul] at h
    have hdvdO : addOrderOf P ∣ m :=
      (addOrderOf_dvd_iff_nsmul_eq_zero).2 hm_nat_zero
    simpa [hord, m] using hdvdO
  have horder : addOrderOf (f P) = r := Nat.dvd_antisymm hf_dvd_r hr_dvd_f
  refine ⟨key, horder, ?_⟩
  intro n Q hQmem
  constructor
  · intro hQ
    rw [hQ, map_zsmul]
  · intro hfQ
    obtain ⟨m, rfl⟩ := AddSubgroup.mem_zmultiples_iff.mp hQmem
    have hm : m • P = n • P := by
      apply key m n
      simpa [map_zsmul] using hfQ
    exact hm

end
end Velu3
end ECDLP
