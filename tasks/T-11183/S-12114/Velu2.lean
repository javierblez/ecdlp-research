import Mathlib.Tactic

namespace ECDLP
namespace Velu2

noncomputable section

variable {K : Type*} [Field K]

/-- Domain curve `E_{a,b} : y^2 = x (x^2 + a x + b)`. -/
def curveE (a b x y : K) : Prop :=
  y ^ 2 = x * (x ^ 2 + a * x + b)

/-- Codomain curve `E'_{a',b'}` with `a' = -2a`, `b' = a^2 - 4b`. -/
def curveEp (a b X Y : K) : Prop :=
  Y ^ 2 = X * (X ^ 2 + (-2 * a) * X + (a ^ 2 - 4 * b))

/-- Velu 2-isogeny x-coordinate `phi_x = y^2 / x^2`. -/
def phiX (x y : K) : K := y ^ 2 / x ^ 2

/-- Velu 2-isogeny y-coordinate `phi_y = y (x^2 - b) / x^2`. -/
def phiY (b x y : K) : K := y * (x ^ 2 - b) / x ^ 2

/-- Dual isogeny x-coordinate `Y^2 / (4 X^2)`. -/
def dualX (X Y : K) : K := Y ^ 2 / (4 * X ^ 2)

/-- Dual isogeny y-coordinate `Y (X^2 - b') / (8 X^2)`. -/
def dualY (a b X Y : K) : K :=
  Y * (X ^ 2 - (a ^ 2 - 4 * b)) / (8 * X ^ 2)

/-- Image curve parameters `a' = -2a`, `b' = a^2 - 4b`. -/
def alpha' (a : K) : K := -2 * a
def beta' (a b : K) : K := a ^ 2 - 4 * b

/-- Affine doubling slope on `E_{a,b}`. -/
def slopeDouble (a b x y : K) : K :=
  (3 * x ^ 2 + 2 * a * x + b) / (2 * y)

/-- Affine doubling x-coordinate. -/
def doubleX (a b x y : K) : K :=
  (slopeDouble a b x y) ^ 2 - a - 2 * x

/-- Affine doubling y-coordinate. -/
def doubleY (a b x y : K) : K :=
  slopeDouble a b x y * (x - doubleX a b x y) - y

lemma codomain_nonsingular {a b : K} (h2 : (2 : K) ≠ 0)
    (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0) :
    beta' a b ≠ 0 ∧
      (alpha' a) ^ 2 - 4 * beta' a b = 16 * b ∧
      (alpha' a) ^ 2 - 4 * beta' a b ≠ 0 := by
  have hbeta : beta' a b ≠ 0 := by
    simpa [beta'] using hdisc
  have h16 : (16 : K) ≠ 0 := by
    have h : (2 : K) ^ 4 ≠ 0 := pow_ne_zero 4 h2
    norm_num at h ⊢
    exact h
  have hval : (alpha' a) ^ 2 - 4 * beta' a b = 16 * b := by
    unfold alpha' beta'
    ring
  have hnon : (alpha' a) ^ 2 - 4 * beta' a b ≠ 0 := by
    rw [hval]
    exact mul_ne_zero h16 hb
  exact ⟨hbeta, hval, hnon⟩

lemma phi_maps_to_codomain {a b x y : K} (hx : x ≠ 0)
    (hpt : curveE a b x y) :
    curveEp a b (phiX x y) (phiY b x y) := by
  unfold curveEp curveE phiX phiY at *
  field_simp [hx]
  rw [show y ^ 2 = x * (x ^ 2 + a * x + b) from hpt]
  ring

lemma phi_dual_maps_to_domain {a b X Y : K} (h2 : (2 : K) ≠ 0)
    (hX : X ≠ 0) (hpt : curveEp a b X Y) :
    curveE a b (dualX X Y) (dualY a b X Y) := by
  have h4 : (4 : K) ≠ 0 := by
    have h : (2 : K) * (2 : K) ≠ 0 := mul_ne_zero h2 h2
    norm_num at h ⊢
    exact h
  have h8 : (8 : K) ≠ 0 := by
    have h : (2 : K) * (2 : K) * (2 : K) ≠ 0 :=
      mul_ne_zero (mul_ne_zero h2 h2) h2
    norm_num at h ⊢
    exact h
  unfold curveE curveEp dualX dualY at *
  field_simp [h2, h4, h8, hX]
  rw [show Y ^ 2 = X * (X ^ 2 + (-2 * a) * X + (a ^ 2 - 4 * b)) from hpt]
  ring

lemma phi_dual_phi_eq_doubling {a b x y : K}
    (h2 : (2 : K) ≠ 0) (hx : x ≠ 0) (hy : y ≠ 0)
    (hpt : curveE a b x y) :
    dualX (phiX x y) (phiY b x y) = doubleX a b x y ∧
      dualY a b (phiX x y) (phiY b x y) = doubleY a b x y := by
  have h2y : 2 * y ≠ 0 := mul_ne_zero h2 hy
  have h4 : (4 : K) ≠ 0 := by
    have h : (2 : K) * (2 : K) ≠ 0 := mul_ne_zero h2 h2
    norm_num at h ⊢
    exact h
  have h8 : (8 : K) ≠ 0 := by
    have h : (2 : K) * (2 : K) * (2 : K) ≠ 0 :=
      mul_ne_zero (mul_ne_zero h2 h2) h2
    norm_num at h ⊢
    exact h
  have hy4 : y ^ 4 = (x * (x ^ 2 + a * x + b)) ^ 2 := by
    rw [show y ^ 4 = (y ^ 2) ^ 2 by ring, hpt]
  have hX : phiX x y ≠ 0 := by
    unfold phiX
    exact div_ne_zero (pow_ne_zero 2 hy) (pow_ne_zero 2 hx)
  unfold curveE at hpt
  constructor
  · unfold dualX phiX phiY doubleX slopeDouble
    field_simp [h2, h4, h8, hx, hy, h2y]
    rw [hpt]
    ring
  · unfold dualY phiX phiY doubleY doubleX slopeDouble
    field_simp [h2, h4, h8, hx, hy, h2y]
    rw [hpt, hy4]
    ring

/-- The level-2 modular polynomial `Phi_2(X,Y)`. -/
def Phi2 (X Y : K) : K :=
  X ^ 3 + Y ^ 3 - X ^ 2 * Y ^ 2 +
    1488 * (X ^ 2 * Y + X * Y ^ 2) -
    162000 * (X ^ 2 + Y ^ 2) +
    40773375 * X * Y +
    8748000000 * (X + Y) -
    157464000000000

/-- Classical `j`-invariant `j(E_{a,b}) = 256(a^2 - 3b)^3 / (b^2 (a^2 - 4b))`. -/
def jInv (a b : K) : K :=
  256 * (a ^ 2 - 3 * b) ^ 3 / (b ^ 2 * (a ^ 2 - 4 * b))

/-- Level-2 modular polynomial identity in the single invariant
`t = a^2 / b`: `Phi_2(j(t), j'(t)) = 0`. -/
lemma phi2_rational_identity (t : K) (ht : t - 4 ≠ 0) :
    Phi2 (256 * (t - 3) ^ 3 / (t - 4))
      (16 * (t + 12) ^ 3 / (t - 4) ^ 2) = 0 := by
  have ht2 : (t - 4) ^ 2 ≠ 0 := pow_ne_zero 2 ht
  have ht3 : (t - 4) ^ 3 ≠ 0 := pow_ne_zero 3 ht
  have ht4 : (t - 4) ^ 4 ≠ 0 := pow_ne_zero 4 ht
  have ht5 : (t - 4) ^ 5 ≠ 0 := pow_ne_zero 5 ht
  have ht6 : (t - 4) ^ 6 ≠ 0 := pow_ne_zero 6 ht
  unfold Phi2
  field_simp [ht, ht2, ht3, ht4, ht5, ht6]
  ring

lemma jInv_eq_t {a b : K} (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0) :
    jInv a b = 256 * ((a ^ 2 / b) - 3) ^ 3 / ((a ^ 2 / b) - 4) := by
  have hb2 : b ^ 2 ≠ 0 := pow_ne_zero 2 hb
  have ht4 : (a ^ 2 / b) - 4 ≠ 0 := by
    have h : (a ^ 2 / b) - 4 = (a ^ 2 - 4 * b) / b := by
      field_simp [hb]
    rw [h]
    exact div_ne_zero hdisc hb
  unfold jInv
  field_simp [hb, hb2, hdisc, ht4]

lemma jInv_dual_of_t {a b t : K} (h2 : (2 : K) ≠ 0)
    (hb : b ≠ 0) (ha2 : b * t = a ^ 2) (ht4 : t - 4 ≠ 0) :
    jInv (-2 * a) (a ^ 2 - 4 * b) =
      16 * (t + 12) ^ 3 / (t - 4) ^ 2 := by
  have hb2 : b ^ 2 ≠ 0 := pow_ne_zero 2 hb
  have h16 : (16 : K) ≠ 0 := by
    have h : (2 : K) ^ 4 ≠ 0 := pow_ne_zero 4 h2
    norm_num at h ⊢
    exact h
  have ht42 : (t - 4) ^ 2 ≠ 0 := pow_ne_zero 2 ht4
  unfold jInv
  rw [show (-2 * a) ^ 2 = 4 * a ^ 2 by ring, ← ha2]
  field_simp [hb, hb2, h16, ht4, ht42]
  norm_num
  field_simp [h16]
  ring

lemma jInv_dual_eq_t {a b : K} (h2 : (2 : K) ≠ 0)
    (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0) :
    jInv (-2 * a) (a ^ 2 - 4 * b) =
      16 * ((a ^ 2 / b) + 12) ^ 3 / ((a ^ 2 / b) - 4) ^ 2 := by
  have hbt : b * (a ^ 2 / b) = a ^ 2 := by field_simp [hb]
  have ht4 : (a ^ 2 / b) - 4 ≠ 0 := by
    have h : (a ^ 2 / b) - 4 = (a ^ 2 - 4 * b) / b := by
      field_simp [hb]
    rw [h]
    exact div_ne_zero hdisc hb
  exact jInv_dual_of_t h2 hb hbt ht4

lemma j_invariant_modular_polynomial {a b : K}
    (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
    (hb : b ≠ 0) (hdisc : a ^ 2 - 4 * b ≠ 0) :
    Phi2 (jInv a b) (jInv (alpha' a) (beta' a b)) = 0 := by
  have _ := h3
  have ht4 : (a ^ 2 / b) - 4 ≠ 0 := by
    have h : (a ^ 2 / b) - 4 = (a ^ 2 - 4 * b) / b := by
      field_simp [hb]
    rw [h]
    exact div_ne_zero hdisc hb
  have h1 := jInv_eq_t (a := a) (b := b) hb hdisc
  have h2' := jInv_dual_eq_t (a := a) (b := b) h2 hb hdisc
  have htarget : jInv (alpha' a) (beta' a b) =
      jInv (-2 * a) (a ^ 2 - 4 * b) := by
    unfold alpha' beta'
    rfl
  rw [h1, htarget, h2']
  exact phi2_rational_identity (a ^ 2 / b) ht4

end
end Velu2
end ECDLP
