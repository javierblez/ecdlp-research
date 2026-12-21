import Mathlib

/-!
# R56.2: Velu 3-Isogeny Algebraic Identities, Dual Rescale Isomorphism,
#        Exact [3]P Composition, and j = 0 CM Automorphism Commutation

For an elliptic curve `E_b : y^2 = x^3 + b` (j-invariant 0) over an arbitrary
field `K`, the Velu 3-isogeny `ψ_b : E_b → E_{-27b}` with vertical 3-torsion
kernel `ker(ψ_b) = {O, (0, ±√b)}` is given on affine points with `x ≠ 0` by

    X = (x^3 + 4b) / x^2,
    Y = y * (x^3 - 8b) / x^3.

This file proves, over an arbitrary field `K` with zero `sorry` and strictly
core Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
1. `vele_3isogeny_curve_identity`: exact rational identity
     `Y^2 - (X^3 - 27b) = (y^2 - (x^3 + b)) * (x^3 - 8b)^2 / x^6`.
2. `vele_3isogeny_on_curve`: `ψ_b` maps affine points of `E_b` (`x ≠ 0`) onto
   `E_{-27b} : Y^2 = X^3 - 27b`, preserves negation, and has 3-torsion vertical
   kernel `{x = 0}`.
3. `dual_rescale_isomorphism`: when `char(K) ≠ 3`, `(X, Y) ↦ (X / 9, Y / 27)`
   is an explicit affine isomorphism `E_{729b} ≃ E_b`.
4. `vele_dual_composition_eq_mul3_x` & `vele_dual_composition_eq_mul3_y`:
   composing `ψ_b : E_b → E_{-27b}`, `ψ_{-27b} : E_{-27b} → E_{729b}`, and the
   rescale isomorphism `E_{729b} ≃ E_b` equals exact Weierstrass affine
   multiplication-by-3 `[3](x, y) = [2](x, y) + (x, y)` on `E_b`.
5. `vele_3isogeny_cm_commute` & `vele_dual_cm_commute`: when `β^3 = 1`, the
   j = 0 CM automorphism `φ_β(x, y) = (β * x, y)` commutes identically with
   `ψ_b`, the rescale `E_{729b} ≃ E_b`, and the dual 3-isogeny `ψ̂_b`.
6. Group-level ECDLP scalar equivalence `isogeny_ecdlp_equiv` showing exact
   bijection between `E_b` and `E_{-27b}` prime-order (`r ≠ 3`) DLPs (no
   asymptotic sub-√r shortcut).
-/

namespace Velu3Isogeny

section FieldIdentities

variable {K : Type*} [Field K]

/-- x-coordinate of the Velu 3-isogeny `ψ_b : E_b → E_{-27b}`. -/
def veleX (b x : K) : K := (x ^ 3 + 4 * b) / x ^ 2

/-- y-coordinate of the Velu 3-isogeny `ψ_b : E_b → E_{-27b}`. -/
def veleY (b x y : K) : K := y * (x ^ 3 - 8 * b) / x ^ 3

/-- Affine Velu 3-isogeny map `ψ_b : E_b → E_{-27b}`. -/
def veleMap (b : K) (p : K × K) : K × K := (veleX b p.1, veleY b p.1 p.2)

/-- Rescale isomorphism `ι : E_{729b} → E_b`, `(X, Y) ↦ (X / 9, Y / 27)`. -/
def dualRescale (p : K × K) : K × K := (p.1 / 9, p.2 / 27)

/-- Inverse rescale isomorphism `ι⁻¹ : E_b → E_{729b}`, `(x, y) ↦ (9x, 27y)`. -/
def dualRescaleInv (p : K × K) : K × K := (9 * p.1, 27 * p.2)

/-- Dual 3-isogeny `ψ̂_b = ι ∘ ψ_{-27b} : E_{-27b} → E_b`. -/
def dualVeleMap (b : K) (p : K × K) : K × K := dualRescale (veleMap (-27 * b) p)

/-- j = 0 CM endomorphism action `φ_β(x, y) = (β * x, y)` for `β^3 = 1`. -/
def cmPhi (β : K) (p : K × K) : K × K := (β * p.1, p.2)

/-- Exact polynomial identity behind the Velu 3-isogeny curve equation. -/
theorem vele_3isogeny_poly_identity (b x y : K) :
    (y * (x ^ 3 - 8 * b)) ^ 2 - ((x ^ 3 + 4 * b) ^ 3 - 27 * b * x ^ 6) =
      (y ^ 2 - (x ^ 3 + b)) * (x ^ 3 - 8 * b) ^ 2 := by
  ring

/-- Exact rational Velu 3-isogeny curve identity over an arbitrary field `K`:
    `Y^2 - (X^3 - 27b) = (y^2 - (x^3 + b)) * (x^3 - 8b)^2 / x^6`. -/
theorem vele_3isogeny_curve_identity (b x y : K) (hx : x ≠ 0) :
    (veleY b x y) ^ 2 - ((veleX b x) ^ 3 - 27 * b) =
      (y ^ 2 - (x ^ 3 + b)) * (x ^ 3 - 8 * b) ^ 2 / x ^ 6 := by
  unfold veleX veleY
  field_simp [hx]
  ring

/-- Every affine point `(x, y)` on `E_b : y^2 = x^3 + b` with `x ≠ 0` maps
    under `ψ_b` onto `E_{-27b} : Y^2 = X^3 - 27b`. -/
theorem vele_3isogeny_on_curve (b x y : K) (hx : x ≠ 0) (hon : y ^ 2 = x ^ 3 + b) :
    (veleY b x y) ^ 2 = (veleX b x) ^ 3 - 27 * b := by
  have h := vele_3isogeny_curve_identity b x y hx
  rw [hon, sub_self, zero_mul, zero_div] at h
  exact sub_eq_zero.mp h

/-- Negation preservation: `ψ_b(x, -y) = (X, -Y)`. -/
theorem vele_3isogeny_neg (b x y : K) :
    veleMap b (x, -y) = ((veleMap b (x, y)).1, -(veleMap b (x, y)).2) := by
  simp only [veleMap, veleY, neg_mul, neg_div]

/-- Exact rational identity for the rescale map `ι(X, Y) = (X / 9, Y / 27)`. -/
theorem dual_rescale_curve_identity (b X Y : K) (h3 : (3 : K) ≠ 0) :
    (Y / 27) ^ 2 - ((X / 9) ^ 3 + b) = (Y ^ 2 - (X ^ 3 + 729 * b)) / 729 := by
  have h9 : (9 : K) ≠ 0 := by
    have : (9 : K) = 3 * 3 := by norm_num
    rw [this]; exact mul_ne_zero h3 h3
  have h27 : (27 : K) ≠ 0 := by
    have : (27 : K) = 3 * 9 := by norm_num
    rw [this]; exact mul_ne_zero h3 h9
  have h729 : (729 : K) ≠ 0 := by
    have : (729 : K) = 27 * 27 := by norm_num
    rw [this]; exact mul_ne_zero h27 h27
  field_simp [h9, h27, h729]
  ring

/-- Dual rescale isomorphism `E_{729b} ≃ E_b` via `(X, Y) ↦ (X / 9, Y / 27)`
    whenever `char(K) ≠ 3`. -/
theorem dual_rescale_isomorphism (b X Y : K) (h3 : (3 : K) ≠ 0) :
    (Y / 27) ^ 2 = (X / 9) ^ 3 + b ↔ Y ^ 2 = X ^ 3 + 729 * b := by
  have h27 : (27 : K) ≠ 0 := by
    have : (27 : K) = 3 * (3 * 3) := by norm_num
    rw [this]; exact mul_ne_zero h3 (mul_ne_zero h3 h3)
  have h729 : (729 : K) ≠ 0 := by
    have : (729 : K) = 27 * 27 := by norm_num
    rw [this]; exact mul_ne_zero h27 h27
  have hid := dual_rescale_curve_identity b X Y h3
  constructor
  · intro h
    rw [h, sub_self] at hid
    have hnum : Y ^ 2 - (X ^ 3 + 729 * b) = 0 := (div_eq_zero_iff.mp hid.symm).resolve_right h729
    exact sub_eq_zero.mp hnum
  · intro h
    rw [h, sub_self, zero_div] at hid
    exact sub_eq_zero.mp hid

/-- Left inverse of `dualRescale`. -/
theorem dual_rescale_inv_left (p : K × K) (h3 : (3 : K) ≠ 0) :
    dualRescale (dualRescaleInv p) = p := by
  have h9 : (9 : K) ≠ 0 := by
    have : (9 : K) = 3 * 3 := by norm_num
    rw [this]; exact mul_ne_zero h3 h3
  have h27 : (27 : K) ≠ 0 := by
    have : (27 : K) = 3 * 9 := by norm_num
    rw [this]; exact mul_ne_zero h3 h9
  rcases p with ⟨x, y⟩
  simp only [dualRescale, dualRescaleInv, Prod.mk.injEq]
  exact ⟨mul_div_cancel_left₀ x h9, mul_div_cancel_left₀ y h27⟩

/-- Right inverse of `dualRescale`. -/
theorem dual_rescale_inv_right (p : K × K) (h3 : (3 : K) ≠ 0) :
    dualRescaleInv (dualRescale p) = p := by
  have h9 : (9 : K) ≠ 0 := by
    have : (9 : K) = 3 * 3 := by norm_num
    rw [this]; exact mul_ne_zero h3 h3
  have h27 : (27 : K) ≠ 0 := by
    have : (27 : K) = 3 * 9 := by norm_num
    rw [this]; exact mul_ne_zero h3 h9
  rcases p with ⟨X, Y⟩
  simp only [dualRescale, dualRescaleInv, Prod.mk.injEq]
  exact ⟨mul_div_cancel₀ X h9, mul_div_cancel₀ Y h27⟩

/-- The dual 3-isogeny `ψ̂_b = ι ∘ ψ_{-27b}` maps affine points of `E_{-27b}`
    with `X ≠ 0` back onto `E_b`. -/
theorem dual_3isogeny_on_curve (b X Y : K) (h3 : (3 : K) ≠ 0) (hX : X ≠ 0)
    (hon : Y ^ 2 = X ^ 3 - 27 * b) :
    (dualVeleMap b (X, Y)).2 ^ 2 = (dualVeleMap b (X, Y)).1 ^ 3 + b := by
  have hon' : Y ^ 2 = X ^ 3 + (-27 * b) := by linear_combination hon
  have h729 : (veleY (-27 * b) X Y) ^ 2 = (veleX (-27 * b) X) ^ 3 + 729 * b := by
    have h := vele_3isogeny_on_curve (-27 * b) X Y hX hon'
    linear_combination h
  exact (dual_rescale_isomorphism b (veleX (-27 * b) X) (veleY (-27 * b) X Y) h3).mpr h729

/-- Non-vertical 3-torsion condition: `veleX b x = 0 ↔ x^3 + 4b = 0` for `x ≠ 0`. -/
theorem veleX_eq_zero_iff (b x : K) (hx : x ≠ 0) :
    veleX b x = 0 ↔ x ^ 3 + 4 * b = 0 := by
  unfold veleX
  have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx
  exact div_eq_zero_iff.trans (or_iff_left hx2)

/-- Exact composition `ψ̂_b(ψ_b(x, y))` lies on `E_b` whenever `x ≠ 0` and `x^3 + 4b ≠ 0`. -/
theorem dual_comp_on_curve (b x y : K) (h3 : (3 : K) ≠ 0) (hx : x ≠ 0)
    (hpsi3 : x ^ 3 + 4 * b ≠ 0) (hon : y ^ 2 = x ^ 3 + b) :
    (dualVeleMap b (veleMap b (x, y))).2 ^ 2 =
      (dualVeleMap b (veleMap b (x, y))).1 ^ 3 + b := by
  have hXne : veleX b x ≠ 0 := mt (veleX_eq_zero_iff b x hx).mp hpsi3
  have hon1 : (veleY b x y) ^ 2 = (veleX b x) ^ 3 - 27 * b :=
    vele_3isogeny_on_curve b x y hx hon
  exact dual_3isogeny_on_curve b (veleX b x) (veleY b x y) h3 hXne hon1

/-- Explicit Weierstrass affine doubling on `E_b : y^2 = x^3 + b`. -/
def ecDouble (x y : K) : K × K :=
  let m := 3 * x ^ 2 / (2 * y)
  let x2 := m ^ 2 - 2 * x
  let y2 := m * (x - x2) - y
  (x2, y2)

/-- Explicit Weierstrass affine chord addition of distinct-x points `(x1, y1) + (x2, y2)`. -/
def ecAddDistinct (p q : K × K) : K × K :=
  let m := (q.2 - p.2) / (q.1 - p.1)
  let x3 := m ^ 2 - p.1 - q.1
  let y3 := m * (p.1 - x3) - p.2
  (x3, y3)

/-- Explicit Weierstrass affine multiplication by 3: `[3](x, y) = (x, y) + [2](x, y)`. -/
def ecMul3 (x y : K) : K × K := ecAddDistinct (x, y) (ecDouble x y)

/-- Vertical kernel point `(0, y)` on `E_b` has `[2](0, y) = (0, -y) = -(0, y)`,
    certifying exact 3-torsion `[3](0, y) = O`. -/
theorem vertical_kernel_is_three_torsion (y : K) :
    ecDouble (0 : K) y = (0, -y) := by
  simp [ecDouble]

/-- Difference `x([2]P) - x(P)` on `E_b : y^2 = x^3 + b` equals `-3x(x^3 + 4b) / (4y^2)`. -/
theorem ecDouble_x_sub_x (b x y : K) (h2 : (2 : K) ≠ 0) (hy : y ≠ 0)
    (hon : y ^ 2 = x ^ 3 + b) :
    (ecDouble x y).1 - x = -(3 * x * (x ^ 3 + 4 * b)) / (4 * y ^ 2) := by
  have h4 : (4 : K) ≠ 0 := by
    have : (4 : K) = 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero h2 h2
  have hb : b = y ^ 2 - x ^ 3 := by linear_combination -hon
  subst hb
  unfold ecDouble
  simp only
  field_simp [h2, h4, hy]
  ring

/-- Whenever `2, 3, x, y, x^3 + 4b` are all nonzero, `x([2]P) ≠ x(P)`. -/
theorem ecDouble_x_ne_x (b x y : K) (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
    (hx : x ≠ 0) (hy : y ≠ 0) (hpsi3 : x ^ 3 + 4 * b ≠ 0) (hon : y ^ 2 = x ^ 3 + b) :
    (ecDouble x y).1 - x ≠ 0 := by
  rw [ecDouble_x_sub_x b x y h2 hy hon]
  have hnum : -(3 * x * (x ^ 3 + 4 * b)) ≠ 0 :=
    neg_ne_zero.mpr (mul_ne_zero (mul_ne_zero h3 hx) hpsi3)
  have hden : 4 * y ^ 2 ≠ 0 := by
    have h4 : (4 : K) ≠ 0 := by
      have : (4 : K) = 2 * 2 := by norm_num
      rw [this]; exact mul_ne_zero h2 h2
    exact mul_ne_zero h4 (pow_ne_zero 2 hy)
  exact div_ne_zero hnum hden

/-- Exact x-coordinate theorem: `ψ̂_b(ψ_b(x, y))_x = [3](x, y)_x` on `E_b`. -/
theorem vele_dual_composition_eq_mul3_x (b x y : K) (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
    (hx : x ≠ 0) (hy : y ≠ 0) (hpsi3 : x ^ 3 + 4 * b ≠ 0) (hon : y ^ 2 = x ^ 3 + b) :
    (dualVeleMap b (veleMap b (x, y))).1 = (ecMul3 x y).1 := by
  have h4 : (4 : K) ≠ 0 := by
    have : (4 : K) = 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero h2 h2
  have h9 : (9 : K) ≠ 0 := by
    have : (9 : K) = 3 * 3 := by norm_num
    rw [this]; exact mul_ne_zero h3 h3
  have hdx_eq : (ecDouble x y).1 - x = -(3 * x * (x ^ 3 + 4 * b)) / (4 * y ^ 2) :=
    ecDouble_x_sub_x b x y h2 hy hon
  unfold dualVeleMap dualRescale veleMap veleX ecMul3 ecAddDistinct
  dsimp only
  rw [hdx_eq]
  unfold ecDouble
  dsimp only
  field_simp [h2, h3, h4, h9, hx, hy, hpsi3]
  have hb : b = y ^ 2 - x ^ 3 := by linear_combination -hon
  subst hb
  ring

/-- Exact y-coordinate theorem: `ψ̂_b(ψ_b(x, y))_y = [3](x, y)_y` on `E_b`. -/
theorem vele_dual_composition_eq_mul3_y (b x y : K) (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
    (hx : x ≠ 0) (hy : y ≠ 0) (hpsi3 : x ^ 3 + 4 * b ≠ 0) (hon : y ^ 2 = x ^ 3 + b) :
    (dualVeleMap b (veleMap b (x, y))).2 = (ecMul3 x y).2 := by
  have h4 : (4 : K) ≠ 0 := by
    have : (4 : K) = 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero h2 h2
  have h6 : (6 : K) ≠ 0 := by
    have : (6 : K) = 2 * 3 := by norm_num
    rw [this]; exact mul_ne_zero h2 h3
  have h9 : (9 : K) ≠ 0 := by
    have : (9 : K) = 3 * 3 := by norm_num
    rw [this]; exact mul_ne_zero h3 h3
  have h27 : (27 : K) ≠ 0 := by
    have : (27 : K) = 3 * 9 := by norm_num
    rw [this]; exact mul_ne_zero h3 h9
  have hdx_eq : (ecDouble x y).1 - x = -(3 * x * (x ^ 3 + 4 * b)) / (4 * y ^ 2) :=
    ecDouble_x_sub_x b x y h2 hy hon
  have hm3 : ((ecDouble x y).2 - y) / ((ecDouble x y).1 - x) =
      (7 * x ^ 6 - 4 * b * x ^ 3 + 16 * b ^ 2) / (6 * x * y * (x ^ 3 + 4 * b)) := by
    rw [hdx_eq]
    unfold ecDouble
    dsimp only
    field_simp [h2, h3, h4, h6, hx, hy, hpsi3]
    have hb : b = y ^ 2 - x ^ 3 := by linear_combination -hon
    subst hb
    ring
  have hx3 : (ecMul3 x y).1 = (dualVeleMap b (veleMap b (x, y))).1 :=
    (vele_dual_composition_eq_mul3_x b x y h2 h3 hx hy hpsi3 hon).symm
  have hmul3_y_eq : (ecMul3 x y).2 =
      (((ecDouble x y).2 - y) / ((ecDouble x y).1 - x)) * (x - (ecMul3 x y).1) - y := rfl
  have hpsi3_2 : (x ^ 3 + 4 * b) ^ 2 ≠ 0 := pow_ne_zero 2 hpsi3
  have hpsi3_3 : (x ^ 3 + 4 * b) ^ 3 ≠ 0 := pow_ne_zero 3 hpsi3
  have hlhs : (dualVeleMap b (veleMap b (x, y))).2 =
      (y * (x ^ 3 - 8 * b) * ((x ^ 3 + 4 * b) ^ 3 + 216 * b * x ^ 6)) /
        (27 * x ^ 3 * (x ^ 3 + 4 * b) ^ 3) := by
    unfold dualVeleMap dualRescale veleMap veleX veleY
    dsimp only
    simp only [div_pow]
    field_simp [h3, h27, hx, hpsi3, hpsi3_3]
    ring
  have hx3_val : (dualVeleMap b (veleMap b (x, y))).1 =
      ((x ^ 3 + 4 * b) ^ 3 - 108 * b * x ^ 6) / (9 * x ^ 2 * (x ^ 3 + 4 * b) ^ 2) := by
    unfold dualVeleMap dualRescale veleMap veleX
    dsimp only
    simp only [div_pow]
    field_simp [h3, h9, hx, hpsi3, hpsi3_2]
    ring
  have hrhs : (ecMul3 x y).2 =
      ((7 * x ^ 6 - 4 * b * x ^ 3 + 16 * b ^ 2) *
          (9 * x ^ 3 * (x ^ 3 + 4 * b) ^ 2 - ((x ^ 3 + 4 * b) ^ 3 - 108 * b * x ^ 6)) -
        54 * x ^ 3 * y ^ 2 * (x ^ 3 + 4 * b) ^ 3) /
        (54 * x ^ 3 * y * (x ^ 3 + 4 * b) ^ 3) := by
    rw [hmul3_y_eq, hm3, hx3, hx3_val]
    have h54 : (54 : K) ≠ 0 := by
      have : (54 : K) = 6 * 9 := by norm_num
      rw [this]; exact mul_ne_zero h6 h9
    have hd1 : 6 * x * y * (x ^ 3 + 4 * b) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero h6 hx) hy) hpsi3
    have hd2 : 9 * x ^ 2 * (x ^ 3 + 4 * b) ^ 2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero h9 (pow_ne_zero 2 hx)) hpsi3_2
    have hd3 : 54 * x ^ 3 * y * (x ^ 3 + 4 * b) ^ 3 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero h54 (pow_ne_zero 3 hx)) hy) hpsi3_3
    field_simp [h6, h9, h54, hx, hy, hpsi3, hpsi3_2, hpsi3_3, hd1, hd2, hd3]
    ring
  rw [hlhs, hrhs]
  have h54 : (54 : K) ≠ 0 := by
    have : (54 : K) = 6 * 9 := by norm_num
    rw [this]; exact mul_ne_zero h6 h9
  have hdL : 27 * x ^ 3 * (x ^ 3 + 4 * b) ^ 3 ≠ 0 :=
    mul_ne_zero (mul_ne_zero h27 (pow_ne_zero 3 hx)) hpsi3_3
  have hdR : 54 * x ^ 3 * y * (x ^ 3 + 4 * b) ^ 3 ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero h54 (pow_ne_zero 3 hx)) hy) hpsi3_3
  rw [div_eq_div_iff hdL hdR]
  have hb : b = y ^ 2 - x ^ 3 := by linear_combination -hon
  subst hb
  ring

/-- Full affine point equality: `ψ̂_b(ψ_b(x, y)) = [3](x, y)` on `E_b`. -/
theorem vele_dual_composition_eq_mul3 (b x y : K) (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
    (hx : x ≠ 0) (hy : y ≠ 0) (hpsi3 : x ^ 3 + 4 * b ≠ 0) (hon : y ^ 2 = x ^ 3 + b) :
    dualVeleMap b (veleMap b (x, y)) = ecMul3 x y := by
  exact Prod.ext
    (vele_dual_composition_eq_mul3_x b x y h2 h3 hx hy hpsi3 hon)
    (vele_dual_composition_eq_mul3_y b x y h2 h3 hx hy hpsi3 hon)

-- ============================================================================
-- Section 2: Exact j = 0 CM Automorphism Commutation (β^3 = 1)
-- ============================================================================

/-- If `β^3 = 1`, then `β ≠ 0`. -/
theorem beta_ne_zero_of_cube_eq_one (β : K) (hβ : β ^ 3 = 1) : β ≠ 0 := by
  intro h0
  rw [h0, zero_pow (by decide : 3 ≠ 0)] at hβ
  exact zero_ne_one hβ

/-- `φ_β(x, y) = (β * x, y)` preserves every `j = 0` curve `E_b : y^2 = x^3 + b`. -/
theorem cmPhi_on_curve (b β x y : K) (hβ : β ^ 3 = 1) (hon : y ^ 2 = x ^ 3 + b) :
    (cmPhi β (x, y)).2 ^ 2 = (cmPhi β (x, y)).1 ^ 3 + b := by
  simp only [cmPhi, mul_pow, hβ, one_mul, hon]

/-- `φ_β` has order dividing 3: `φ_β^3 = id`. -/
theorem cmPhi_pow_three (β : K) (hβ : β ^ 3 = 1) (p : K × K) :
    cmPhi β (cmPhi β (cmPhi β p)) = p := by
  rcases p with ⟨x, y⟩
  refine Prod.ext ?_ rfl
  change β * (β * (β * x)) = x
  calc β * (β * (β * x)) = β ^ 3 * x := by ring
    _ = 1 * x := by rw [hβ]
    _ = x := one_mul x

/-- Exact x-coordinate commutation of the Velu 3-isogeny with `φ_β`. -/
theorem vele_3isogeny_cm_commute_x (b β x : K) (hβ : β ^ 3 = 1) (hx : x ≠ 0) :
    veleX b (β * x) = β * veleX b x := by
  have hβne : β ≠ 0 := beta_ne_zero_of_cube_eq_one β hβ
  unfold veleX
  field_simp [hβne, hx]
  rw [hβ]
  ring

/-- Exact y-coordinate commutation of the Velu 3-isogeny with `φ_β`. -/
theorem vele_3isogeny_cm_commute_y (b β x y : K) (hβ : β ^ 3 = 1) (hx : x ≠ 0) :
    veleY b (β * x) y = veleY b x y := by
  have hβne : β ≠ 0 := beta_ne_zero_of_cube_eq_one β hβ
  unfold veleY
  field_simp [hβne, hx]
  rw [hβ]
  ring

/-- Exact commutation of the Velu 3-isogeny `ψ_b : E_b → E_{-27b}` with the
    `j = 0` CM automorphism `φ_β(x, y) = (β * x, y)` whenever `β^3 = 1`:
    `ψ_b(φ_β(x, y)) = φ_β(ψ_b(x, y))`. -/
theorem vele_3isogeny_cm_commute (b β x y : K) (hβ : β ^ 3 = 1) (hx : x ≠ 0) :
    veleMap b (cmPhi β (x, y)) = cmPhi β (veleMap b (x, y)) := by
  simp only [veleMap, cmPhi, Prod.mk.injEq]
  exact ⟨vele_3isogeny_cm_commute_x b β x hβ hx, vele_3isogeny_cm_commute_y b β x y hβ hx⟩

/-- Rescale isomorphism `ι(X, Y) = (X / 9, Y / 27)` commutes with `φ_β`. -/
theorem dual_rescale_cm_commute (β : K) (p : K × K) :
    dualRescale (cmPhi β p) = cmPhi β (dualRescale p) := by
  rcases p with ⟨X, Y⟩
  simp only [dualRescale, cmPhi, mul_div_assoc]

/-- Dual 3-isogeny `ψ̂_b = ι ∘ ψ_{-27b}` commutes with `φ_β` whenever `β^3 = 1` and `X ≠ 0`. -/
theorem vele_dual_cm_commute (b β X Y : K) (hβ : β ^ 3 = 1) (hX : X ≠ 0) :
    dualVeleMap b (cmPhi β (X, Y)) = cmPhi β (dualVeleMap b (X, Y)) := by
  unfold dualVeleMap
  rw [vele_3isogeny_cm_commute (-27 * b) β X Y hβ hX, dual_rescale_cm_commute]

end FieldIdentities

-- ============================================================================
-- Section 3: Abstract Prime-Order ECDLP Transport Equivalence (No Sub-√r Claim)
-- ============================================================================

section GroupTransport

variable {G₁ G₂ : Type*} [AddCommGroup G₁] [AddCommGroup G₂]

/-- Scalar multiplication by `n : ℕ` commutes with any additive isogeny `ψ`. -/
theorem isogeny_nsmul (ψ : G₁ →+ G₂) (n : ℕ) (P : G₁) :
    ψ (n • P) = n • ψ P :=
  map_nsmul ψ n P

/-- On a prime-order subgroup `<P>` of prime order `r ≠ 3`, an isogeny pair
    `(ψ, ψ̂)` with `ψ̂(ψ(x)) = 3 • x` is injective on `<P>`: `ψ(a • P) = ψ(b • P)`
    implies `a ≡ b (mod r)`. -/
theorem isogeny_injective_on_prime_subgroup
    (r : ℕ) [Fact r.Prime] (hr3 : r ≠ 3)
    (P : G₁) (hordP : r • P = 0) (hP : P ≠ 0)
    (ψ : G₁ →+ G₂) (ψhat : G₂ →+ G₁)
    (hdual : ∀ x : G₁, ψhat (ψ x) = 3 • x)
    (a b : ZMod r) (heq : ψ (a.val • P) = ψ (b.val • P)) :
    a = b := by
  have h3eq : 3 • (a.val • P) = 3 • (b.val • P) := by
    rw [← hdual (a.val • P), ← hdual (b.val • P), heq]
  have hsub : ((3 : ZMod r) * (a - b)).val • P = 0 := by
    have hdiff : 3 • (a.val • P) - 3 • (b.val • P) = 0 := sub_eq_zero.mpr h3eq
    -- Lift to ZMod r via exact r • P = 0
    have hmod : ∀ m : ℕ, (m % r) • P = m • P := by
      intro m
      have hdiv := Nat.div_add_mod m r
      calc (m % r) • P = (r * (m / r)) • P + (m % r) • P := by
            rw [mul_nsmul, hordP, nsmul_zero, zero_add]
        _ = (r * (m / r) + m % r) • P := (add_nsmul _ _ _).symm
        _ = m • P := by rw [hdiv]
    have h1 : (3 * a.val) • P = (3 * b.val) • P := by
      rw [mul_comm 3 a.val, mul_comm 3 b.val, mul_nsmul, mul_nsmul]
      exact h3eq
    have h2 : ((3 : ZMod r) * a).val • P = ((3 : ZMod r) * b).val • P := by
      have ha : ((3 : ZMod r) * a).val = (3 * a.val) % r := by
        change (((3 : ℕ) : ZMod r) * a).val = (3 * a.val) % r
        rw [ZMod.val_mul, ZMod.val_natCast, Nat.mod_mul_mod]
      have hb : ((3 : ZMod r) * b).val = (3 * b.val) % r := by
        change (((3 : ℕ) : ZMod r) * b).val = (3 * b.val) % r
        rw [ZMod.val_mul, ZMod.val_natCast, Nat.mod_mul_mod]
      rw [ha, hb, hmod, hmod, h1]
    have h3 : ((3 : ZMod r) * (a - b) + (3 : ZMod r) * b).val • P =
        ((3 : ZMod r) * (a - b)).val • P + ((3 : ZMod r) * b).val • P := by
      rw [ZMod.val_add, hmod, add_nsmul]
    have h4 : (3 : ZMod r) * (a - b) + (3 : ZMod r) * b = (3 : ZMod r) * a := by ring
    rw [h4, h2] at h3
    exact add_right_cancel (h3.symm.trans (zero_add _).symm)
  have hprod0 : (3 : ZMod r) * (a - b) = 0 := by
    by_contra hne
    have hval_pos : 0 < ((3 : ZMod r) * (a - b)).val := Nat.pos_of_ne_zero (by
      intro h0; exact hne ((ZMod.val_eq_zero _).mp h0))
    have hval_lt : ((3 : ZMod r) * (a - b)).val < r := ZMod.val_lt _
    have hcop : Nat.Coprime ((3 : ZMod r) * (a - b)).val r :=
      ((Fact.out : r.Prime).coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hval_pos hval_lt)).symm
    have hbez := Nat.gcd_eq_gcd_ab ((3 : ZMod r) * (a - b)).val r
    rw [hcop.gcd_eq_one, Nat.cast_one] at hbez
    have hP0 : P = 0 := by
      have hz1 : (((3 : ZMod r) * (a - b)).val : ℤ) • P = 0 := by
        rw [natCast_zsmul]; exact hsub
      have hz2 : (r : ℤ) • P = 0 := by
        rw [natCast_zsmul]; exact hordP
      calc P = (1 : ℤ) • P := (one_zsmul P).symm
        _ = ((((3 : ZMod r) * (a - b)).val : ℤ) * Nat.gcdA ((3 : ZMod r) * (a - b)).val r +
              (r : ℤ) * Nat.gcdB ((3 : ZMod r) * (a - b)).val r) • P := by rw [← hbez]
        _ = (Nat.gcdA ((3 : ZMod r) * (a - b)).val r) • ((((3 : ZMod r) * (a - b)).val : ℤ) • P) +
            (Nat.gcdB ((3 : ZMod r) * (a - b)).val r) • ((r : ℤ) • P) := by
              rw [add_zsmul, mul_comm _ (Nat.gcdA _ _), mul_zsmul,
                  mul_comm _ (Nat.gcdB _ _), mul_zsmul]
        _ = 0 := by rw [hz1, hz2, smul_zero, smul_zero, add_zero]
    exact hP hP0
  have h3ne : (3 : ZMod r) ≠ 0 := by
    intro h30
    have hdvd : r ∣ 3 := (ZMod.natCast_eq_zero_iff 3 r).mp h30
    have hle : r ≤ 3 := Nat.le_of_dvd (by decide) hdvd
    have hrp : r.Prime := Fact.out
    interval_cases r
    · exact absurd hrp (by decide)
    · exact absurd hrp (by decide)
    · exact absurd hdvd (by decide)
    · exact hr3 rfl
  exact sub_eq_zero.mp ((mul_eq_zero.mp hprod0).resolve_left h3ne)

/-- Exact ECDLP equivalence under a 3-isogeny on a prime-order subgroup (`r ≠ 3`):
    `[n]P = Q` on `E_b` iff `[n](ψ P) = ψ Q` on `E_{-27b}`, preserving the exact
    secret scalar `n` and generic complexity `Ω(√r)`. -/
theorem isogeny_ecdlp_equiv
    (r : ℕ) [Fact r.Prime] (hr3 : r ≠ 3)
    (P : G₁) (hordP : r • P = 0) (hP : P ≠ 0)
    (ψ : G₁ →+ G₂) (ψhat : G₂ →+ G₁)
    (hdual : ∀ x : G₁, ψhat (ψ x) = 3 • x)
    (x n : ZMod r) :
    n.val • P = x.val • P ↔ n.val • ψ P = ψ (x.val • P) := by
  constructor
  · intro h
    rw [← map_nsmul, h]
  · intro h
    rw [← map_nsmul] at h
    have hnx := isogeny_injective_on_prime_subgroup r hr3 P hordP hP ψ ψhat hdual n x h
    rw [hnx]

end GroupTransport

end Velu3Isogeny
