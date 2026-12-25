import Mathlib.Tactic

namespace ECDLP.R1070

/-- Unified twisted Edwards addition x-coordinate. -/
def edAddX {F : Type*} [Field F] (d x1 y1 x2 y2 : F) : F :=
  (x1 * y2 + y1 * x2) / (1 + d * x1 * x2 * y1 * y2)

/-- Unified twisted Edwards addition y-coordinate. -/
def edAddY {F : Type*} [Field F] (a d x1 y1 x2 y2 : F) : F :=
  (y1 * y2 - a * x1 * x2) / (1 - d * x1 * x2 * y1 * y2)

/-- Master CommRing identity (plus sign): if a = s^2, both points lie on E_{a,d},
eps^2 = 1, and d*x1*x2*y1*y2 = eps, then (s*x2 + eps*y2)^2 = d*(x2*y2*(s*x1 + y1))^2. -/
theorem ed_complete_plus_identity {R : Type*} [CommRing R]
    {a d s x1 y1 x2 y2 eps : R}
    (ha : a = s ^ 2)
    (h1 : a * x1 ^ 2 + y1 ^ 2 = 1 + d * x1 ^ 2 * y1 ^ 2)
    (h2 : a * x2 ^ 2 + y2 ^ 2 = 1 + d * x2 ^ 2 * y2 ^ 2)
    (heps2 : eps ^ 2 = 1)
    (hprod : d * x1 * x2 * y1 * y2 = eps) :
    (s * x2 + eps * y2) ^ 2 = d * (x2 * y2 * (s * x1 + y1)) ^ 2 := by
  have h1' : s ^ 2 * x1 ^ 2 + y1 ^ 2 = 1 + d * x1 ^ 2 * y1 ^ 2 := by
    rw [← ha]
    exact h1
  have h2' : s ^ 2 * x2 ^ 2 + y2 ^ 2 = 1 + d * x2 ^ 2 * y2 ^ 2 := by
    rw [← ha]
    exact h2
  calc
    (s * x2 + eps * y2) ^ 2
        = s ^ 2 * x2 ^ 2 + eps ^ 2 * y2 ^ 2 + 2 * eps * s * x2 * y2 := by ring
    _ = (s ^ 2 * x2 ^ 2 + y2 ^ 2) + 2 * eps * s * x2 * y2 := by rw [heps2]; ring
    _ = (1 + d * x2 ^ 2 * y2 ^ 2) + 2 * eps * s * x2 * y2 := by rw [h2']
    _ = (eps ^ 2 + d * x2 ^ 2 * y2 ^ 2) + 2 * eps * s * x2 * y2 := by rw [heps2]
    _ = ((d * x1 * x2 * y1 * y2) ^ 2 + d * x2 ^ 2 * y2 ^ 2) +
          2 * (d * x1 * x2 * y1 * y2) * s * x2 * y2 := by rw [← hprod]
    _ = d * x2 ^ 2 * y2 ^ 2 * (1 + d * x1 ^ 2 * y1 ^ 2) +
          2 * d * s * x1 * y1 * x2 ^ 2 * y2 ^ 2 := by ring
    _ = d * x2 ^ 2 * y2 ^ 2 * (s ^ 2 * x1 ^ 2 + y1 ^ 2) +
          2 * d * s * x1 * y1 * x2 ^ 2 * y2 ^ 2 := by rw [← h1']
    _ = d * (x2 * y2 * (s * x1 + y1)) ^ 2 := by ring

/-- Master CommRing identity (minus sign): if a = s^2, both points lie on E_{a,d},
eps^2 = 1, and d*x1*x2*y1*y2 = eps, then (s*x2 - eps*y2)^2 = d*(x2*y2*(s*x1 - y1))^2. -/
theorem ed_complete_minus_identity {R : Type*} [CommRing R]
    {a d s x1 y1 x2 y2 eps : R}
    (ha : a = s ^ 2)
    (h1 : a * x1 ^ 2 + y1 ^ 2 = 1 + d * x1 ^ 2 * y1 ^ 2)
    (h2 : a * x2 ^ 2 + y2 ^ 2 = 1 + d * x2 ^ 2 * y2 ^ 2)
    (heps2 : eps ^ 2 = 1)
    (hprod : d * x1 * x2 * y1 * y2 = eps) :
    (s * x2 - eps * y2) ^ 2 = d * (x2 * y2 * (s * x1 - y1)) ^ 2 := by
  have h1' : s ^ 2 * x1 ^ 2 + y1 ^ 2 = 1 + d * x1 ^ 2 * y1 ^ 2 := by
    rw [← ha]
    exact h1
  have h2' : s ^ 2 * x2 ^ 2 + y2 ^ 2 = 1 + d * x2 ^ 2 * y2 ^ 2 := by
    rw [← ha]
    exact h2
  calc
    (s * x2 - eps * y2) ^ 2
        = s ^ 2 * x2 ^ 2 + eps ^ 2 * y2 ^ 2 - 2 * eps * s * x2 * y2 := by ring
    _ = (s ^ 2 * x2 ^ 2 + y2 ^ 2) - 2 * eps * s * x2 * y2 := by rw [heps2]; ring
    _ = (1 + d * x2 ^ 2 * y2 ^ 2) - 2 * eps * s * x2 * y2 := by rw [h2']
    _ = (eps ^ 2 + d * x2 ^ 2 * y2 ^ 2) - 2 * eps * s * x2 * y2 := by rw [heps2]
    _ = ((d * x1 * x2 * y1 * y2) ^ 2 + d * x2 ^ 2 * y2 ^ 2) -
          2 * (d * x1 * x2 * y1 * y2) * s * x2 * y2 := by rw [← hprod]
    _ = d * x2 ^ 2 * y2 ^ 2 * (1 + d * x1 ^ 2 * y1 ^ 2) -
          2 * d * s * x1 * y1 * x2 ^ 2 * y2 ^ 2 := by ring
    _ = d * x2 ^ 2 * y2 ^ 2 * (s ^ 2 * x1 ^ 2 + y1 ^ 2) -
          2 * d * s * x1 * y1 * x2 ^ 2 * y2 ^ 2 := by rw [← h1']
    _ = d * (x2 * y2 * (s * x1 - y1)) ^ 2 := by ring

/-- Unified completeness lemma valid over ANY field F (including characteristic 2):
if a = s^2, d is non-square in F, both points lie on E_{a,d}, and eps^2 = 1,
then d * x1 * x2 * y1 * y2 ≠ eps. -/
theorem ed_prod_ne_of_sq_one {F : Type*} [Field F]
    {a d s x1 y1 x2 y2 eps : F}
    (ha : a = s ^ 2) (hd : ∀ t : F, t ^ 2 ≠ d)
    (h1 : a * x1 ^ 2 + y1 ^ 2 = 1 + d * x1 ^ 2 * y1 ^ 2)
    (h2 : a * x2 ^ 2 + y2 ^ 2 = 1 + d * x2 ^ 2 * y2 ^ 2)
    (heps2 : eps ^ 2 = 1) :
    d * x1 * x2 * y1 * y2 ≠ eps := by
  intro hprod
  have heps_ne : eps ≠ 0 := by
    intro h0
    rw [h0] at heps2
    norm_num at heps2
  have hprod_ne : d * x1 * x2 * y1 * y2 ≠ 0 := by
    rw [hprod]
    exact heps_ne
  have hx1 : x1 ≠ 0 := by
    intro h0
    apply hprod_ne
    simp [h0]
  have hx2 : x2 ≠ 0 := by
    intro h0
    apply hprod_ne
    simp [h0]
  have hy1 : y1 ≠ 0 := by
    intro h0
    apply hprod_ne
    simp [h0]
  have hy2 : y2 ≠ 0 := by
    intro h0
    apply hprod_ne
    simp [h0]
  by_cases hplus : s * x1 + y1 = 0
  · by_cases hminus : s * x1 - y1 = 0
    · -- Both s*x1 + y1 = 0 and s*x1 - y1 = 0 imply 2*y1 = 0, so char(F) = 2 and 1 + d*(x1*y1)^2 = 0
      have h2y1 : 2 * y1 = 0 := by linear_combination hplus - hminus
      have h2zero : (2 : F) = 0 := (mul_eq_zero.mp h2y1).resolve_right hy1
      have hsq : d * (x1 * y1) ^ 2 = 1 := by
        linear_combination -h1 + x1 ^ 2 * ha + (s * x1 - y1) * hplus + (y1 ^ 2 - 1) * h2zero
      have hxy : x1 * y1 ≠ 0 := mul_ne_zero hx1 hy1
      apply hd ((x1 * y1)⁻¹)
      have hinv : ((x1 * y1)⁻¹) ^ 2 * (x1 * y1) ^ 2 = 1 := by
        rw [← mul_pow, inv_mul_cancel₀ hxy, one_pow]
      have hcancel : ((x1 * y1)⁻¹) ^ 2 * (x1 * y1) ^ 2 = d * (x1 * y1) ^ 2 := by
        rw [hinv, hsq]
      exact mul_right_cancel₀ (pow_ne_zero 2 hxy) hcancel
    · have hden : x2 * y2 * (s * x1 - y1) ≠ 0 :=
        mul_ne_zero (mul_ne_zero hx2 hy2) hminus
      have hid := ed_complete_minus_identity ha h1 h2 heps2 hprod
      apply hd ((s * x2 - eps * y2) / (x2 * y2 * (s * x1 - y1)))
      rw [div_pow, hid]
      exact mul_div_cancel_right₀ d (pow_ne_zero 2 hden)
  · have hden : x2 * y2 * (s * x1 + y1) ≠ 0 :=
      mul_ne_zero (mul_ne_zero hx2 hy2) hplus
    have hid := ed_complete_plus_identity ha h1 h2 heps2 hprod
    apply hd ((s * x2 + eps * y2) / (x2 * y2 * (s * x1 + y1)))
    rw [div_pow, hid]
    exact mul_div_cancel_right₀ d (pow_ne_zero 2 hden)

/-- Reduction contract ECDLP.R1070.H2: for any field F and a, d, s, x1, y1, x2, y2 ∈ F
with a = s^2, ∀ t, t^2 ≠ d, and both points on E_{a,d}, both unified-addition
denominators are strictly nonzero:
1 + d*x1*x2*y1*y2 ≠ 0 and 1 - d*x1*x2*y1*y2 ≠ 0. -/
theorem H2 {F : Type*} [Field F] (a d s x1 y1 x2 y2 : F)
    (ha : a = s ^ 2) (hd : ∀ t : F, t ^ 2 ≠ d)
    (h1 : a * x1 ^ 2 + y1 ^ 2 = 1 + d * x1 ^ 2 * y1 ^ 2)
    (h2 : a * x2 ^ 2 + y2 ^ 2 = 1 + d * x2 ^ 2 * y2 ^ 2) :
    1 + d * x1 * x2 * y1 * y2 ≠ 0 ∧ 1 - d * x1 * x2 * y1 * y2 ≠ 0 := by
  constructor
  · have hne := ed_prod_ne_of_sq_one ha hd h1 h2 (eps := -1) (by ring)
    intro h0
    apply hne
    linear_combination h0
  · have hne := ed_prod_ne_of_sq_one ha hd h1 h2 (eps := 1) (by ring)
    intro h0
    apply hne
    linear_combination -h0

/-- Unconditional CommRing polynomial closure identity for unified twisted Edwards addition. -/
theorem edAdd_poly_closure {R : Type*} [CommRing R] {a d x1 y1 x2 y2 : R}
    (h1 : a * x1 ^ 2 + y1 ^ 2 = 1 + d * x1 ^ 2 * y1 ^ 2)
    (h2 : a * x2 ^ 2 + y2 ^ 2 = 1 + d * x2 ^ 2 * y2 ^ 2) :
    a * (x1 * y2 + y1 * x2) ^ 2 * (1 - d * x1 * x2 * y1 * y2) ^ 2 +
      (y1 * y2 - a * x1 * x2) ^ 2 * (1 + d * x1 * x2 * y1 * y2) ^ 2 =
    (1 + d * x1 * x2 * y1 * y2) ^ 2 * (1 - d * x1 * x2 * y1 * y2) ^ 2 +
      d * (x1 * y2 + y1 * x2) ^ 2 * (y1 * y2 - a * x1 * x2) ^ 2 := by
  have hmid :
      a * (x1 * y2 + y1 * x2) ^ 2 * (1 - d * x1 * x2 * y1 * y2) ^ 2 +
        (y1 * y2 - a * x1 * x2) ^ 2 * (1 + d * x1 * x2 * y1 * y2) ^ 2 -
        ((1 + d * x1 * x2 * y1 * y2) ^ 2 * (1 - d * x1 * x2 * y1 * y2) ^ 2 +
          d * (x1 * y2 + y1 * x2) ^ 2 * (y1 * y2 - a * x1 * x2) ^ 2) =
      (1 + (d * x1 * x2 * y1 * y2) ^ 2) * (a * x1 ^ 2 + y1 ^ 2) * (a * x2 ^ 2 + y2 ^ 2) -
        (1 - (d * x1 * x2 * y1 * y2) ^ 2) ^ 2 -
        d * x1 ^ 2 * y1 ^ 2 * (a * x2 ^ 2 + y2 ^ 2) ^ 2 -
        d * x2 ^ 2 * y2 ^ 2 * (a * x1 ^ 2 + y1 ^ 2) ^ 2 := by
    ring
  rw [h1, h2] at hmid
  linear_combination hmid

/-- Complete unified addition soundness: when a = s^2 and d is non-square in F,
(edAddX, edAddY) ALWAYS lies on E_{a,d} with no exceptional cases. -/
theorem edAdd_complete_soundness {F : Type*} [Field F] (a d s x1 y1 x2 y2 : F)
    (ha : a = s ^ 2) (hd : ∀ t : F, t ^ 2 ≠ d)
    (h1 : a * x1 ^ 2 + y1 ^ 2 = 1 + d * x1 ^ 2 * y1 ^ 2)
    (h2 : a * x2 ^ 2 + y2 ^ 2 = 1 + d * x2 ^ 2 * y2 ^ 2) :
    a * edAddX d x1 y1 x2 y2 ^ 2 + edAddY a d x1 y1 x2 y2 ^ 2 =
      1 + d * edAddX d x1 y1 x2 y2 ^ 2 * edAddY a d x1 y1 x2 y2 ^ 2 := by
  rcases H2 a d s x1 y1 x2 y2 ha hd h1 h2 with ⟨hp, hm⟩
  unfold edAddX edAddY
  have hpoly := edAdd_poly_closure h1 h2
  set D1 := 1 + d * x1 * x2 * y1 * y2
  set D2 := 1 - d * x1 * x2 * y1 * y2
  have hD12 : D1 ^ 2 * D2 ^ 2 ≠ 0 := mul_ne_zero (pow_ne_zero 2 hp) (pow_ne_zero 2 hm)
  apply mul_right_cancel₀ hD12
  have hL : (a * ((x1 * y2 + y1 * x2) / D1) ^ 2 + ((y1 * y2 - a * x1 * x2) / D2) ^ 2) *
      (D1 ^ 2 * D2 ^ 2) =
      a * (x1 * y2 + y1 * x2) ^ 2 * D2 ^ 2 + (y1 * y2 - a * x1 * x2) ^ 2 * D1 ^ 2 := by
    field_simp [hp, hm]
  have hR : (1 + d * ((x1 * y2 + y1 * x2) / D1) ^ 2 * ((y1 * y2 - a * x1 * x2) / D2) ^ 2) *
      (D1 ^ 2 * D2 ^ 2) =
      D1 ^ 2 * D2 ^ 2 + d * (x1 * y2 + y1 * x2) ^ 2 * (y1 * y2 - a * x1 * x2) ^ 2 := by
    field_simp [hp, hm]
  rw [hL, hR]
  exact hpoly

/-- Identity element law: adding (0, 1) on the left returns (x, y). -/
theorem edAdd_zero_left {F : Type*} [Field F] (a d x y : F) :
    edAddX d 0 1 x y = x ∧ edAddY a d 0 1 x y = y := by
  unfold edAddX edAddY
  simp

/-- Commutativity of the unified twisted Edwards addition law. -/
theorem edAdd_comm {F : Type*} [Field F] (a d x1 y1 x2 y2 : F) :
    edAddX d x1 y1 x2 y2 = edAddX d x2 y2 x1 y1 ∧
    edAddY a d x1 y1 x2 y2 = edAddY a d x2 y2 x1 y1 := by
  unfold edAddX edAddY
  constructor <;> ring

/-- Inverse element law: adding (x, y) and (-x, y) returns (0, 1) whenever 1 + d*x^2*y^2 ≠ 0. -/
theorem edAdd_neg_right {F : Type*} [Field F] (a d x y : F)
    (hcurve : a * x ^ 2 + y ^ 2 = 1 + d * x ^ 2 * y ^ 2)
    (hden : 1 + d * x ^ 2 * y ^ 2 ≠ 0) :
    edAddX d x y (-x) y = 0 ∧ edAddY a d x y (-x) y = 1 := by
  unfold edAddX edAddY
  constructor
  · have hnum : x * y + y * -x = 0 := by ring
    rw [hnum, zero_div]
  · have hnum : y * y - a * x * -x = a * x ^ 2 + y ^ 2 := by ring
    have hden' : 1 - d * x * -x * y * y = 1 + d * x ^ 2 * y ^ 2 := by ring
    rw [hnum, hden', hcurve, div_self hden]

/-- Sharpness of the non-square hypothesis on d: over ℚ, the nonsingular twisted Edwards curve
a = 1 = 1^2, d = 625/49 = (25/7)^2 (a ≠ d) has the rational point (1/5, 7/5) whose doubling
causes the denominator 1 - d*x^2*y^2 to vanish. -/
theorem ed_incomplete_when_d_square :
    let a : ℚ := 1
    let d : ℚ := 625 / 49
    let x : ℚ := 1 / 5
    let y : ℚ := 7 / 5
    a ≠ d ∧ d = (25 / 7 : ℚ) ^ 2 ∧
      a * x ^ 2 + y ^ 2 = 1 + d * x ^ 2 * y ^ 2 ∧
      1 - d * x * x * y * y = 0 := by
  norm_num

end ECDLP.R1070
