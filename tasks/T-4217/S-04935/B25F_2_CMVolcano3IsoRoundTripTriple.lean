import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace B25F_2

def phi3Desc {F : Type*} [Field F] (c : F) (P : F × F) : F × F :=
  let d := P.1 - 2 * c
  (P.1 + 24 * c ^ 2 / d + 24 * c ^ 3 / d ^ 2,
   P.2 * (1 - 24 * c ^ 2 / d ^ 2 - 48 * c ^ 3 / d ^ 3))

def phi3Asc {F : Type*} [Field F] (c : F) (Q : F × F) : F × F :=
  let D := Q.1 + 6 * c
  ((Q.1 - 24 * c ^ 2 / D - 8 * c ^ 3 / D ^ 2) / 9,
   Q.2 * (1 + 24 * c ^ 2 / D ^ 2 + 16 * c ^ 3 / D ^ 3) / 27)

/-- Exact CM Volcano 3-Isogeny Round-Trip Duality Theorem (`φ̂_3 ∘ φ_3 = [3]`) over ANY `Field F` (`2, 3 ≠ 0`):
    composing the descending 3-isogeny `j = 0 → j = -12288000` with the ascending 3-isogeny
    `j = -12288000 → j = 0` yields EXACT affine tripling `[3](x, y)` on `E_{-2c^3}` in BOTH `x` and `y`! -/
theorem cm_volcano_3iso_roundtrip_eq_triple {F : Type*} [Field F] (c x y : F)
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0)
    (hx : x ≠ 0) (h3tor : x ^ 3 - 8 * c ^ 3 ≠ 0) :
    let Q := phi3Desc c (x, y)
    let R := phi3Asc c Q
    let x3 := ((x ^ 3 - 8 * c ^ 3) ^ 3 + 216 * c ^ 3 * x ^ 6) / (9 * x ^ 2 * (x ^ 3 - 8 * c ^ 3) ^ 2)
    let y3 := y * (x ^ 3 + 16 * c ^ 3) * ((x ^ 3 - 8 * c ^ 3) ^ 3 - 432 * c ^ 3 * x ^ 6) /
      (27 * x ^ 3 * (x ^ 3 - 8 * c ^ 3) ^ 3)
    (Q.1 + 6 * c = x * (x ^ 2 + 2 * c * x + 4 * c ^ 2) / (x - 2 * c) ^ 2) ∧
    (R = (x3, y3)) := by
  dsimp only
  have hfac : x ^ 3 - 8 * c ^ 3 = (x - 2 * c) * (x ^ 2 + 2 * c * x + 4 * c ^ 2) := by ring
  have hd : x - 2 * c ≠ 0 := fun h0 => h3tor (by rw [hfac, h0, zero_mul])
  have hq : x ^ 2 + 2 * c * x + 4 * c ^ 2 ≠ 0 := fun h0 => h3tor (by rw [hfac, h0, mul_zero])
  have h9 : (9 : F) ≠ 0 := by rw [show (9 : F) = 3 ^ 2 by ring]; exact pow_ne_zero 2 h3
  have h27 : (27 : F) ≠ 0 := by rw [show (27 : F) = 3 ^ 3 by ring]; exact pow_ne_zero 3 h3
  have hD : (phi3Desc c (x, y)).1 + 6 * c = x * (x ^ 2 + 2 * c * x + 4 * c ^ 2) / (x - 2 * c) ^ 2 := by
    unfold phi3Desc; dsimp only
    set d := x - 2 * c
    have hd' : d ≠ 0 := hd
    field_simp
    dsimp only [d]; ring
  have hDne : (phi3Desc c (x, y)).1 + 6 * c ≠ 0 := by
    rw [hD]; exact div_ne_zero (mul_ne_zero hx hq) (pow_ne_zero 2 hd)
  refine ⟨hD, ?_⟩
  unfold phi3Asc; dsimp only
  rw [hD]
  unfold phi3Desc; dsimp only
  set d := x - 2 * c
  have hd' : d ≠ 0 := hd
  set q := x ^ 2 + 2 * c * x + 4 * c ^ 2
  have hq' : q ≠ 0 := hq
  apply Prod.ext
  · rw [hfac]
    change ((x + 24 * c ^ 2 / d + 24 * c ^ 3 / d ^ 2) - 24 * c ^ 2 / (x * q / d ^ 2) -
        8 * c ^ 3 / (x * q / d ^ 2) ^ 2) / 9 =
      ((d * q) ^ 3 + 216 * c ^ 3 * x ^ 6) / (9 * x ^ 2 * (d * q) ^ 2)
    field_simp
    dsimp only [d, q]; ring
  · rw [hfac]
    change y * (1 - 24 * c ^ 2 / d ^ 2 - 48 * c ^ 3 / d ^ 3) *
        (1 + 24 * c ^ 2 / (x * q / d ^ 2) ^ 2 + 16 * c ^ 3 / (x * q / d ^ 2) ^ 3) / 27 =
      y * (x ^ 3 + 16 * c ^ 3) * ((d * q) ^ 3 - 432 * c ^ 3 * x ^ 6) / (27 * x ^ 3 * (d * q) ^ 3)
    field_simp
    dsimp only [d, q]; ring

end B25F_2
