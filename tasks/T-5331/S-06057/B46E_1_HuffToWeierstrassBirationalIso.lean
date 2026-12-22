import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace B46E_1

def huffToW {F : Type*} [Field F] (a b x y : F) : F × F :=
  (a * b / (x * y), a * b * (a * x * y + b) / (x ^ 2 * y))

def wToHuff {F : Type*} [Field F] (a b u v : F) : F × F :=
  (b * (u + a ^ 2) / v, a * (u + b ^ 2) / v)

/-- Joye-Tibouchi-Vergnaud (CT-RSA 2010) Huff-to-Weierstrass Birational Isomorphism
    `a*x*(y^2 - 1) = b*y*(x^2 - 1) ↔ v^2 = u*(u + a^2)*(u + b^2)` & Exact `j`-Invariant. -/
theorem huff_weierstrass_birational_isomorphism {F : Type*} [Field F]
    (a b : F) (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ^ 2 ≠ b ^ 2) :
    (∀ x y : F, a * x * (y ^ 2 - 1) = b * y * (x ^ 2 - 1) → x ≠ 0 → y ≠ 0 →
      let (u, v) := huffToW a b x y
      v ^ 2 = u * (u + a ^ 2) * (u + b ^ 2) ∧
      (a * x * y + b ≠ 0 → wToHuff a b u v = (x, y))) ∧
    (∀ u v : F, v ^ 2 = u * (u + a ^ 2) * (u + b ^ 2) → v ≠ 0 →
      let (x, y) := wToHuff a b u v
      a * x * (y ^ 2 - 1) = b * y * (x ^ 2 - 1) ∧
      huffToW a b x y = (u, v)) ∧
    (let A := a ^ 2 * b ^ 2 - (a ^ 2 + b ^ 2) ^ 2 / 3
     let B := 2 * (a ^ 2 + b ^ 2) ^ 3 / 27 - a ^ 2 * b ^ 2 * (a ^ 2 + b ^ 2) / 3
     4 * A ^ 3 + 27 * B ^ 2 = -a ^ 4 * b ^ 4 * (a ^ 2 - b ^ 2) ^ 2 ∧
     1728 * (4 * A ^ 3) / (4 * A ^ 3 + 27 * B ^ 2) =
       256 * (a ^ 4 - a ^ 2 * b ^ 2 + b ^ 4) ^ 3 / (a ^ 4 * b ^ 4 * (a ^ 2 - b ^ 2) ^ 2)) := by
  have h27 : (27 : F) ≠ 0 := by rw [show (27 : F) = 3 ^ 3 by ring]; exact pow_ne_zero 3 h3
  have hab0 : a ^ 2 - b ^ 2 ≠ 0 := sub_ne_zero.mpr hab
  refine ⟨?_, ?_, ?_⟩
  · intro x y hon hx hy
    unfold huffToW; dsimp only
    have hkey : y * (a * x * y + b) = x * (b * x * y + a) := by
      calc y * (a * x * y + b) = (a * x * (y ^ 2 - 1)) + a * x + b * y := by ring
        _ = (b * y * (x ^ 2 - 1)) + a * x + b * y := by rw [hon]
        _ = x * (b * x * y + a) := by ring
    constructor
    · have hsq : y * (a * x * y + b) ^ 2 = x * (a * x * y + b) * (b * x * y + a) := by
        calc y * (a * x * y + b) ^ 2 = (y * (a * x * y + b)) * (a * x * y + b) := by ring
          _ = (x * (b * x * y + a)) * (a * x * y + b) := by rw [hkey]
          _ = x * (a * x * y + b) * (b * x * y + a) := by ring
      have hden : x ^ 4 * y ^ 3 ≠ 0 := mul_ne_zero (pow_ne_zero 4 hx) (pow_ne_zero 3 hy)
      apply mul_right_cancel₀ hden
      have hL : (a * b * (a * x * y + b) / (x ^ 2 * y)) ^ 2 * (x ^ 4 * y ^ 3) =
          a ^ 2 * b ^ 2 * (y * (a * x * y + b) ^ 2) := by field_simp [hx, hy]
      have hR : a * b / (x * y) * (a * b / (x * y) + a ^ 2) * (a * b / (x * y) + b ^ 2) * (x ^ 4 * y ^ 3) =
          a ^ 2 * b ^ 2 * (x * (a * x * y + b) * (b * x * y + a)) := by field_simp [hx, hy]; ring
      rw [hL, hR, hsq]
    · intro hne
      unfold wToHuff
      have hv : a * b * (a * x * y + b) / (x ^ 2 * y) ≠ 0 :=
        div_ne_zero (mul_ne_zero (mul_ne_zero ha hb) hne) (mul_ne_zero (pow_ne_zero 2 hx) hy)
      apply Prod.ext
      · field_simp [ha, hb, hx, hy, hne, hv]; ring
      · field_simp [ha, hb, hx, hy, hne, hv]
        calc x * (a + b * x * y) = x * (b * x * y + a) := by ring
          _ = y * (a * x * y + b) := hkey.symm
  · intro u v hon hv
    unfold wToHuff; dsimp only
    have hv2 : v ^ 2 ≠ 0 := pow_ne_zero 2 hv
    have hua : u + a ^ 2 ≠ 0 := fun h0 => hv2 (by rw [hon, h0]; ring)
    have hub : u + b ^ 2 ≠ 0 := fun h0 => hv2 (by rw [hon, h0]; ring)
    constructor
    · field_simp [hv]
      rw [hon]; ring
    · unfold huffToW
      apply Prod.ext
      · field_simp [ha, hb, hv, hua, hub]
        rw [hon]
      · field_simp [ha, hb, hv, hua, hub]
        rw [hon]; ring
  · dsimp only
    have hΔ : 4 * (a ^ 2 * b ^ 2 - (a ^ 2 + b ^ 2) ^ 2 / 3) ^ 3 +
        27 * (2 * (a ^ 2 + b ^ 2) ^ 3 / 27 - a ^ 2 * b ^ 2 * (a ^ 2 + b ^ 2) / 3) ^ 2 =
        -a ^ 4 * b ^ 4 * (a ^ 2 - b ^ 2) ^ 2 := by
      field_simp [h3, h27]; ring
    refine ⟨hΔ, ?_⟩
    rw [hΔ]
    have hden : -a ^ 4 * b ^ 4 * (a ^ 2 - b ^ 2) ^ 2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 4 ha)) (pow_ne_zero 4 hb)) (pow_ne_zero 2 hab0)
    have hden2 : a ^ 4 * b ^ 4 * (a ^ 2 - b ^ 2) ^ 2 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (pow_ne_zero 4 ha) (pow_ne_zero 4 hb)) (pow_ne_zero 2 hab0)
    field_simp [h3, h27, hden, hden2]; ring

end B46E_1
