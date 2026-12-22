import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace B49E_2

def jqToW {F : Type*} [Field F] (x y : F) : F × F :=
  let U := 2 * (y + 1) / x ^ 2
  (U, x * (U ^ 2 - 4) / 2)

def wToJq {F : Type*} [Field F] (a U V : F) : F × F :=
  (2 * V / (U ^ 2 - 4), (U ^ 2 + 4 * a * U + 4) / (U ^ 2 - 4))

/-- Explicit Birational Isomorphism Between Jacobi Quartic `y^2 = x^4 + 2*a*x^2 + 1` and Weierstrass
    Cubic `V^2 = (U + 2*a)*(U^2 - 4)` over ANY `Field F` (`2 ≠ 0`). -/
theorem jacobi_quartic_weierstrass_birational_iso {F : Type*} [Field F]
    (a : F) (h2 : (2 : F) ≠ 0) :
    (∀ x y : F, y ^ 2 = x ^ 4 + 2 * a * x ^ 2 + 1 → x ≠ 0 →
      let (U, V) := jqToW x y
      U ^ 2 - 4 ≠ 0 →
      V ^ 2 = (U + 2 * a) * (U ^ 2 - 4) ∧ wToJq a U V = (x, y)) ∧
    (∀ U V : F, V ^ 2 = (U + 2 * a) * (U ^ 2 - 4) → V ≠ 0 → U ^ 2 - 4 ≠ 0 →
      let (x, y) := wToJq a U V
      x ≠ 0 ∧ y ^ 2 = x ^ 4 + 2 * a * x ^ 2 + 1 ∧ jqToW x y = (U, V)) := by
  have h4 : (4 : F) ≠ 0 := by rw [show (4 : F) = 2 ^ 2 by ring]; exact pow_ne_zero 2 h2
  constructor
  · intro x y hon hx hU4
    set U := 2 * (y + 1) / x ^ 2
    have hU_sq : U ^ 2 - 4 = 4 * ((y + 1) ^ 2 - x ^ 4) / x ^ 4 := by
      dsimp only [U]; field_simp [hx]; ring
    have hU2a : U + 2 * a = 2 * (y + 1 + a * x ^ 2) / x ^ 2 := by
      dsimp only [U]; field_simp [hx]
    have hkey : (y + 1) ^ 2 - x ^ 4 = 2 * (y + 1 + a * x ^ 2) := by
      calc (y + 1) ^ 2 - x ^ 4 = y ^ 2 + 2 * y + 1 - x ^ 4 := by ring
        _ = (x ^ 4 + 2 * a * x ^ 2 + 1) + 2 * y + 1 - x ^ 4 := by rw [hon]
        _ = 2 * (y + 1 + a * x ^ 2) := by ring
    have hcurve : (x * (U ^ 2 - 4) / 2) ^ 2 = (U + 2 * a) * (U ^ 2 - 4) := by
      have hfactor : x ^ 2 * (U ^ 2 - 4) = 4 * (U + 2 * a) := by
        rw [hU_sq, hU2a, hkey]; field_simp [hx]
      calc (x * (U ^ 2 - 4) / 2) ^ 2 = (x ^ 2 * (U ^ 2 - 4)) * (U ^ 2 - 4) / 4 := by field_simp [h2, h4]; ring
        _ = (4 * (U + 2 * a)) * (U ^ 2 - 4) / 4 := by rw [hfactor]
        _ = (U + 2 * a) * (U ^ 2 - 4) := by field_simp [h4]
    refine ⟨hcurve, ?_⟩
    unfold wToJq; apply Prod.ext
    · dsimp only; field_simp [h2, hU4]
    · dsimp only
      have hnum : U ^ 2 + 4 * a * U + 4 = y * (U ^ 2 - 4) := by
        have h1 : x ^ 2 * (U ^ 2 - 4) = 4 * (U + 2 * a) := by
          rw [hU_sq, hU2a, hkey]; field_simp [hx]
        have h2' : U * x ^ 2 = 2 * (y + 1) := by
          dsimp only [U]; field_simp [hx]
        have hx2_ne : x ^ 2 ≠ 0 := pow_ne_zero 2 hx
        apply mul_right_cancel₀ hx2_ne
        calc (U ^ 2 + 4 * a * U + 4) * x ^ 2
            = (U * x ^ 2) * (U + 2 * a) + (2 * a * (U * x ^ 2) + 4 * x ^ 2) := by ring
          _ = (2 * (y + 1)) * (U + 2 * a) + (2 * a * (2 * (y + 1)) + 4 * x ^ 2) := by rw [h2']
          _ = 2 * y * (U + 2 * a) + 2 * (U + 2 * a) + 4 * a * y + 4 * a + 4 * x ^ 2 := by ring
          _ = 2 * y * (2 * (y + 1 + a * x ^ 2) / x ^ 2) + 2 * (2 * (y + 1 + a * x ^ 2) / x ^ 2) +
              4 * a * y + 4 * a + 4 * x ^ 2 := by rw [hU2a]
          _ = y * (x ^ 2 * (U ^ 2 - 4)) := by
                rw [hU_sq, hkey]; field_simp [hx]; ring_nf; rw [hon]; ring
          _ = y * (U ^ 2 - 4) * x ^ 2 := by ring
      rw [hnum]; field_simp [hU4]
  · intro U V hon hV hU4
    unfold wToJq; dsimp only
    have hx_ne : 2 * V / (U ^ 2 - 4) ≠ 0 := div_ne_zero (mul_ne_zero h2 hV) hU4
    refine ⟨hx_ne, ?_, ?_⟩
    · field_simp [hU4]; rw [hon]; ring
    · unfold jqToW; dsimp only
      have hU_rec : 2 * ((U ^ 2 + 4 * a * U + 4) / (U ^ 2 - 4) + 1) / (2 * V / (U ^ 2 - 4)) ^ 2 = U := by
        field_simp [h2, hV, hU4]; rw [hon]; ring
      apply Prod.ext
      · exact hU_rec
      · rw [hU_rec]; field_simp [h2, hU4]

end B49E_2
