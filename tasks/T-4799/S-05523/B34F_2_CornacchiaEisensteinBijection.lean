import Mathlib.Tactic.Ring

namespace B34F_2

def cornToEis (ty : ℤ × ℤ) : ℤ × ℤ := ((ty.1 + ty.2) / 2, ty.2)
def eisToCorn (ab : ℤ × ℤ) : ℤ × ℤ := (2 * ab.1 - ab.2, ab.2)

/-- Exact Bijection Between `j = 0` Cornacchia Equation `4*p = t^2 + 3*y^2` and Eisenstein Norm
    Representation `p = a^2 - a*b + b^2` over `ℤ`. -/
theorem cornacchia_eisenstein_exact_bijection :
    (∀ p : ℤ, (∃ t y : ℤ, 4 * p = t ^ 2 + 3 * y ^ 2) ↔ (∃ a b : ℤ, p = a ^ 2 - a * b + b ^ 2)) ∧
    (∀ a b : ℤ, cornToEis (eisToCorn (a, b)) = (a, b)) ∧
    (∀ p t y : ℤ, 4 * p = t ^ 2 + 3 * y ^ 2 →
      eisToCorn (cornToEis (t, y)) = (t, y) ∧ p % 3 ≠ 2) := by
  have hpar : ∀ p t y : ℤ, 4 * p = t ^ 2 + 3 * y ^ 2 → (t + y) % 2 = 0 := by
    intro p t y h
    have ht : ∃ qt, t = 2 * qt ∨ t = 2 * qt + 1 := ⟨t / 2, by omega⟩
    have hy : ∃ qy, y = 2 * qy ∨ y = 2 * qy + 1 := ⟨y / 2, by omega⟩
    rcases ht with ⟨qt, rfl | rfl⟩ <;> rcases hy with ⟨qy, rfl | rfl⟩
    · omega
    · exfalso
      have h1 : (2 * qt) ^ 2 + 3 * (2 * qy + 1) ^ 2 = 2 * (2 * qt ^ 2 + 6 * qy ^ 2 + 6 * qy + 1) + 1 := by ring
      rw [h1] at h; omega
    · exfalso
      have h1 : (2 * qt + 1) ^ 2 + 3 * (2 * qy) ^ 2 = 2 * (2 * qt ^ 2 + 2 * qt + 6 * qy ^ 2) + 1 := by ring
      rw [h1] at h; omega
    · omega
  refine ⟨?_, ?_, ?_⟩
  · intro p
    constructor
    · rintro ⟨t, y, h⟩
      have h2 := hpar p t y h
      set a := (t + y) / 2
      refine ⟨a, y, ?_⟩
      have ht : t = 2 * a - y := by omega
      have h4 : 4 * p = 4 * (a ^ 2 - a * y + y ^ 2) := by
        rw [h, ht]; ring
      omega
    · rintro ⟨a, b, rfl⟩
      exact ⟨2 * a - b, b, by ring⟩
  · intro a b
    unfold cornToEis eisToCorn; dsimp only
    apply Prod.ext <;> omega
  · intro p t y h
    have h2 := hpar p t y h
    constructor
    · unfold eisToCorn cornToEis; dsimp only; apply Prod.ext <;> omega
    · have ht3 : ∃ qt, t = 3 * qt ∨ t = 3 * qt + 1 ∨ t = 3 * qt + 2 := ⟨t / 3, by omega⟩
      rcases ht3 with ⟨qt, rfl | rfl | rfl⟩
      · have h1 : (3 * qt) ^ 2 + 3 * y ^ 2 = 3 * (3 * qt ^ 2 + y ^ 2) := by ring
        rw [h1] at h; omega
      · have h1 : (3 * qt + 1) ^ 2 + 3 * y ^ 2 = 3 * (3 * qt ^ 2 + 2 * qt + y ^ 2) + 1 := by ring
        rw [h1] at h; omega
      · have h1 : (3 * qt + 2) ^ 2 + 3 * y ^ 2 = 3 * (3 * qt ^ 2 + 4 * qt + 1 + y ^ 2) + 1 := by ring
        rw [h1] at h; omega

end B34F_2
