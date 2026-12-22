import Mathlib

namespace J0Torsion587

theorem no_root : ∀ t : ZMod 587, t ^ 2 + t + 1 ≠ 0 := by
  decide +kernel

instance : Fact (Nat.Prime 587) := ⟨by norm_num⟩

theorem norm_definite : ∀ a b : ZMod 587, a ^ 2 - a * b + b ^ 2 = 0 → a = 0 ∧ b = 0 := by
  intro a b h
  by_cases hb : b = 0
  · subst hb
    refine ⟨?_, rfl⟩
    have : a ^ 2 = 0 := by simpa using h
    exact pow_eq_zero_iff (two_ne_zero) |>.mp this
  · exfalso
    apply no_root (-a / b)
    field_simp
    linear_combination h

def coord : Fin 6 → ZMod 587 × ZMod 587 :=
  ![(1, 0), (0, -1), (-1, -1), (-1, 0), (0, 1), (1, 1)]

theorem coord_injective : Function.Injective coord := by
  decide +kernel

variable {V : Type*} [AddCommGroup V] [Module (ZMod 587) V]
variable (φ : V →ₗ[ZMod 587] V) (hφ : ∀ v, φ (φ v) + φ v + v = 0)

include hφ

theorem lin_comb_zero {P : V} (a b : ZMod 587) (h : a • P + b • φ P = 0) : a = 0 ∧ b = 0 ∨ P = 0 := by
  by_cases hP : P = 0
  · exact Or.inr hP
  · left
    have h2 : φ (a • P + b • φ P) = 0 := by rw [h]; simp
    rw [map_add, map_smul, map_smul] at h2
    have hφφ : φ (φ P) = -P - φ P := by
      have := hφ P
      rw [eq_sub_iff_add_eq, ← sub_eq_zero]
      rw [← this]; abel
    rw [hφφ] at h2
    have key : (a ^ 2 - a * b + b ^ 2) • P = 0 := by
      have e1 : (a - b) • (a • P + b • φ P) - b • (a • φ P + b • (-P - φ P)) = (a ^ 2 - a * b + b ^ 2) • P := by
        simp only [smul_add, smul_neg, smul_sub, smul_smul]
        module
      rw [← e1, h]
      have h3 : a • φ P + b • (-P - φ P) = 0 := h2
      rw [h3]; simp
    have hn : a ^ 2 - a * b + b ^ 2 = 0 := by
      by_contra hne
      apply hP
      have := congrArg (fun x => (a ^ 2 - a * b + b ^ 2)⁻¹ • x) key
      simpa [smul_smul, inv_mul_cancel₀ hne] using this
    exact norm_definite a b hn

theorem lin_indep {P : V} (hP : P ≠ 0) (a b : ZMod 587) (h : a • P + b • φ P = 0) :
    a = 0 ∧ b = 0 := by
  rcases lin_comb_zero φ hφ a b h with h1 | h1
  · exact h1
  · exact absurd h1 hP

theorem no_eigenvector {P : V} (hP : P ≠ 0) (t : ZMod 587) : φ P ≠ t • P := by
  intro h
  have h2 : (-t) • P + (1 : ZMod 587) • φ P = 0 := by
    rw [h]; module
  have := (lin_indep φ hφ hP _ _ h2).2
  exact one_ne_zero this

theorem phi_sq (P : V) : φ (φ P) = -P - φ P := by
  have := hφ P
  rw [eq_sub_iff_add_eq, ← sub_eq_zero, ← this]; abel

theorem orbit_coord (P : V) (k : Fin 6) :
    ((-φ) ^ (k : ℕ)) P = (coord k).1 • P + (coord k).2 • φ P := by
  have h2 := phi_sq φ hφ
  fin_cases k <;>
    simp [coord, pow_succ, mul_apply_eq_comp, h2] <;> module

theorem orbit_injective {P : V} (hP : P ≠ 0) :
    Function.Injective (fun k : Fin 6 => ((-φ) ^ (k : ℕ)) P) := by
  intro i j h
  have h' : (coord i).1 • P + (coord i).2 • φ P = (coord j).1 • P + (coord j).2 • φ P := by
    have := h
    simp only [orbit_coord φ hφ] at this
    exact this
  have h0 : ((coord i).1 - (coord j).1) • P + ((coord i).2 - (coord j).2) • φ P = 0 := by
    calc ((coord i).1 - (coord j).1) • P + ((coord i).2 - (coord j).2) • φ P
        = ((coord i).1 • P + (coord i).2 • φ P) - ((coord j).1 • P + (coord j).2 • φ P) := by module
      _ = 0 := sub_eq_zero.mpr h'
  obtain ⟨h1, h2⟩ := lin_indep φ hφ hP _ _ h0
  exact coord_injective (Prod.ext (sub_eq_zero.mp h1) (sub_eq_zero.mp h2))

theorem orbit_closes (P : V) : ((-φ) ^ 6) P = P := by
  have h2 := phi_sq φ hφ
  simp [pow_succ, mul_apply_eq_comp, h2]
  module

end J0Torsion587
