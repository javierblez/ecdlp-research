import Mathlib

namespace J0Weil503

theorem no_root : ∀ t : ZMod 503, t ^ 2 + t + 1 ≠ 0 := by
  decide +kernel

instance : Fact (Nat.Prime 503) := ⟨by norm_num⟩

theorem norm_ne_zero (a b : ZMod 503) (hab : a ≠ 0 ∨ b ≠ 0) : a ^ 2 - a * b + b ^ 2 ≠ 0 := by
  intro h
  by_cases hb : b = 0
  · subst hb
    have : a ^ 2 = 0 := by simpa using h
    have ha : a = 0 := pow_eq_zero_iff (two_ne_zero) |>.mp this
    rcases hab with h1 | h1
    · exact h1 ha
    · exact h1 rfl
  · apply no_root (-a / b)
    field_simp
    linear_combination h

theorem norm_definite (a b : ZMod 503) (h : a ^ 2 - a * b + b ^ 2 = 0) : a = 0 ∧ b = 0 := by
  by_contra hc
  apply norm_ne_zero a b _ h
  by_cases ha : a = 0
  · right; intro hb; exact hc ⟨ha, hb⟩
  · left; exact ha

variable {G M : Type*} [AddCommGroup G] [Module (ZMod 503) G] [AddCommGroup M] [Module (ZMod 503) M]
variable (e : G →ₗ[ZMod 503] G →ₗ[ZMod 503] M) (he : ∀ P, e P P = 0)
variable (φ : G →ₗ[ZMod 503] G) (hφ : ∀ v, φ (φ v) + φ v + v = 0)
variable (hR : ∀ P Q, e (φ P) Q = e P (-(φ Q) - Q))

include he in
theorem antisymm (P Q : G) : e P Q = - e Q P := by
  have h := he (P + Q)
  simp only [map_add, LinearMap.add_apply, he, zero_add, add_zero] at h
  rw [eq_neg_iff_add_eq_zero, add_comm]
  exact h

include hφ in
theorem phi_sq (P : G) : φ (φ P) = -P - φ P := by
  have := hφ P
  rw [eq_sub_iff_add_eq, ← sub_eq_zero, ← this]; abel

include hφ hR in
theorem phi_isometry (P Q : G) : e (φ P) (φ Q) = e P Q := by
  rw [hR P (φ Q), phi_sq φ hφ Q]
  congr 1
  abel

include he hφ in
theorem verheul_self_pairing (P : G) (a b : ZMod 503) :
    e (a • P + b • φ P) (φ (a • P + b • φ P)) = (a ^ 2 - a * b + b ^ 2) • e P (φ P) := by
  have h2 := phi_sq φ hφ P
  have h3 := antisymm e he (φ P) P
  have hx : φ (a • P + b • φ P) = (-b) • P + (a - b) • φ P := by
    rw [map_add, map_smul, map_smul, h2]; module
  rw [hx]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, he, h3]
  module

theorem distortion_nondegenerate (a b : ZMod 503) (hab : a ≠ 0 ∨ b ≠ 0) :
    a ^ 2 - a * b + b ^ 2 ≠ 0 := norm_ne_zero a b hab

end J0Weil503
