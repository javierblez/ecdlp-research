import Mathlib.Tactic

/-!
# Eisenstein Integer Ring `ℤ[ω]` Unit Group, Norm Multiplicativity, and Conjugation (D-06)

Original Lean 4 + Mathlib formalization of the exact ring-theoretic identities
for Eisenstein integers `z = a + b*ω` (`ω^2 + ω + 1 = 0`) driving the `GLV`
endomorphism and `j = 0` CM arithmetic (`T-0104`):

1. `eis_norm_nonneg`: `N(a, b) = a^2 - a*b + b^2 ≥ 0` for all `a, b : ℤ`.
2. `eis_norm_eq_zero_iff`: `a^2 - a*b + b^2 = 0 ↔ a = 0 ∧ b = 0`.
3. `eis_norm_mul`: exact Brahmagupta-Eisenstein multiplicativity
   `N(z1 * z2) = N(z1) * N(z2)` over any `CommRing R`.
4. `eis_conj_mul_eq_norm`: `z * conj(z) = (N(z), 0)` and `conj(z1 * z2) = conj(z1) * conj(z2)`.
5. `eis_omega_order6`: multiplying by `ω = (0, 1)` satisfies `ω^2 + ω + 1 = 0`,
   `ω^3 = 1`, and `(-ω)^6 = 1` with `N(±1) = N(±ω) = N(±ω^2) = 1`.
6. `eis_unit_classification`: `a^2 - a*b + b^2 = 1` over `ℤ` holds if and only if
   `(a, b) ∈ {(1,0), (-1,0), (0,1), (0,-1), (1,1), (-1,-1)}` (exact 6-element unit group!).
-/

namespace EisensteinUnitNorm

/-- Eisenstein integer represented as `(a, b)` for `a + b*ω` (`ω^2 + ω + 1 = 0`). -/
def eisMul {R : Type*} [CommRing R] (x y : R × R) : R × R :=
  (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1 - x.2 * y.2)

/-- Eisenstein conjugation: `conj(a + b*ω) = (a - b) - b*ω`. -/
def eisConj {R : Type*} [CommRing R] (x : R × R) : R × R :=
  (x.1 - x.2, -x.2)

/-- Eisenstein norm `N(a + b*ω) = a^2 - a*b + b^2`. -/
def eisNorm {R : Type*} [CommRing R] (x : R × R) : R :=
  x.1 ^ 2 - x.1 * x.2 + x.2 ^ 2

/-- **1. Nonnegativity of the Eisenstein norm** over `ℤ`. -/
theorem eis_norm_nonneg (x : ℤ × ℤ) : 0 ≤ eisNorm x := by
  unfold eisNorm
  nlinarith [sq_nonneg (2 * x.1 - x.2), sq_nonneg x.2]

/-- **2. Positive-definiteness**: `N(x) = 0 ↔ x = (0, 0)`. -/
theorem eis_norm_eq_zero_iff (x : ℤ × ℤ) : eisNorm x = 0 ↔ x = (0, 0) := by
  unfold eisNorm
  constructor
  · intro h
    have hb2 : x.2 ^ 2 = 0 := by nlinarith [sq_nonneg (2 * x.1 - x.2), sq_nonneg x.2]
    have hb : x.2 = 0 := sq_eq_zero_iff.mp hb2
    have ha2 : x.1 ^ 2 = 0 := by rw [hb] at h; linarith
    have ha : x.1 = 0 := sq_eq_zero_iff.mp ha2
    exact Prod.ext ha hb
  · rintro rfl; ring

/-- **3. Exact norm multiplicativity** `N(x * y) = N(x) * N(y)` over any `CommRing R`. -/
theorem eis_norm_mul {R : Type*} [CommRing R] (x y : R × R) :
    eisNorm (eisMul x y) = eisNorm x * eisNorm y := by
  unfold eisNorm eisMul; ring

/-- **4. Conjugation product equals norm** and conjugation respects multiplication. -/
theorem eis_conj_mul_eq_norm {R : Type*} [CommRing R] (x y : R × R) :
    eisMul x (eisConj x) = (eisNorm x, 0) ∧
      eisConj (eisMul x y) = eisMul (eisConj x) (eisConj y) := by
  unfold eisMul eisConj eisNorm
  exact ⟨Prod.ext (by ring) (by ring), Prod.ext (by ring) (by ring)⟩

/-- **5. Primitive 6th root `-ω` and cube root `ω` identities**. -/
theorem eis_omega_order6 {R : Type*} [CommRing R] :
    let w : R × R := (0, 1)
    let w2 := eisMul w w
    let w3 := eisMul w2 w
    let u : R × R := (0, -1)
    let u2 := eisMul u u
    let u3 := eisMul u2 u
    let u6 := eisMul u3 u3
    (w2.1 + w.1 + 1 = 0 ∧ w2.2 + w.2 = 0) ∧ w3 = (1, 0) ∧ u6 = (1, 0) ∧
      eisNorm w = 1 ∧ eisNorm u = 1 := by
  dsimp only [eisMul, eisNorm]
  refine ⟨⟨by ring, by ring⟩, Prod.ext (by ring) (by ring), Prod.ext (by ring) (by ring),
    by ring, by ring⟩

/-- **6. Exact 6-element unit group of `ℤ[ω]`**: `N(a, b) = 1` iff `(a, b)` is one of the 6 units. -/
theorem eis_unit_classification (a b : ℤ) :
    eisNorm (a, b) = 1 ↔
      (a, b) = (1, 0) ∨ (a, b) = (-1, 0) ∨ (a, b) = (0, 1) ∨
      (a, b) = (0, -1) ∨ (a, b) = (1, 1) ∨ (a, b) = (-1, -1) := by
  unfold eisNorm
  constructor
  · intro h
    have hb_sq : b ^ 2 ≤ 1 := by nlinarith [sq_nonneg (2 * a - b)]
    have hb_vals : b = -1 ∨ b = 0 ∨ b = 1 := by
      have h1 : -1 ≤ b := by nlinarith
      have h2 : b ≤ 1 := by nlinarith
      omega
    rcases hb_vals with rfl | rfl | rfl
    · have ha : a = 0 ∨ a = -1 := by
        have hfac : a * (a + 1) = 0 := by linarith
        rcases mul_eq_zero.mp hfac with ha | ha <;> omega
      rcases ha with rfl | rfl <;> simp
    · have ha : a = 1 ∨ a = -1 := by
        have hfac : (a - 1) * (a + 1) = 0 := by linarith
        rcases mul_eq_zero.mp hfac with ha | ha <;> omega
      rcases ha with rfl | rfl <;> simp
    · have ha : a = 0 ∨ a = 1 := by
        have hfac : a * (a - 1) = 0 := by linarith
        rcases mul_eq_zero.mp hfac with ha | ha <;> omega
      rcases ha with rfl | rfl <;> simp
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> ring

end EisensteinUnitNorm