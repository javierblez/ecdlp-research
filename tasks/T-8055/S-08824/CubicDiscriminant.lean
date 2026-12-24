import Mathlib

/-!
# T-8055 companion: short Weierstrass cubic repeated-root criterion and discriminant

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, or custom syntax) over a field `F` with
`2 ≠ 0` and `3 ≠ 0` for

`f(X) = X^3 + a X + b`, discriminant `Δ(a,b) = 4 a^3 + 27 b^2`.

Proved:

1. `cubic_eval`: `f.eval r = r^3 + a*r + b`;
2. `cubic_derivative` and `cubic_derivative_eval`:
   `f' = 3 X^2 + a` and `f'.eval r = 3 r^2 + a`;
3. `common_root_iff`: `r` is a common root of `f` and `f'` iff
   `r^3 + a r + b = 0` and `3 r^2 + a = 0`;
4. `disc_eq_zero_of_common_root`: existence of a common root forces
   `4 a^3 + 27 b^2 = 0`;
5. `explicit_root_common`: when `a ≠ 0` and `4 a^3 + 27 b^2 = 0`, the
   explicit element `r = -3 b / (2 a)` is a common root of `f` and `f'`;
6. `exists_common_root_iff_disc_eq_zero`: exact iff criterion
   `(∃ r, f.IsRoot r ∧ f'.IsRoot r) ↔ 4 a^3 + 27 b^2 = 0`;
7. `no_repeated_root_iff_disc_ne_zero`: nonvanishing of the discriminant
   iff there is no common root of `f` and `f'`.
-/

namespace CubicDiscriminant

open Polynomial

section ShortWeierstrass

variable {F : Type*} [Field F]

/-- Short Weierstrass cubic `f(X) = X^3 + a X + b`. -/
noncomputable def cubic (a b : F) : Polynomial F :=
  X ^ 3 + C a * X + C b

/-- Short Weierstrass cubic discriminant `4 a^3 + 27 b^2` (standard sign
convention for `y^2 = x^3 + a x + b`). -/
def disc (a b : F) : F :=
  4 * a ^ 3 + 27 * b ^ 2

/-- **Evaluation formula**: `f.eval r = r^3 + a*r + b`. -/
theorem cubic_eval (a b r : F) :
    (cubic a b).eval r = r ^ 3 + a * r + b := by
  dsimp only [cubic]
  simp [eval_add, eval_mul, eval_pow, eval_X]

/-- **Derivative formula**: `f'(X) = 3 X^2 + a`. -/
theorem cubic_derivative (a b : F) :
    derivative (cubic a b) = C 3 * X ^ 2 + C a := by
  dsimp only [cubic]
  simp [derivative_add, derivative_mul, derivative_pow, derivative_X]

/-- **Derivative evaluation formula**: `f'.eval r = 3 r^2 + a`. -/
theorem cubic_derivative_eval (a b r : F) :
    (derivative (cubic a b)).eval r = 3 * r ^ 2 + a := by
  rw [cubic_derivative]
  simp [eval_add, eval_mul, eval_pow, eval_X]

/-- **Common-root iff criterion**: `r` is a common root of `f` and `f'`
iff `r^3 + a r + b = 0` and `3 r^2 + a = 0`. -/
theorem common_root_iff (a b r : F) :
    (cubic a b).IsRoot r ∧ (derivative (cubic a b)).IsRoot r ↔
      r ^ 3 + a * r + b = 0 ∧ 3 * r ^ 2 + a = 0 := by
  rw [IsRoot.def, IsRoot.def, cubic_eval, cubic_derivative_eval]

/-- **Common root implies vanishing discriminant**: if `r` is a common root
of `f` and `f'`, then `4 a^3 + 27 b^2 = 0`. -/
theorem disc_eq_zero_of_common_root (a b r : F)
    (h : (cubic a b).IsRoot r ∧ (derivative (cubic a b)).IsRoot r) :
    disc a b = 0 := by
  rw [common_root_iff] at h
  rcases h with ⟨hf, hf'⟩
  have ha : a = -3 * r ^ 2 := by linear_combination hf'
  have hb : b = 2 * r ^ 3 := by linear_combination hf - r * hf'
  dsimp only [disc]
  rw [ha, hb]
  ring

/-- **Explicit repeated root when `a ≠ 0`**: for `a ≠ 0` and
`4 a^3 + 27 b^2 = 0`, the element `r = -3 b / (2 a)` is a common root of
`f` and `f'`. -/
theorem explicit_root_common (a b : F) (h2 : (2 : F) ≠ 0) (_h3 : (3 : F) ≠ 0)
    (ha : a ≠ 0) (hd : disc a b = 0) :
    let r : F := -(3 * b) / (2 * a)
    (cubic a b).IsRoot r ∧ (derivative (cubic a b)).IsRoot r := by
  intro r
  have h2a : 2 * a ≠ 0 := mul_ne_zero h2 ha
  have hd' : 4 * a ^ 3 + 27 * b ^ 2 = 0 := hd
  have hr_deriv : 3 * r ^ 2 + a = 0 := by
    dsimp only [r]
    field_simp [h2a, ha]
    linear_combination hd'
  have hr_eval : r ^ 3 + a * r + b = 0 := by
    dsimp only [r]
    field_simp [h2a, ha]
    linear_combination -b * hd'
  rw [common_root_iff]
  exact ⟨hr_eval, hr_deriv⟩

/-- **Exact repeated-root iff discriminant criterion**: `f` and `f'` have a
common root iff `4 a^3 + 27 b^2 = 0`. -/
theorem exists_common_root_iff_disc_eq_zero (a b : F)
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) :
    (∃ r : F, (cubic a b).IsRoot r ∧ (derivative (cubic a b)).IsRoot r) ↔
      disc a b = 0 := by
  constructor
  · rintro ⟨r, hr⟩
    exact disc_eq_zero_of_common_root a b r hr
  · intro hd
    by_cases ha : a = 0
    · have hb2 : b ^ 2 = 0 := by
        have hd2 : (27 : F) * b ^ 2 = 0 := by
          dsimp only [disc] at hd
          rw [ha] at hd
          simpa using hd
        have h27 : (27 : F) ≠ 0 := by
          have h3cube : (27 : F) = (3 : F) ^ 3 := by norm_num
          rw [h3cube]
          exact pow_ne_zero 3 h3
        exact (mul_eq_zero.mp hd2).resolve_left h27
      have hb : b = 0 := sq_eq_zero_iff.mp hb2
      refine ⟨0, ?_⟩
      rw [common_root_iff, ha, hb]
      norm_num
    · have h := explicit_root_common a b h2 h3 ha hd
      exact ⟨-(3 * b) / (2 * a), h⟩

/-- **No repeated root iff nonvanishing discriminant**:
`f` and `f'` have no common root iff `4 a^3 + 27 b^2 ≠ 0`. -/
theorem no_repeated_root_iff_disc_ne_zero (a b : F)
    (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) :
    (∀ r : F, ¬((cubic a b).IsRoot r ∧ (derivative (cubic a b)).IsRoot r)) ↔
      disc a b ≠ 0 := by
  have h := exists_common_root_iff_disc_eq_zero a b h2 h3
  constructor
  · intro hnr hz
    rcases h.mpr hz with ⟨r, hr⟩
    exact hnr r hr
  · intro hnz r hr
    exact hnz (h.mp ⟨r, hr⟩)

end ShortWeierstrass

end CubicDiscriminant
