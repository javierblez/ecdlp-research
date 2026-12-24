import Mathlib

/-!
# T-8114 companion: quadratic polynomial factorization, Vieta relations, and discriminant criterion

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, or custom syntax) over a field `F` with
`2 ≠ 0` for `q(X) = a X^2 + b X + c` with `a ≠ 0`:

1. `quad_eval` and `quad_derivative_eval`: evaluation and derivative formulas;
2. `vieta_of_two_roots`: if `r1 ≠ r2` are roots of `q`, then
   `r1 + r2 = -b/a` and `r1 * r2 = c/a`;
3. `quad_factorization`: if `r1 + r2 = -b/a` and `r1 * r2 = c/a`, then
   `q = C a * (X - C r1) * (X - C r2)`;
4. `quad_root_iff_square`: `q.eval r = 0 ↔ (2*a*r + b)^2 = b^2 - 4*a*c`;
5. `quad_double_root_explicit`: when `b^2 - 4*a*c = 0`, `r = -b/(2*a)` is a
   common root of `q` and `q'`;
6. `quad_double_root_iff_disc_zero`: common root of `q` and `q'` iff
   `b^2 - 4*a*c = 0`.
-/

namespace QuadraticFormula

open Polynomial

section Quadratic

variable {F : Type*} [Field F]

/-- Quadratic polynomial `q(X) = a X^2 + b X + c`. -/
noncomputable def quad (a b c : F) : Polynomial F :=
  C a * X ^ 2 + C b * X + C c

/-- Evaluation formula for `q(X) = a X^2 + b X + c`. -/
theorem quad_eval (a b c r : F) :
    (quad a b c).eval r = a * r ^ 2 + b * r + c := by
  dsimp only [quad]
  simp [eval_add, eval_mul, eval_pow, eval_X]

/-- Derivative evaluation formula `q'(r) = 2*a*r + b`. -/
theorem quad_derivative_eval (a b c r : F) :
    (derivative (quad a b c)).eval r = 2 * a * r + b := by
  dsimp only [quad]
  simp [derivative_add, derivative_mul, derivative_pow, derivative_X]
  ring

/-- **Vieta relations** for two distinct roots `r1 ≠ r2` of `q` with `a ≠ 0`:
`r1 + r2 = -b/a` and `r1 * r2 = c/a`. -/
theorem vieta_of_two_roots (a b c r1 r2 : F) (ha : a ≠ 0) (hne : r1 ≠ r2)
    (h1 : (quad a b c).eval r1 = 0) (h2 : (quad a b c).eval r2 = 0) :
    r1 + r2 = -b / a ∧ r1 * r2 = c / a := by
  rw [quad_eval] at h1 h2
  have hdiff : (r1 - r2) * (a * (r1 + r2) + b) = 0 := by
    linear_combination h1 - h2
  have hne_diff : r1 - r2 ≠ 0 := sub_ne_zero.mpr hne
  have hlin : a * (r1 + r2) + b = 0 :=
    (mul_eq_zero.mp hdiff).resolve_left hne_diff
  have hsum : r1 + r2 = -b / a := by
    field_simp [ha]
    linear_combination hlin
  have hprod : r1 * r2 = c / a := by
    field_simp [ha]
    linear_combination -h1 + r1 * hlin
  exact ⟨hsum, hprod⟩

/-- **Quadratic factorization**: if `r1 + r2 = -b/a` and `r1 * r2 = c/a`
with `a ≠ 0`, then `q = C a * (X - C r1) * (X - C r2)`. -/
theorem quad_factorization (a b c r1 r2 : F) (ha : a ≠ 0)
    (hsum : r1 + r2 = -b / a) (hprod : r1 * r2 = c / a) :
    quad a b c = C a * (X - C r1) * (X - C r2) := by
  have hb : b = -a * (r1 + r2) := by
    rw [hsum]
    field_simp [ha]
  have hc : c = a * (r1 * r2) := by
    rw [hprod]
    field_simp [ha]
  dsimp only [quad]
  rw [hb, hc]
  simp only [map_neg, map_mul, map_add]
  ring

/-- **Quadratic root criterion**: for `a ≠ 0` and `2 ≠ 0`,
`q(r) = 0 ↔ (2*a*r + b)^2 = b^2 - 4*a*c`. -/
theorem quad_root_iff_square (a b c r : F) (ha : a ≠ 0) (h2 : (2 : F) ≠ 0) :
    (quad a b c).eval r = 0 ↔ (2 * a * r + b) ^ 2 = b ^ 2 - 4 * a * c := by
  have h4 : (4 : F) = 2 * 2 := by norm_num
  have h4a : 4 * a ≠ 0 := by
    rw [h4]
    exact mul_ne_zero (mul_ne_zero h2 h2) ha
  have hident : (2 * a * r + b) ^ 2 - (b ^ 2 - 4 * a * c) =
      4 * a * (a * r ^ 2 + b * r + c) := by ring
  constructor
  · intro h
    rw [quad_eval] at h
    linear_combination 4 * a * h
  · intro hsq
    rw [quad_eval]
    have hprod : 4 * a * (a * r ^ 2 + b * r + c) = 0 := by
      linear_combination hsq
    exact (mul_eq_zero.mp hprod).resolve_left h4a

/-- **Explicit double root**: if `a ≠ 0`, `2 ≠ 0`, and `b^2 - 4*a*c = 0`,
then `r = -b/(2*a)` is both a root of `q` and a root of `q'`. -/
theorem quad_double_root_explicit (a b c : F) (ha : a ≠ 0) (h2 : (2 : F) ≠ 0)
    (hd : b ^ 2 - 4 * a * c = 0) :
    let r : F := -b / (2 * a)
    (quad a b c).eval r = 0 ∧ (derivative (quad a b c)).eval r = 0 := by
  intro r
  have h2a : 2 * a ≠ 0 := mul_ne_zero h2 ha
  have hr_der : 2 * a * r + b = 0 := by
    dsimp only [r]
    field_simp [h2a]
    ring
  have hr_eval : a * r ^ 2 + b * r + c = 0 := by
    have hsq : (2 * a * r + b) ^ 2 = b ^ 2 - 4 * a * c := by
      rw [hr_der]
      simpa [zero_pow two_ne_zero] using hd.symm
    have hge := (quad_root_iff_square a b c r ha h2).mpr hsq
    rwa [quad_eval] at hge
  rw [quad_eval, quad_derivative_eval]
  exact ⟨hr_eval, hr_der⟩

/-- **Double-root iff discriminant zero**: for `a ≠ 0` and `2 ≠ 0`, `q` has
a common root with `q'` iff `b^2 - 4*a*c = 0`. -/
theorem quad_double_root_iff_disc_zero (a b c : F) (ha : a ≠ 0)
    (h2 : (2 : F) ≠ 0) :
    (∃ r : F, (quad a b c).eval r = 0 ∧ (derivative (quad a b c)).eval r = 0) ↔
      b ^ 2 - 4 * a * c = 0 := by
  constructor
  · rintro ⟨r, hr, hrd⟩
    rw [quad_eval] at hr
    rw [quad_derivative_eval] at hrd
    have hident : (2 * a * r + b) ^ 2 - (b ^ 2 - 4 * a * c) =
        4 * a * (a * r ^ 2 + b * r + c) := by ring
    have hsq : (2 * a * r + b) ^ 2 = 0 := by
      rw [hrd]
      ring
    rw [hr] at hident
    rw [hsq] at hident
    linear_combination -hident
  · intro hd
    have h := quad_double_root_explicit a b c ha h2 hd
    exact ⟨-b / (2 * a), h⟩

end Quadratic

end QuadraticFormula
