import Mathlib

/-!
# T-7951 companion: KZG factor theorem, trapdoor extraction, and batch opening

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, or custom syntax) for the algebraic core of
KZG polynomial commitments and openings:

1. `kzg_factor_theorem`: if `f.eval z = y`, then `X - C z` divides
   `f - C y` in `Polynomial R`;
2. `kzg_factor_eval`: the quotient relation specializes at `tau` to
   `f(tau) - y = q(tau) * (tau - z)`;
3. `kzg_binding_extract_tau`: two conflicting openings at the same `z` recover
   the trapdoor `tau = z + (y2 - y1) * (q1 - q2)⁻¹` when `q1 ≠ q2`;
4. `kzg_batch_opening_mod`: any weighted linear combination of openings is a
   valid opening with the same `(tau - z)` factor;
5. `kzg_two_point_multi_opening`: if
   `f(tau) - I(tau) = q(tau) * (tau - z1) * (tau - z2)`, then both
   `tau - z1` and `tau - z2` divide `f(tau) - I(tau)` and
   `q(tau) * (tau - z1) * (tau - z2)`.
-/

namespace KZGCommit

section FactorTheorem

variable {R : Type*} [CommRing R]

/-- **KZG factor theorem**: if a polynomial `f` takes the value `y` at `z`,
then `(X - z)` divides `f - y` in `Polynomial R`. -/
theorem kzg_factor_theorem (f : Polynomial R) (z y : R)
    (h : f.eval z = y) :
    (Polynomial.X - Polynomial.C z) ∣ (f - Polynomial.C y) := by
  rw [Polynomial.dvd_iff_isRoot]
  rw [Polynomial.IsRoot.def]
  rw [Polynomial.eval_sub, h, Polynomial.eval_C, sub_self]

/-- Evaluating a polynomial factor relation at `tau`:
`f(tau) - y = q(tau) * (tau - z)`. -/
theorem kzg_factor_eval (f q : Polynomial R) (z y tau : R)
    (h : f - Polynomial.C y = (Polynomial.X - Polynomial.C z) * q) :
    f.eval tau - y = q.eval tau * (tau - z) := by
  have h1 := congrArg (fun p : Polynomial R => p.eval tau) h
  simp only [Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_mul,
    Polynomial.eval_sub, Polynomial.eval_X] at h1
  rw [h1]
  ring

end FactorTheorem

section BindingAndBatch

variable {F : Type*} [Field F]

/-- **Conflicting-opening trapdoor extraction**: if a commitment value `fτ`
opens at the same point `z` to `y1` with quotient evaluation `q1` and to `y2`
with quotient evaluation `q2`, and `q1 ≠ q2`, then the trapdoor is
`τ = z + (y2 - y1) * (q1 - q2)⁻¹`. -/
theorem kzg_binding_extract_tau (fτ z y1 y2 q1 q2 τ : F)
    (h1 : fτ - y1 = q1 * (τ - z))
    (h2 : fτ - y2 = q2 * (τ - z))
    (hq : q1 - q2 ≠ 0) :
    z + (y2 - y1) * (q1 - q2)⁻¹ = τ := by
  have hsub : y2 - y1 = (q1 - q2) * (τ - z) := by
    linear_combination h1 - h2
  rw [hsub]
  field_simp [hq]
  ring

/-- **Batch opening linear-combination identity**: for any index set and
weights `w`, if every opening satisfies `F i - y i = q i * (τ - z)`, then the
weighted batch satisfies
`∑ w_i * (F_i - y_i) = (τ - z) * ∑ w_i * q_i`. -/
theorem kzg_batch_opening_mod {n : ℕ}
    (fv yv qv w : Fin n → F) (τ z : F)
    (h : ∀ i, fv i - yv i = qv i * (τ - z)) :
    (∑ i, w i * (fv i - yv i)) = (τ - z) * ∑ i, w i * qv i := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [h i]
  ring

/-- Batch opening with geometric challenge weights `w_i = γ^i`, matching a
random-challenge batch check. -/
theorem kzg_batch_opening_challenge {n : ℕ}
    (fv yv qv : Fin n → F) (γ τ z : F)
    (h : ∀ i, fv i - yv i = qv i * (τ - z)) :
    (∑ i : Fin n, γ ^ (i : ℕ) * (fv i - yv i)) =
      (τ - z) * ∑ i : Fin n, γ ^ (i : ℕ) * qv i :=
  kzg_batch_opening_mod fv yv qv (fun i : Fin n => γ ^ (i : ℕ)) τ z h

end BindingAndBatch

section TwoPointOpening

variable {R : Type*} [CommRing R]

/-- **Two-point multi-opening identity**: if
`fval - Ival = q * (τ - z1) * (τ - z2)`, then both `(τ - z1)` and `(τ - z2)`
divide `fval - Ival` and also divide `q * (τ - z1) * (τ - z2)`. -/
theorem kzg_two_point_multi_opening (q τ z1 z2 fval Ival : R)
    (h : fval - Ival = q * (τ - z1) * (τ - z2)) :
    (τ - z1) ∣ (fval - Ival) ∧
    (τ - z2) ∣ (fval - Ival) ∧
    (τ - z1) ∣ (q * (τ - z1) * (τ - z2)) ∧
    (τ - z2) ∣ (q * (τ - z1) * (τ - z2)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨q * (τ - z2), ?_⟩
    rw [h]
    ring
  · refine ⟨q * (τ - z1), ?_⟩
    rw [h]
    ring
  · exact ⟨q * (τ - z2), by ring⟩
  · exact ⟨q * (τ - z1), by ring⟩

end TwoPointOpening

end KZGCommit
