import Mathlib

/-!
# T-8018 companion: Eisenstein norm form and pair-ring multiplication

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, or custom syntax) defining

`eNorm a b = a^2 - a*b + b^2`
`eMul (a,b) (c,d) = (a*c - b*d, a*d + b*c - b*d)`

and proving:

1. `eNorm_mul`: multiplicativity of `eNorm` under `eMul` over any `CommRing`;
2. `eMul_assoc`: associativity of `eMul`;
3. `eMul_one_left`, `eMul_one_right`: two-sided identity `(1, 0)`;
4. `eNorm_nonneg_int`: nonnegativity of `eNorm` on `ℤ × ℤ`;
5. `eNorm_eq_zero_int_iff`: `eNorm a b = 0 ↔ a = 0 ∧ b = 0` over `ℤ`.
-/

namespace EisensteinNorm

section General

variable {R : Type*} [CommRing R]

/-- Eisenstein norm form `a^2 - a*b + b^2`. -/
def eNorm (a b : R) : R :=
  a ^ 2 - a * b + b ^ 2

/-- Eisenstein pair multiplication
`(a, b) * (c, d) = (a*c - b*d, a*d + b*c - b*d)`. -/
def eMul (p q : R × R) : R × R :=
  (p.1 * q.1 - p.2 * q.2, p.1 * q.2 + p.2 * q.1 - p.2 * q.2)

/-- Coordinate form of `eNorm` multiplicativity. -/
theorem eNorm_mul_coords (a b c d : R) :
    eNorm a b * eNorm c d =
      eNorm (a * c - b * d) (a * d + b * c - b * d) := by
  dsimp only [eNorm]
  ring

/-- **Norm multiplicativity over `CommRing`**: `eNorm` is multiplicative under
the Eisenstein pair product `eMul`. -/
theorem eNorm_mul (p q : R × R) :
    eNorm p.1 p.2 * eNorm q.1 q.2 =
      eNorm (eMul p q).1 (eMul p q).2 := by
  rcases p with ⟨a, b⟩
  rcases q with ⟨c, d⟩
  exact eNorm_mul_coords a b c d

/-- **Associativity of Eisenstein pair multiplication**. -/
theorem eMul_assoc (p q r : R × R) :
    eMul (eMul p q) r = eMul p (eMul q r) := by
  rcases p with ⟨a, b⟩
  rcases q with ⟨c, d⟩
  rcases r with ⟨e, f⟩
  dsimp only [eMul]
  apply Prod.ext
  · ring
  · ring

/-- Left identity `(1, 0)` for Eisenstein pair multiplication. -/
theorem eMul_one_left (p : R × R) :
    eMul ((1 : R), (0 : R)) p = p := by
  rcases p with ⟨a, b⟩
  dsimp only [eMul]
  apply Prod.ext
  · ring
  · ring

/-- Right identity `(1, 0)` for Eisenstein pair multiplication. -/
theorem eMul_one_right (p : R × R) :
    eMul p ((1 : R), (0 : R)) = p := by
  rcases p with ⟨a, b⟩
  dsimp only [eMul]
  apply Prod.ext
  · ring
  · ring

end General

section Integers

/-- **Integer nonnegativity**: `eNorm a b ≥ 0` for all integers `a, b`. -/
theorem eNorm_nonneg_int (a b : ℤ) : 0 ≤ eNorm a b := by
  have h : 2 * eNorm a b = a ^ 2 + (a - b) ^ 2 + b ^ 2 := by
    dsimp only [eNorm]
    ring
  nlinarith [sq_nonneg a, sq_nonneg (a - b), sq_nonneg b]

/-- **Zero classification over `ℤ`**: `eNorm a b = 0` iff `a = 0` and
`b = 0`. -/
theorem eNorm_eq_zero_int_iff (a b : ℤ) :
    eNorm a b = 0 ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h
    have h2 : 2 * eNorm a b = a ^ 2 + (a - b) ^ 2 + b ^ 2 := by
      dsimp only [eNorm]
      ring
    rw [h] at h2
    have ha : a = 0 := by
      have : a ^ 2 = 0 := by
        nlinarith [sq_nonneg a, sq_nonneg (a - b), sq_nonneg b]
      exact sq_eq_zero_iff.mp this
    have hb : b = 0 := by
      have : b ^ 2 = 0 := by
        nlinarith [sq_nonneg a, sq_nonneg (a - b), sq_nonneg b]
      exact sq_eq_zero_iff.mp this
    exact ⟨ha, hb⟩
  · rintro ⟨rfl, rfl⟩
    dsimp only [eNorm]
    ring

end Integers

end EisensteinNorm
