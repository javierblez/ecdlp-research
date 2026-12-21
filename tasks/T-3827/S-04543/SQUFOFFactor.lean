import Mathlib.Tactic

/-!
# Shanks (1975) SQUFOF: Binary Quadratic Form Discriminant & Reduction Laws (D-07)

Original Lean 4 + Mathlib formalization of the exact algebraic invariants of
binary quadratic forms `(a, b, c)` representing `a*x^2 + b*x*y + c*y^2` used in
Shanks' (1975) Square Forms Factorization (SQUFOF) algorithm (`T-0001`):

1. `sqf_rho_disc`: exact discriminant invariance of Shanks' reduction operator
   `ρ(a, b, c) = (c, -b + 2*c*q, c*q^2 - b*q + a)` for EVERY integer `q`!
2. `sqf_rho_equiv_form`: exact unimodular coordinate substitution `SL(2, ℤ)`
   equivalence `(x, y) ↦ (-y, x + q*y)` preserves the represented value!
3. `sqf_reverse_disc`: Shanks' reverse-cycle initialization `(a, b, c) ↦ (c, b, a)`
   (or `(a, -b, c)`) preserves discriminant `Δ = b^2 - 4*a*c`.
4. `sqf_ambiguous_b_zero`: when an ambiguous form has `b = 0` (`Δ = 4*k*N = -4*a*c`),
   `a * (-c) = k * N`, yielding a factor via `Nat.gcd`!
5. `sqf_ambiguous_a_eq_b`: when `b = a` (`Δ = a*(a - 4*c)`), `a ∣ Δ` directly!
6. `sqf_ambiguous_a_eq_c`: when `a = c` (`Δ = (b - 2*a)*(b + 2*a)`), exact
   difference-of-squares factorization of `Δ`!
-/

namespace SQUFOFFactor

/-- Discriminant `Δ(a, b, c) = b^2 - 4*a*c` of a binary quadratic form. -/
def disc (a b c : ℤ) : ℤ := b ^ 2 - 4 * a * c

/-- Form evaluation `a*x^2 + b*x*y + c*y^2`. -/
def evalForm (a b c x y : ℤ) : ℤ := a * x ^ 2 + b * x * y + c * y ^ 2

/-- One step of Shanks' reduction operator `ρ` with step quotient `q`. -/
def rhoStep (q a b c : ℤ) : ℤ × ℤ × ℤ :=
  (c, 2 * c * q - b, c * q ^ 2 - b * q + a)

/-- **1. Exact discriminant invariance** under every `ρ`-step (arbitrary `q : ℤ`). -/
theorem sqf_rho_disc (q a b c : ℤ) :
    let r := rhoStep q a b c
    disc r.1 r.2.1 r.2.2 = disc a b c := by
  unfold rhoStep disc; ring

/-- **2. Exact `SL(2, ℤ)` form-value equivalence** under `(x, y) ↦ (q*x - y, x)`. -/
theorem sqf_rho_equiv_form (q a b c x y : ℤ) :
    let r := rhoStep q a b c
    evalForm r.1 r.2.1 r.2.2 x y = evalForm a b c (-y) (x + q * y) := by
  unfold rhoStep evalForm; ring

/-- **3. Symmetry / inverse-form discriminant invariance**. -/
theorem sqf_reverse_disc (a b c : ℤ) :
    disc c b a = disc a b c ∧ disc a (-b) c = disc a b c := by
  unfold disc; exact ⟨by ring, by ring⟩

/-- **4. Ambiguous form `b = 0`**: `disc a 0 c = -4*a*c`, so `a ∣ disc a 0 c`. -/
theorem sqf_ambiguous_b_zero (a c : ℤ) :
    disc a 0 c = -4 * a * c ∧ a ∣ disc a 0 c := by
  unfold disc
  exact ⟨by ring, ⟨-4 * c, by ring⟩⟩

/-- **5. Ambiguous form `b = a`**: `disc a a c = a * (a - 4*c)`, so `a ∣ Δ`. -/
theorem sqf_ambiguous_a_eq_b (a c : ℤ) :
    disc a a c = a * (a - 4 * c) ∧ a ∣ disc a a c := by
  unfold disc
  exact ⟨by ring, ⟨a - 4 * c, by ring⟩⟩

/-- **6. Ambiguous form `a = c`**: `disc a b a = (b - 2*a) * (b + 2*a)` (exact difference of squares!). -/
theorem sqf_ambiguous_a_eq_c (a b : ℤ) :
    disc a b a = (b - 2 * a) * (b + 2 * a) ∧
    (b - 2 * a) ∣ disc a b a ∧ (b + 2 * a) ∣ disc a b a := by
  unfold disc
  have h : b ^ 2 - 4 * a * a = (b - 2 * a) * (b + 2 * a) := by ring
  exact ⟨h, ⟨b + 2 * a, h⟩, ⟨b - 2 * a, by linarith [h, mul_comm (b - 2 * a) (b + 2 * a)]⟩⟩

end SQUFOFFactor
