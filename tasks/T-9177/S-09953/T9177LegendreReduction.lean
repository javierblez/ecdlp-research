import Mathlib.Tactic

/-!
# T-9177 (`ECDLP.R395.H1`): Legendre-to-short-Weierstrass reduction

Standalone Lean 4 + Mathlib formalization over arbitrary commutative rings.
-/

namespace ECDLP.R395

/-- Short-Weierstrass `X = 9x - 3(λ+1)`. -/
def legX {R : Type*} [CommRing R] (lam x : R) : R :=
  9 * x - 3 * (lam + 1)

/-- Short-Weierstrass coefficient `A_λ = -27(λ^2-λ+1)`. -/
def legA {R : Type*} [CommRing R] (lam : R) : R :=
  -27 * (lam ^ 2 - lam + 1)

/-- Short-Weierstrass coefficient `B_λ = -27(λ+1)(λ-2)(2λ-1)`. -/
def legB {R : Type*} [CommRing R] (lam : R) : R :=
  -27 * (lam + 1) * (lam - 2) * (2 * lam - 1)

/-- **`ECDLP.R395.H1`**: over any commutative ring:
1. the map `X = 9x-3(λ+1)`, `Y = 27y` sends
   `y^2 = x(x-1)(x-λ)` to `Y^2 = X^3 + A_λ X + B_λ`;
2. `4 A_λ^3 + 27 B_λ^2 = -531441 λ^2(λ-1)^2`;
3. `4(λ^2-λ+1)^3 - (λ+1)^2(λ-2)^2(2λ-1)^2
    = 27 λ^2(λ-1)^2`;
4. `X^3 + A_λ X + B_λ
    = (X+3(λ+1))(X+3(λ-2))(X-3(2λ-1))`. -/
theorem H1 {R : Type*} [CommRing R] :
    (∀ x y lam : R, y ^ 2 = x * (x - 1) * (x - lam) →
      (27 * y) ^ 2 =
        legX lam x ^ 3 + legA lam * legX lam x + legB lam) ∧
    (∀ lam : R,
      4 * legA lam ^ 3 + 27 * legB lam ^ 2 =
        -531441 * lam ^ 2 * (lam - 1) ^ 2) ∧
    (∀ lam : R,
      4 * (lam ^ 2 - lam + 1) ^ 3 -
          (lam + 1) ^ 2 * (lam - 2) ^ 2 * (2 * lam - 1) ^ 2 =
        27 * lam ^ 2 * (lam - 1) ^ 2) ∧
    (∀ lam X : R,
      X ^ 3 + legA lam * X + legB lam =
        (X + 3 * (lam + 1)) * (X + 3 * (lam - 2)) *
          (X - 3 * (2 * lam - 1))) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y lam h
    simp only [legX, legA, legB]
    linear_combination 729 * h
  · intro lam
    simp only [legA, legB]
    ring
  · intro lam
    ring
  · intro lam X
    simp only [legA, legB]
    ring

end ECDLP.R395
