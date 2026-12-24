import Mathlib.Tactic

/-!
# T-8410: β-conjugate 3-torsion invariance and 3-isogeny codomain equivalence

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, or custom syntax) in namespace `ECDLP.R405J0`.

For a $j = 0$ elliptic curve $E_b : y^2 = x^3 + b$ with CM cube root of unity
$\beta$ satisfying $\beta^2 + \beta + 1 = 0$ and non-zero $3$-torsion
$x$-coordinate $x_0$ satisfying $x_0^3 = -4 b$:
- `ECDLP.R405J0.H3` proves algebraically (without vacuity) that the CM-rotated
  root $x_1 = \beta x_0$ satisfies $x_1^3 = -4 b$, $A_1 = -30 x_1^2 = \beta^2 A_0$,
  and $4 A_1^3 + 27 B'^2 = 4 A_0^3 + 27 B'^2$ (with $B' = 253 b$).
- Companion theorems generalize the identities to arbitrary `CommRing R` and
  arbitrary `B'`, cover the second rotation $x_2 = \beta^2 x_0$, prove the
  explicit codomain isomorphisms $(x, y) \mapsto (\beta^i x, y)$ from $E'_0$ to
  $E'_i$, prove the $j$-invariant numerator identity
  $1728 (4 A_i^3) = -12288000 (4 A_i^3 + 27 B'^2)$, and state the non-vacuous
  modular divisibility version over $\mathbb{Z} / p \mathbb{Z}$.
-/

namespace ECDLP.R405J0

/-- **Generic ring version of `ECDLP.R405J0.H3`**: holds over any commutative
ring `R` (e.g. `ZMod p`, `𝔽_p`, `ℂ`, `ℤ`) for arbitrary `B'`. -/
theorem H3_ring {R : Type*} [CommRing R] (b x0 β B' : R)
    (hx : x0 ^ 3 = -4 * b) (hβ : β ^ 2 + β + 1 = 0) :
    let x1 : R := β * x0
    let A0 : R := -30 * x0 ^ 2
    let A1 : R := -30 * x1 ^ 2
    x1 ^ 3 = -4 * b ∧
    A1 = β ^ 2 * A0 ∧
    4 * A1 ^ 3 + 27 * B' ^ 2 = 4 * A0 ^ 3 + 27 * B' ^ 2 := by
  intro x1 A0 A1
  dsimp only [x1, A0, A1]
  refine ⟨?_, ?_, ?_⟩
  · linear_combination (β - 1) * x0 ^ 3 * hβ + hx
  · ring
  · linear_combination -108000 * x0 ^ 6 * (β ^ 3 + 1) * (β - 1) * hβ

/-- **T-8410 target theorem `ECDLP.R405J0.H3`**: for any `b, x0, β : ℤ` with
`x0^3 = -4*b` and `β^2 + β + 1 = 0`, the CM-rotated root `x1 = β * x0`
satisfies `x1^3 = -4*b`, `A1 = -30*x1^2 = β^2 * A0`, and
`4*A1^3 + 27*B'^2 = 4*A0^3 + 27*B'^2` for `B' = 253*b`. -/
theorem H3 (b x0 β : ℤ) (hx : x0 ^ 3 = -4 * b) (hβ : β ^ 2 + β + 1 = 0) :
    let x1 : ℤ := β * x0
    let A0 : ℤ := -30 * x0 ^ 2
    let A1 : ℤ := -30 * x1 ^ 2
    let B' : ℤ := 253 * b
    x1 ^ 3 = -4 * b ∧
    A1 = β ^ 2 * A0 ∧
    4 * A1 ^ 3 + 27 * B' ^ 2 = 4 * A0 ^ 3 + 27 * B' ^ 2 := by
  exact H3_ring b x0 β (253 * b) hx hβ

/-- **Second CM rotation (`x2 = β^2 * x0`)**, exact discriminant `243 * b^2`,
and `j`-invariant identity `1728 * (4 * A_i^3) = -12288000 * Δ_i` over any
commutative ring `R`. -/
theorem H3_all_rotations_and_j {R : Type*} [CommRing R] (b x0 β : R)
    (hx : x0 ^ 3 = -4 * b) (hβ : β ^ 2 + β + 1 = 0) :
    let x1 : R := β * x0
    let x2 : R := β ^ 2 * x0
    let A0 : R := -30 * x0 ^ 2
    let A1 : R := -30 * x1 ^ 2
    let A2 : R := -30 * x2 ^ 2
    let B' : R := 253 * b
    x2 ^ 3 = -4 * b ∧
    A2 = β * A0 ∧
    4 * A0 ^ 3 + 27 * B' ^ 2 = 243 * b ^ 2 ∧
    4 * A1 ^ 3 + 27 * B' ^ 2 = 243 * b ^ 2 ∧
    4 * A2 ^ 3 + 27 * B' ^ 2 = 243 * b ^ 2 ∧
    1728 * (4 * A0 ^ 3) = -12288000 * (4 * A0 ^ 3 + 27 * B' ^ 2) ∧
    1728 * (4 * A1 ^ 3) = -12288000 * (4 * A1 ^ 3 + 27 * B' ^ 2) ∧
    1728 * (4 * A2 ^ 3) = -12288000 * (4 * A2 ^ 3 + 27 * B' ^ 2) := by
  intro x1 x2 A0 A1 A2 B'
  have hD0 : 4 * A0 ^ 3 + 27 * B' ^ 2 = 243 * b ^ 2 := by
    dsimp only [A0, B']
    linear_combination -108000 * (x0 ^ 3 - 4 * b) * hx
  have hD1 : 4 * A1 ^ 3 + 27 * B' ^ 2 = 243 * b ^ 2 := by
    dsimp only [A1, x1, B']
    linear_combination -108000 * x0 ^ 6 * (β ^ 3 + 1) * (β - 1) * hβ
      - 108000 * (x0 ^ 3 - 4 * b) * hx
  have hD2 : 4 * A2 ^ 3 + 27 * B' ^ 2 = 243 * b ^ 2 := by
    dsimp only [A2, x2, B']
    linear_combination -108000 * x0 ^ 6 * (β ^ 6 + 1) * (β ^ 3 + 1) * (β - 1) * hβ
      - 108000 * (x0 ^ 3 - 4 * b) * hx
  have h4A0 : 4 * A0 ^ 3 = -1728000 * b ^ 2 := by
    dsimp only [A0]
    linear_combination -108000 * (x0 ^ 3 - 4 * b) * hx
  have h4A1 : 4 * A1 ^ 3 = -1728000 * b ^ 2 := by
    dsimp only [A1, x1]
    linear_combination -108000 * x0 ^ 6 * (β ^ 3 + 1) * (β - 1) * hβ
      - 108000 * (x0 ^ 3 - 4 * b) * hx
  have h4A2 : 4 * A2 ^ 3 = -1728000 * b ^ 2 := by
    dsimp only [A2, x2]
    linear_combination -108000 * x0 ^ 6 * (β ^ 6 + 1) * (β ^ 3 + 1) * (β - 1) * hβ
      - 108000 * (x0 ^ 3 - 4 * b) * hx
  refine ⟨?_, ?_, hD0, hD1, hD2, ?_, ?_, ?_⟩
  · dsimp only [x2]
    linear_combination (β ^ 3 + 1) * (β - 1) * x0 ^ 3 * hβ + hx
  · dsimp only [A2, x2, A0]
    linear_combination -30 * x0 ^ 2 * β * (β - 1) * hβ
  · rw [hD0, h4A0]; ring
  · rw [hD1, h4A1]; ring
  · rw [hD2, h4A2]; ring

/-- **Explicit codomain isomorphisms** `ι_1(x, y) = (β * x, y) : E'_0 → E'_1`
and `ι_2(x, y) = (β^2 * x, y) : E'_0 → E'_2` over any commutative ring `R`. -/
theorem H3_codomain_isomorphisms {R : Type*} [CommRing R] (x0 β B' x y : R)
    (hβ : β ^ 2 + β + 1 = 0)
    (hpt : y ^ 2 = x ^ 3 + (-30 * x0 ^ 2) * x + B') :
    let A1 : R := -30 * (β * x0) ^ 2
    let A2 : R := -30 * (β ^ 2 * x0) ^ 2
    y ^ 2 = (β * x) ^ 3 + A1 * (β * x) + B' ∧
    y ^ 2 = (β ^ 2 * x) ^ 3 + A2 * (β ^ 2 * x) + B' := by
  intro A1 A2
  dsimp only [A1, A2]
  constructor
  · linear_combination hpt - (β - 1) * (x ^ 3 + (-30 * x0 ^ 2) * x) * hβ
  · linear_combination hpt - (β ^ 3 + 1) * (β - 1) * (x ^ 3 + (-30 * x0 ^ 2) * x) * hβ

/-- **Non-vacuous modular divisibility form over `ℤ`**: for any modulus `p : ℤ`
with `p ∣ (x0^3 + 4*b)` and `p ∣ (β^2 + β + 1)`, all β-conjugacy, discriminant,
and `j`-invariant congruences hold modulo `p`. -/
theorem H3_mod (p b x0 β B' : ℤ)
    (hx : p ∣ x0 ^ 3 + 4 * b) (hβ : p ∣ β ^ 2 + β + 1) :
    let x1 : ℤ := β * x0
    let A0 : ℤ := -30 * x0 ^ 2
    let A1 : ℤ := -30 * x1 ^ 2
    p ∣ x1 ^ 3 + 4 * b ∧
    p ∣ A1 - β ^ 2 * A0 ∧
    p ∣ (4 * A1 ^ 3 + 27 * B' ^ 2) - (4 * A0 ^ 3 + 27 * B' ^ 2) := by
  intro x1 A0 A1
  dsimp only [x1, A0, A1]
  rcases hx with ⟨kx, hkx⟩
  rcases hβ with ⟨kβ, hkβ⟩
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨(β - 1) * x0 ^ 3 * kβ + kx, ?_⟩
    linear_combination (β - 1) * x0 ^ 3 * hkβ + hkx
  · refine ⟨0, by ring⟩
  · refine ⟨-108000 * x0 ^ 6 * (β ^ 3 + 1) * (β - 1) * kβ, ?_⟩
    linear_combination -108000 * x0 ^ 6 * (β ^ 3 + 1) * (β - 1) * hkβ

end ECDLP.R405J0
