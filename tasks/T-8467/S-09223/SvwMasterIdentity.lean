import Mathlib.Tactic

/-!
# T-8467: Shallue–van de Woestijne (SVW) master identity and curve-hitting guarantee

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, or custom syntax) in namespace `ECDLP.R406J0`.

For a $j = 0$ elliptic curve $E_b : y^2 = x^3 + b$ with base point $(z, y_0)$
satisfying $y_0^2 = z^3 + b$ and $s$ satisfying $s^2 = -3$:
- `D1 = 2 * (1 + t^2)`
- `X1 = -z * (1 + t^2) - 2 * s * z * t`, `X2 = -z * (1 + t^2) + 2 * s * z * t`
- `G1 = X1^3 + b * D1^3`, `G2 = X2^3 + b * D1^3`
- `X3 = 3 * z^3 * (1 - t^2)^2 - 4 * y0^2 * (1 + t^2)^2`
- `D3 = 3 * z^2 * (1 - t^2)^2`
- `G3 = X3^3 + b * D3^3`

Proves:
- `ECDLP.R406J0.H2_ring`: over any commutative ring `R`,
  `G3 = -y0^2 * G1 * G2` and `D3 * G1 * G2 * G3 = (s * z * y0 * (1 - t^2) * G1 * G2)^2`.
- `ECDLP.R406J0.H2`: target integer specialization over `ℤ` (purely algebraic,
  no vacuity from `s^2 = -3`).
- `ECDLP.R406J0.H2_field_product_sq`: over any field `K` with `D1 ≠ 0` and
  `D3 ≠ 0`, the product `(x1^3 + b) * (x2^3 + b) * (x3^3 + b)` is an exact square
  `(s * z * y0 * (1 - t^2) * G1 * G2 / (D1^3 * D3^2))^2`, guaranteeing that
  over any finite field `𝔽_p` (`p ≡ 1 (mod 3)`) at least one of `x1, x2, x3`
  yields a valid point on `E_b(𝔽_p)`.
-/

namespace ECDLP.R406J0

/-- **Generic commutative-ring version of `ECDLP.R406J0.H2`**:
holds over any `CommRing R` (e.g. `ZMod p`, `𝔽_p`, `ℂ`, `ℤ`). -/
theorem H2_ring {R : Type*} [CommRing R] (b z y0 s t : R)
    (hy : y0 ^ 2 = z ^ 3 + b) (hs : s ^ 2 = -3) :
    let D1 : R := 2 * (1 + t ^ 2)
    let X1 : R := -z * (1 + t ^ 2) - 2 * s * z * t
    let X2 : R := -z * (1 + t ^ 2) + 2 * s * z * t
    let G1 : R := X1 ^ 3 + b * D1 ^ 3
    let G2 : R := X2 ^ 3 + b * D1 ^ 3
    let X3 : R := 3 * z ^ 3 * (1 - t ^ 2) ^ 2 - 4 * y0 ^ 2 * (1 + t ^ 2) ^ 2
    let D3 : R := 3 * z ^ 2 * (1 - t ^ 2) ^ 2
    let G3 : R := X3 ^ 3 + b * D3 ^ 3
    G3 = -y0 ^ 2 * G1 * G2 ∧
    D3 * G1 * G2 * G3 = (s * z * y0 * (1 - t ^ 2) * G1 * G2) ^ 2 := by
  intro D1 X1 X2 G1 G2 X3 D3 G3
  have hb : b = y0 ^ 2 - z ^ 3 := by linear_combination -hy
  set P : R := (1 + t ^ 2) ^ 2
  set Q : R := (1 - t ^ 2) ^ 2
  set U : R := z ^ 3
  set V : R := y0 ^ 2
  -- Eliminate s from G1 * G2 via conjugate pairing X1 = A - B*s, X2 = A + B*s
  have hG12_norm :
      let A : R := -z * (1 + t ^ 2)
      let B : R := 2 * z * t
      G1 * G2 = (A ^ 3 - 9 * A * B ^ 2 + b * D1 ^ 3) ^ 2 + 3 * (3 * A ^ 2 * B - 3 * B ^ 3) ^ 2 := by
    intro A B
    have hX1 : G1 = (A ^ 3 - 9 * A * B ^ 2 + b * D1 ^ 3) - (3 * A ^ 2 * B - 3 * B ^ 3) * s := by
      dsimp only [G1, X1, A, B]
      linear_combination (3 * (-z * (1 + t ^ 2)) * (2 * z * t) ^ 2 - (2 * z * t) ^ 3 * s) * hs
    have hX2 : G2 = (A ^ 3 - 9 * A * B ^ 2 + b * D1 ^ 3) + (3 * A ^ 2 * B - 3 * B ^ 3) * s := by
      dsimp only [G2, X2, A, B]
      linear_combination (3 * (-z * (1 + t ^ 2)) * (2 * z * t) ^ 2 + (2 * z * t) ^ 3 * s) * hs
    rw [hX1, hX2]
    linear_combination -((3 * A ^ 2 * B - 3 * B ^ 3) ^ 2) * hs
  -- Express G1 * G2 as a compact degree-3 polynomial in (P, Q, U, V)
  have hG12_PQ : G1 * G2 = P * (8 * V * P - 9 * U * Q) ^ 2 + 27 * U ^ 2 * (P - Q) * Q ^ 2 := by
    rw [hG12_norm]
    have h1 : (-z * (1 + t ^ 2)) ^ 3 - 9 * (-z * (1 + t ^ 2)) * (2 * z * t) ^ 2 + b * D1 ^ 3 =
        (1 + t ^ 2) * (8 * V * P - 9 * U * Q) := by
      dsimp only [D1, P, Q, U, V]
      rw [hb]
      ring
    have h2 : 3 * (3 * (-z * (1 + t ^ 2)) ^ 2 * (2 * z * t) - 3 * (2 * z * t) ^ 3) ^ 2 =
        27 * U ^ 2 * (P - Q) * Q ^ 2 := by
      dsimp only [P, Q, U]
      ring
    rw [h1, h2]
    dsimp only [P]
    ring
  have hG3 : G3 = -y0 ^ 2 * G1 * G2 := by
    have hG3_PQ : G3 = (3 * U * Q - 4 * V * P) ^ 3 + (V - U) * (27 * U ^ 2 * Q ^ 3) := by
      dsimp only [G3, X3, D3, P, Q, U, V]
      rw [hb]
      ring
    have hcore : (3 * U * Q - 4 * V * P) ^ 3 + (V - U) * (27 * U ^ 2 * Q ^ 3) =
        -V * (P * (8 * V * P - 9 * U * Q) ^ 2 + 27 * U ^ 2 * (P - Q) * Q ^ 2) := by
      ring
    rw [hG3_PQ, hcore, ← hG12_PQ]
    dsimp only [V]
    ring
  refine ⟨hG3, ?_⟩
  rw [hG3]
  dsimp only [D3]
  linear_combination -(z * y0 * (1 - t ^ 2) * G1 * G2) ^ 2 * hs

/-- **T-8467 target theorem `ECDLP.R406J0.H2`**:
SVW master identity `G3 = -y0^2 * G1 * G2` and exact square product
`D3 * G1 * G2 * G3 = (s * z * y0 * (1 - t^2) * G1 * G2)^2` over `ℤ`. -/
theorem H2 (b z y0 s t : ℤ)
    (hy : y0 ^ 2 = z ^ 3 + b) (hs : s ^ 2 = -3) :
    let D1 : ℤ := 2 * (1 + t ^ 2)
    let X1 : ℤ := -z * (1 + t ^ 2) - 2 * s * z * t
    let X2 : ℤ := -z * (1 + t ^ 2) + 2 * s * z * t
    let G1 : ℤ := X1 ^ 3 + b * D1 ^ 3
    let G2 : ℤ := X2 ^ 3 + b * D1 ^ 3
    let X3 : ℤ := 3 * z ^ 3 * (1 - t ^ 2) ^ 2 - 4 * y0 ^ 2 * (1 + t ^ 2) ^ 2
    let D3 : ℤ := 3 * z ^ 2 * (1 - t ^ 2) ^ 2
    let G3 : ℤ := X3 ^ 3 + b * D3 ^ 3
    G3 = -y0 ^ 2 * G1 * G2 ∧
    D3 * G1 * G2 * G3 = (s * z * y0 * (1 - t ^ 2) * G1 * G2) ^ 2 :=
  H2_ring b z y0 s t hy hs

/-- **Field-level SVW rational square-product theorem**:
over any field `K`, whenever `D1 ≠ 0` and `D3 ≠ 0`, the product of the three
curve right-hand sides `(x1^3 + b) * (x2^3 + b) * (x3^3 + b)` is an exact square
in `K`, proving that over any finite field `𝔽_p` at least one of `x1, x2, x3`
yields a valid `y ∈ 𝔽_p` on `E_b(𝔽_p)`. -/
theorem H2_field_product_sq {K : Type*} [Field K] (b z y0 s t : K)
    (hy : y0 ^ 2 = z ^ 3 + b) (hs : s ^ 2 = -3)
    (hD1 : (2 * (1 + t ^ 2) : K) ≠ 0)
    (hD3 : (3 * z ^ 2 * (1 - t ^ 2) ^ 2 : K) ≠ 0) :
    let D1 : K := 2 * (1 + t ^ 2)
    let X1 : K := -z * (1 + t ^ 2) - 2 * s * z * t
    let X2 : K := -z * (1 + t ^ 2) + 2 * s * z * t
    let G1 : K := X1 ^ 3 + b * D1 ^ 3
    let G2 : K := X2 ^ 3 + b * D1 ^ 3
    let X3 : K := 3 * z ^ 3 * (1 - t ^ 2) ^ 2 - 4 * y0 ^ 2 * (1 + t ^ 2) ^ 2
    let D3 : K := 3 * z ^ 2 * (1 - t ^ 2) ^ 2
    let x1 : K := X1 / D1
    let x2 : K := X2 / D1
    let x3 : K := X3 / D3
    (x1 ^ 3 + b) * (x2 ^ 3 + b) * (x3 ^ 3 + b) =
      (s * z * y0 * (1 - t ^ 2) * G1 * G2 / (D1 ^ 3 * D3 ^ 2)) ^ 2 := by
  intro D1 X1 X2 G1 G2 X3 D3 x1 x2 x3
  have hmain := H2_ring b z y0 s t hy hs
  have hsq : D3 * G1 * G2 * (X3 ^ 3 + b * D3 ^ 3) =
      (s * z * y0 * (1 - t ^ 2) * G1 * G2) ^ 2 := hmain.2
  have hD1_3 : D1 ^ 3 ≠ 0 := pow_ne_zero 3 hD1
  have hD3_2 : D3 ^ 2 ≠ 0 := pow_ne_zero 2 hD3
  have hD3_3 : D3 ^ 3 ≠ 0 := pow_ne_zero 3 hD3
  have h1 : x1 ^ 3 + b = G1 / D1 ^ 3 := by
    dsimp only [x1, G1]
    rw [div_pow, eq_div_iff hD1_3, add_mul, div_mul_cancel₀ _ hD1_3]
  have h2 : x2 ^ 3 + b = G2 / D1 ^ 3 := by
    dsimp only [x2, G2]
    rw [div_pow, eq_div_iff hD1_3, add_mul, div_mul_cancel₀ _ hD1_3]
  have h3 : x3 ^ 3 + b = (X3 ^ 3 + b * D3 ^ 3) / D3 ^ 3 := by
    dsimp only [x3]
    rw [div_pow, eq_div_iff hD3_3, add_mul, div_mul_cancel₀ _ hD3_3]
  rw [h1, h2, h3]
  rw [div_pow, div_mul_div_comm, div_mul_div_comm, div_eq_div_iff]
  · linear_combination (D1 ^ 6 * D3 ^ 3) * hsq
  · exact mul_ne_zero (mul_ne_zero hD1_3 hD1_3) hD3_3
  · exact pow_ne_zero 2 (mul_ne_zero hD1_3 hD3_2)

end ECDLP.R406J0
