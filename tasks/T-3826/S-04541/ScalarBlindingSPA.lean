import Mathlib.Tactic

/-!
# Coron (1999) Side-Channel Countermeasures: Scalar Blinding, Coordinate Randomization & Splitting (D-03)

Original Lean 4 + Mathlib formalization of the exact algebraic correctness of
Coron's (CHES 1999) three canonical DPA countermeasures for prime-field
elliptic-curve scalar multiplication (`T-0001`):

1. `scalar_blinding_exact`: for any point `P` of order dividing `n` (`n • P = 0`)
   and any random blind `r : ℤ`, `(k + r * n) • P = k • P` identically!
2. `additive_splitting_exact`: for any random mask `r : ℤ`,
   `r • P + (k - r) • P = k • P` identically (two independent scalar multiplications).
3. `multiplicative_splitting_exact`: for invertible `r` mod `n` (`r * inv ≡ 1 mod n`),
   `inv • (r • (k • P)) = k • P` identically.
4. `jacobian_randomize_exact`: for any `λ ≠ 0`, Jacobian rescaling
   `(X, Y, Z) ↦ (λ^2 * X, λ^3 * Y, λ * Z)` preserves affine `(X/Z^2, Y/Z^3)` identically!
5. `jacobian_randomize_on_curve`: rescaling preserves the short Weierstrass
   Jacobian equation `Y^2 = X^3 + a*X*Z^4 + b*Z^6` identically!
6. `proj_randomize_exact`: for any `λ ≠ 0`, homogeneous projective rescaling
   `(X, Y, Z) ↦ (λ*X, λ*Y, λ*Z)` preserves `(X/Z, Y/Z)` and `Y^2*Z = X^3 + a*X*Z^2 + b*Z^3`!
-/

namespace ScalarBlindingSPA

/-- **1. Scalar exponent blinding**: `(k + r*n) • P = k • P` whenever `n • P = 0`. -/
theorem scalar_blinding_exact {G : Type*} [AddCommGroup G]
    {P : G} {n : ℤ} (hord : n • P = 0) (k r : ℤ) :
    (k + r * n) • P = k • P := by
  rw [add_zsmul, mul_zsmul, hord, zsmul_zero, add_zero]

/-- **2. Additive scalar splitting**: `r • P + (k - r) • P = k • P`. -/
theorem additive_splitting_exact {G : Type*} [AddCommGroup G]
    (P : G) (k r : ℤ) :
    r • P + (k - r) • P = k • P := by
  rw [← add_zsmul]
  congr 1; ring

/-- **3. Multiplicative scalar splitting**: if `n ∣ (r * inv - 1)` and `n • P = 0`,
then `inv • (r • (k • P)) = k • P`. -/
theorem multiplicative_splitting_exact {G : Type*} [AddCommGroup G]
    {P : G} {n r inv k : ℤ} (hord : n • P = 0) (hinv : n ∣ r * inv - 1) :
    inv • (r • (k • P)) = k • P := by
  rcases hinv with ⟨q, hq⟩
  have h1 : inv * r * k = k + (q * k) * n := by linear_combination k * hq
  rw [show inv • (r • (k • P)) = (inv * r * k) • P by rw [mul_zsmul, mul_zsmul],
      h1, scalar_blinding_exact hord]

/-- **4. Jacobian coordinate randomization preserves affine `(x, y)`**. -/
theorem jacobian_randomize_exact {F : Type*} [Field F]
    {X Y Z lam : F} (hZ : Z ≠ 0) (hlam : lam ≠ 0) :
    (lam ^ 2 * X) / (lam * Z) ^ 2 = X / Z ^ 2 ∧
    (lam ^ 3 * Y) / (lam * Z) ^ 3 = Y / Z ^ 3 := by
  have hl2 : lam ^ 2 ≠ 0 := pow_ne_zero 2 hlam
  have hl3 : lam ^ 3 ≠ 0 := pow_ne_zero 3 hlam
  constructor
  · rw [mul_pow, mul_div_mul_left X (Z ^ 2) hl2]
  · rw [mul_pow, mul_div_mul_left Y (Z ^ 3) hl3]

/-- **5. Jacobian coordinate randomization preserves curve membership**. -/
theorem jacobian_randomize_on_curve {F : Type*} [CommRing F]
    {a b X Y Z lam : F} (hcurve : Y ^ 2 = X ^ 3 + a * X * Z ^ 4 + b * Z ^ 6) :
    (lam ^ 3 * Y) ^ 2 =
      (lam ^ 2 * X) ^ 3 + a * (lam ^ 2 * X) * (lam * Z) ^ 4 + b * (lam * Z) ^ 6 := by
  calc (lam ^ 3 * Y) ^ 2 = lam ^ 6 * Y ^ 2 := by ring
    _ = lam ^ 6 * (X ^ 3 + a * X * Z ^ 4 + b * Z ^ 6) := by rw [hcurve]
    _ = (lam ^ 2 * X) ^ 3 + a * (lam ^ 2 * X) * (lam * Z) ^ 4 + b * (lam * Z) ^ 6 := by ring

/-- **6. Homogeneous projective randomization preserves affine point and curve equation**. -/
theorem proj_randomize_exact {F : Type*} [Field F]
    {a b X Y Z lam : F} (hlam : lam ≠ 0)
    (hcurve : Y ^ 2 * Z = X ^ 3 + a * X * Z ^ 2 + b * Z ^ 3) :
    (lam * X) / (lam * Z) = X / Z ∧
    (lam * Y) / (lam * Z) = Y / Z ∧
    (lam * Y) ^ 2 * (lam * Z) =
      (lam * X) ^ 3 + a * (lam * X) * (lam * Z) ^ 2 + b * (lam * Z) ^ 3 := by
  refine ⟨mul_div_mul_left X Z hlam, mul_div_mul_left Y Z hlam, ?_⟩
  calc (lam * Y) ^ 2 * (lam * Z) = lam ^ 3 * (Y ^ 2 * Z) := by ring
    _ = lam ^ 3 * (X ^ 3 + a * X * Z ^ 2 + b * Z ^ 3) := by rw [hcurve]
    _ = (lam * X) ^ 3 + a * (lam * X) * (lam * Z) ^ 2 + b * (lam * Z) ^ 3 := by ring

end ScalarBlindingSPA
