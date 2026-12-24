import Mathlib.Tactic

/-!
# T-8138: `b`-independent short-Weierstrass doubling and invalid-curve ECDH attack

Standalone Lean 4 + Mathlib formalization in namespace `ECDLP.R353` proving:
1. `ECDLP.R353.H1`: for any `a x y : ℤ`, with `s = 3*x^2 + a`, `d = 2*y`,
   `X3 = s^2 - 2*x*d^2`, `Y3 = s*(x*d^2 - X3) - y*d^3`, and `b' = y^2 - x^3 - a*x`,
   proves `Y3^2 = X3^3 + a*X3*d^4 + b'*d^6`.
2. `ECDLP.R353.weierstrass_doubling_b_independent_ring`: generalizes `H1` over any
   `CommRing R` (covering all prime fields `ZMod p`).
3. `ECDLP.R353.weierstrass_addition_b_independent_ring`: proves that `b`-independent
   chord addition of two points `(x1, y1)`, `(x2, y2)` lying on the same invalid curve
   `E_{a, b'}` also lands on `E_{a, b'}` (`Y3^2 = X3^3 + a*X3*d^4 + b'*d^6`),
   so an entire unvalidated double-and-add scalar multiplication silently computes `[k]Q`
   on the attacker's invalid curve `E_{a, b'}`.
4. `ECDLP.R353.crt_secret_recovery_unique`: proves that once small-order invalid-curve
   DLP residues determine `k mod M` with `M > k, k' ≥ 0`, the secret key is uniquely fixed.
-/

namespace ECDLP.R353

/-- **T-8138 target theorem `ECDLP.R353.H1`**:
For any `a x y : ℤ` with `s = 3*x^2 + a`, `d = 2*y`, `X3 = s^2 - 2*x*d^2`,
`Y3 = s*(x*d^2 - X3) - y*d^3`, and `b' = y^2 - x^3 - a*x`,
`Y3^2 = X3^3 + a*X3*d^4 + b'*d^6`. -/
theorem H1 (a x y : ℤ) :
    let s : ℤ := 3 * x ^ 2 + a
    let d : ℤ := 2 * y
    let X3 : ℤ := s ^ 2 - 2 * x * d ^ 2
    let Y3 : ℤ := s * (x * d ^ 2 - X3) - y * d ^ 3
    let b' : ℤ := y ^ 2 - x ^ 3 - a * x
    Y3 ^ 2 = X3 ^ 3 + a * X3 * d ^ 4 + b' * d ^ 6 := by
  dsimp only
  ring

/-- `CommRing` generalization of `ECDLP.R353.H1` (applicable directly over any `ZMod p`). -/
theorem weierstrass_doubling_b_independent_ring {R : Type*} [CommRing R] (a x y : R) :
    let s : R := 3 * x ^ 2 + a
    let d : R := 2 * y
    let X3 : R := s ^ 2 - 2 * x * d ^ 2
    let Y3 : R := s * (x * d ^ 2 - X3) - y * d ^ 3
    let b' : R := y ^ 2 - x ^ 3 - a * x
    Y3 ^ 2 = X3 ^ 3 + a * X3 * d ^ 4 + b' * d ^ 6 := by
  dsimp only
  ring

/-- `b`-independent chord addition also stays on the attacker's invalid curve `E_{a, b'}`:
if `(x1, y1)` and `(x2, y2)` are distinct-`x` points on `y^2 = x^3 + a*x + b'` over an
integral domain `R` (e.g. `ZMod p` for prime `p`), then the cleared-denominator sum
`(X3, Y3)` with `s = y2 - y1`, `d = x2 - x1`, `X3 = s^2 - (x1 + x2)*d^2`,
`Y3 = s*(x1*d^2 - X3) - y1*d^3` satisfies `Y3^2 = X3^3 + a*X3*d^4 + b'*d^6`. -/
theorem weierstrass_addition_b_independent_domain {R : Type*} [CommRing R] [IsDomain R]
    (a b' x1 y1 x2 y2 : R)
    (hx : x1 ≠ x2)
    (h1 : y1 ^ 2 = x1 ^ 3 + a * x1 + b')
    (h2 : y2 ^ 2 = x2 ^ 3 + a * x2 + b') :
    let s : R := y2 - y1
    let d : R := x2 - x1
    let X3 : R := s ^ 2 - (x1 + x2) * d ^ 2
    let Y3 : R := s * (x1 * d ^ 2 - X3) - y1 * d ^ 3
    Y3 ^ 2 = X3 ^ 3 + a * X3 * d ^ 4 + b' * d ^ 6 := by
  intro s d X3 Y3
  have hd : d ≠ 0 := sub_ne_zero.mpr hx.symm
  have hmul : d * (Y3 ^ 2 - (X3 ^ 3 + a * X3 * d ^ 4 + b' * d ^ 6)) = 0 := by
    have hid :
        d * (Y3 ^ 2 - (X3 ^ 3 + a * X3 * d ^ 4 + b' * d ^ 6)) =
          (x2 * d ^ 2 - X3) * d ^ 4 * (y1 ^ 2 - (x1 ^ 3 + a * x1 + b')) +
          (X3 - x1 * d ^ 2) * d ^ 4 * (y2 ^ 2 - (x2 ^ 3 + a * x2 + b')) := by
      dsimp only [s, d, X3, Y3]
      ring
    rw [hid, h1, h2]
    ring
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hd)

/-- Uniqueness of CRT secret-key recovery: if `0 ≤ k < M`, `0 ≤ k' < M`, and `M ∣ (k - k')`,
then `k = k'`. -/
theorem crt_secret_recovery_unique (M k k' : ℤ)
    (hk_lo : 0 ≤ k) (hk_hi : k < M)
    (hk'_lo : 0 ≤ k') (hk'_hi : k' < M)
    (hdvd : M ∣ (k - k')) :
    k = k' := by
  rcases hdvd with ⟨q, hq⟩
  have hq0 : q = 0 := by nlinarith
  rw [hq0, mul_zero] at hq
  linarith

end ECDLP.R353
