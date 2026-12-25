import Mathlib.Tactic

/-!
# T-8526 (ECDLP.R1028.H1): forward 2-isogeny on `E_{A,B}: y^2 = x^3 + A x^2 + B x`

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, attributes, or custom syntax) in namespace
`ECDLP.R1028`.  With `A' = -2*A` and `B' = A^2 - 4*B`, proves the discriminant
relation, the cleared-denominator CommRing curve-preservation polynomial
identity, and over fields the rational forward 2-isogeny
`phi(x,y) = (y^2/x^2, y*(x^2-B)/x^2)` onto `E_{A',B'}`, plus the translation
`P + T = (B/x, -B*y/x^2)` for `T=(0,0)` and the identity `phi(P+T)=phi(P)`.
-/

namespace ECDLP.R1028

/-- Discriminant factor `16 * B^2 * (A^2 - 4B)` for `E_{A,B}`. -/
def disc {R : Type*} [CommRing R] (A B : R) : R :=
  16 * B ^ 2 * (A ^ 2 - 4 * B)

/-- **Discriminant relation** for `A' = -2A`, `B' = A^2 - 4B`:
`16 * B'^2 * (A'^2 - 4B') = 256 * B * (A^2 - 4B)^2`. -/
theorem disc_relation {R : Type*} [CommRing R] (A B : R) :
    16 * (A ^ 2 - 4 * B) ^ 2 *
        ((-2 * A) ^ 2 - 4 * (A ^ 2 - 4 * B)) =
      256 * B * (A ^ 2 - 4 * B) ^ 2 := by
  ring

/-- Cleared-denominator forward 2-isogeny curve-preservation identity. -/
theorem curve_cleared {R : Type*} [CommRing R] (A B x y : R)
    (hy : y ^ 2 = x ^ 3 + A * x ^ 2 + B * x) :
    (x * y * (x ^ 2 - B)) ^ 2 =
      (y ^ 2) ^ 3 + (-2 * A) * x ^ 2 * (y ^ 2) ^ 2 +
        (A ^ 2 - 4 * B) * x ^ 4 * y ^ 2 := by
  calc
    (x * y * (x ^ 2 - B)) ^ 2 =
        x ^ 2 * (y ^ 2) * (x ^ 2 - B) ^ 2 := by ring
    _ = x ^ 2 * (x ^ 3 + A * x ^ 2 + B * x) * (x ^ 2 - B) ^ 2 := by
      rw [hy]
    _ = (y ^ 2) ^ 3 + (-2 * A) * x ^ 2 * (y ^ 2) ^ 2 +
        (A ^ 2 - 4 * B) * x ^ 4 * y ^ 2 := by
      rw [hy]
      ring

/-- Cleared-denominator translation-by-`(0,0)` curve identity. -/
theorem translation_cleared {R : Type*} [CommRing R] (A B x y : R)
    (hy : y ^ 2 = x ^ 3 + A * x ^ 2 + B * x) :
    B ^ 2 * y ^ 2 = B ^ 3 * x + A * B ^ 2 * x ^ 2 + B ^ 2 * x ^ 3 := by
  rw [hy]
  ring

/-- Field-level `ECDLP.R1028.H1`: forward 2-isogeny preservation, translated
point on curve, and kernel-translation invariance. -/
theorem H1_field {K : Type*} [Field K] (A B x y : K)
    (hB : B ≠ 0) (hx : x ≠ 0)
    (hy : y ^ 2 = x ^ 3 + A * x ^ 2 + B * x) :
    let X : K := y ^ 2 / x ^ 2
    let Y : K := y * (x ^ 2 - B) / x ^ 2
    let xT : K := B / x
    let yT : K := (-B * y) / x ^ 2
    Y ^ 2 = X ^ 3 + (-2 * A) * X ^ 2 + (A ^ 2 - 4 * B) * X ∧
    yT ^ 2 = xT ^ 3 + A * xT ^ 2 + B * xT ∧
    (yT ^ 2) / (xT ^ 2) = X ∧
    (yT * (xT ^ 2 - B)) / (xT ^ 2) = Y := by
  intro X Y xT yT
  have hXeq : X = x + A + B / x := by
    dsimp only [X]
    field_simp [hx]
    linear_combination hy
  have hT_x : xT = B / x := rfl
  have hTx_ne : xT ≠ 0 := by
    dsimp only [xT]
    exact div_ne_zero hB hx
  have hYsq : Y ^ 2 = (x + A + B / x) ^ 3 +
      (-2 * A) * (x + A + B / x) ^ 2 +
      (A ^ 2 - 4 * B) * (x + A + B / x) := by
    dsimp only [Y]
    field_simp [hx]
    rw [hy]
    ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hYsq, hXeq]
  · dsimp only [xT, yT]
    field_simp [hx]
    rw [hy]
    ring
  · dsimp only [xT, yT, X]
    field_simp [hx, hB]
  · dsimp only [xT, yT, Y]
    field_simp [hx, hB]
    ring

/-- Ring-level `ECDLP.R1028.H1` package over any commutative ring. -/
theorem H1 {R : Type*} [CommRing R] (A B x y : R)
    (hy : y ^ 2 = x ^ 3 + A * x ^ 2 + B * x) :
    (16 * (A ^ 2 - 4 * B) ^ 2 *
        ((-2 * A) ^ 2 - 4 * (A ^ 2 - 4 * B)) =
      256 * B * (A ^ 2 - 4 * B) ^ 2) ∧
    ((x * y * (x ^ 2 - B)) ^ 2 =
      (y ^ 2) ^ 3 + (-2 * A) * x ^ 2 * (y ^ 2) ^ 2 +
        (A ^ 2 - 4 * B) * x ^ 4 * y ^ 2) ∧
    (B ^ 2 * y ^ 2 = B ^ 3 * x + A * B ^ 2 * x ^ 2 + B ^ 2 * x ^ 3) :=
  ⟨disc_relation A B, curve_cleared A B x y hy,
    translation_cleared A B x y hy⟩

end ECDLP.R1028
