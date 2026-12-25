import Mathlib.Tactic

/-!
# T-8500 companion: ramified Eisenstein sqrt(-3) algebra and Vélu 3-isogeny

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, or custom syntax) in namespace `ECDLP.R408J0`
proving `ECDLP.R408J0.H1` over any commutative ring (and its `ℤ` and `Field`
specializations): whenever `beta^2 + beta + 1 = 0` and `s = 2*beta + 1`,
one has `s^2=-3`, `s^6=-27`, `s=(1-beta)*beta`, and
`(1-beta)*(1-beta^2)=3`; for any `(x,y)` on `E_b:y^2=x^3+b`, the cleared
Vélu 3-isogeny identity `(y*(x^3-8b))^2=(x^3+4b)^3-27b x^6` holds; and over
a field with `x != 0`, the divided map
`((x^3+4b)/x^2, y*(x^3-8b)/x^3)` lies on `E_{-27b}: Y^2=X^3-27b`.
-/

namespace ECDLP.R408J0

section CommRing

variable {R : Type*} [CommRing R]

/-- **T-8500 target theorem `ECDLP.R408J0.H1` over a commutative ring**:
ramified Eisenstein identities and the cleared Vélu 3-isogeny identity. -/
theorem H1_ring (beta : R) (hbeta : beta ^ 2 + beta + 1 = 0) :
    let s : R := 2 * beta + 1
    s ^ 2 = -3 ∧
    s ^ 6 = -27 ∧
    s = (1 - beta) * beta ∧
    (1 - beta) * (1 - beta ^ 2) = 3 ∧
    ∀ b x y : R, y ^ 2 = x ^ 3 + b →
      (y * (x ^ 3 - 8 * b)) ^ 2 =
        (x ^ 3 + 4 * b) ^ 3 - 27 * b * x ^ 6 := by
  intro s
  have hs2 : s ^ 2 = -3 := by
    dsimp only [s]
    linear_combination 4 * hbeta
  have hs6 : s ^ 6 = -27 := by
    calc
      s ^ 6 = (s ^ 2) ^ 3 := by ring
      _ = (-3) ^ 3 := by rw [hs2]
      _ = -27 := by norm_num
  have hslin : s = (1 - beta) * beta := by
    dsimp only [s]
    linear_combination hbeta
  have hprod : (1 - beta) * (1 - beta ^ 2) = 3 := by
    linear_combination (beta - 2) * hbeta
  have hclear : ∀ b x y : R, y ^ 2 = x ^ 3 + b →
      (y * (x ^ 3 - 8 * b)) ^ 2 =
        (x ^ 3 + 4 * b) ^ 3 - 27 * b * x ^ 6 := by
    intro b x y hy
    calc
      (y * (x ^ 3 - 8 * b)) ^ 2 = y ^ 2 * (x ^ 3 - 8 * b) ^ 2 := by ring
      _ = (x ^ 3 + b) * (x ^ 3 - 8 * b) ^ 2 := by rw [hy]
      _ = (x ^ 3 + 4 * b) ^ 3 - 27 * b * x ^ 6 := by ring
  exact ⟨hs2, hs6, hslin, hprod, hclear⟩

end CommRing

/-- **T-8500 target theorem `ECDLP.R408J0.H1` specialized to `ℤ`**. -/
theorem H1 (beta : ℤ) (hbeta : beta ^ 2 + beta + 1 = 0) :
    let s : ℤ := 2 * beta + 1
    s ^ 2 = -3 ∧
    s ^ 6 = -27 ∧
    s = (1 - beta) * beta ∧
    (1 - beta) * (1 - beta ^ 2) = 3 ∧
    ∀ b x y : ℤ, y ^ 2 = x ^ 3 + b →
      (y * (x ^ 3 - 8 * b)) ^ 2 =
        (x ^ 3 + 4 * b) ^ 3 - 27 * b * x ^ 6 :=
  H1_ring beta hbeta

section Field

variable {K : Type*} [Field K]

/-- **T-8500 field-level `ECDLP.R408J0.H1`**: the divided Vélu 3-isogeny
map lies on `E_{-27b}` whenever `x != 0`. -/
theorem H1_field (beta b x y : K)
    (_hbeta : beta ^ 2 + beta + 1 = 0)
    (hx : x ≠ 0) (hy : y ^ 2 = x ^ 3 + b) :
    let X : K := (x ^ 3 + 4 * b) / x ^ 2
    let Y : K := y * (x ^ 3 - 8 * b) / x ^ 3
    Y ^ 2 = X ^ 3 - 27 * b := by
  intro X Y
  have hclear : (y * (x ^ 3 - 8 * b)) ^ 2 =
      (x ^ 3 + 4 * b) ^ 3 - 27 * b * x ^ 6 := by
    calc
      (y * (x ^ 3 - 8 * b)) ^ 2 = y ^ 2 * (x ^ 3 - 8 * b) ^ 2 := by ring
      _ = (x ^ 3 + b) * (x ^ 3 - 8 * b) ^ 2 := by rw [hy]
      _ = (x ^ 3 + 4 * b) ^ 3 - 27 * b * x ^ 6 := by ring
  have hYsq : Y ^ 2 = (y * (x ^ 3 - 8 * b)) ^ 2 / x ^ 6 := by
    dsimp only [Y]
    rw [div_pow]
    ring
  have hXcube : X ^ 3 = (x ^ 3 + 4 * b) ^ 3 / x ^ 6 := by
    dsimp only [X]
    rw [div_pow]
    ring
  rw [hYsq, hXcube, hclear]
  field_simp [hx]

end Field

end ECDLP.R408J0
