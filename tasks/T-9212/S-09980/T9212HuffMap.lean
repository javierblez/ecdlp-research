import Mathlib.Tactic

/-!
# T-9212 (`ECDLP.R397.H2`): Huff-to-Weierstrass birational map and discriminant

Standalone Lean 4 + Mathlib formalization over arbitrary commutative rings.
-/

namespace ECDLP.R397

/-- Short-Weierstrass coefficient `A_w = -3(a^4 - a^2 b^2 + b^4)`. -/
def huffAw {R : Type*} [CommRing R] (a b : R) : R :=
  -3 * (a ^ 4 - a ^ 2 * b ^ 2 + b ^ 4)

/-- Short-Weierstrass coefficient `B_w = (a^2+b^2)(2a^4-5a^2b^2+2b^4)`. -/
def huffBw {R : Type*} [CommRing R] (a b : R) : R :=
  (a ^ 2 + b ^ 2) * (2 * a ^ 4 - 5 * a ^ 2 * b ^ 2 + 2 * b ^ 4)

/-- Short-Weierstrass coordinate `X = 3u + (a^2+b^2)`. -/
def huffWX {R : Type*} [CommRing R] (a b u : R) : R :=
  3 * u + (a ^ 2 + b ^ 2)

/-- **`ECDLP.R397.H2`**: over any commutative ring:
1. on the Huff curve `a x(y^2-1) = b y(x^2-1)`, the cleared-denominator
   birational map identity
   `(abx(ay-bx))^2 y = (-abx)(-abx+a^2y)(-abx+b^2y)` holds;
2. on `v^2 = u(u+a^2)(u+b^2)`, setting `X=3u+(a^2+b^2)` gives
   `27 v^2 = X^3 + A_w X + B_w`, and when `s^2=27` the literal short form
   `Y^2 = X^3 + A_w X + B_w` holds with `Y=s v`;
3. exact discriminant `4 A_w^3 + 27 B_w^2 = -729 a^4 b^4 (a^2-b^2)^2`. -/
theorem H2 {R : Type*} [CommRing R] :
    (∀ a b x y : R, a * x * (y ^ 2 - 1) = b * y * (x ^ 2 - 1) →
      (a * b * x * (a * y - b * x)) ^ 2 * y =
        (-a * b * x) * (-a * b * x + a ^ 2 * y) *
          (-a * b * x + b ^ 2 * y)) ∧
    (∀ a b u v : R, v ^ 2 = u * (u + a ^ 2) * (u + b ^ 2) →
      27 * v ^ 2 =
        huffWX a b u ^ 3 + huffAw a b * huffWX a b u + huffBw a b) ∧
    (∀ a b u v s : R, s ^ 2 = 27 →
      v ^ 2 = u * (u + a ^ 2) * (u + b ^ 2) →
      (s * v) ^ 2 =
        huffWX a b u ^ 3 + huffAw a b * huffWX a b u + huffBw a b) ∧
    (∀ a b : R,
      4 * huffAw a b ^ 3 + 27 * huffBw a b ^ 2 =
        -729 * a ^ 4 * b ^ 4 * (a ^ 2 - b ^ 2) ^ 2) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b x y h
    linear_combination
      (a ^ 2 * b ^ 2 * x * (a * y - b * x)) * h
  · intro a b u v h
    simp only [huffWX, huffAw, huffBw]
    linear_combination 27 * h
  · intro a b u v s hs h
    rw [mul_pow, hs]
    rw [show v ^ 2 = u * (u + a ^ 2) * (u + b ^ 2) from h]
    simp only [huffWX, huffAw, huffBw]
    ring
  · intro a b
    simp only [huffAw, huffBw]
    ring

end ECDLP.R397
