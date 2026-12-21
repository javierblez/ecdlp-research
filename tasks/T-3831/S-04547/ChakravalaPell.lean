import Mathlib.Tactic

/-!
# Brahmagupta-Bhaskara-Chakravala Pell Equation Composition Laws (D-05/D-07)

Original Lean 4 + Mathlib formalization of the exact Bhavana/Samasa composition
laws for Pell equations `x^2 - D * y^2 = k` (`T-0001` quadratic-field units and
continued-fraction/infrastructure DLP):

1. `pell_samasa_mul`: **Brahmagupta (628 CE) composition identity** over any
   `CommRing R`: `(x1*x2 + D*y1*y2)^2 - D*(x1*y2 + y1*x2)^2 = (x1^2 - D*y1^2)*(x2^2 - D*y2^2)`.
2. `pell_samasa_double`: exact doubling law `(x^2 + D*y^2)^2 - D*(2*x*y)^2 = (x^2 - D*y^2)^2`
   (fast binary powering of fundamental Pell units!).
3. `pell_unit_inv`: if `x^2 - D*y^2 = 1`, then `(x, y) * (x, -y) = (1, 0)` in `ℤ[√D]`!
4. `pell_power_norm`: if `x^2 - D*y^2 = k`, then the `n`-th power `(x_n, y_n)`
   satisfies `x_n^2 - D*y_n^2 = k^n` identically (in particular `k = 1 ⇒ = 1`,
   `k = -1 ⇒ = (-1)^n`!).
5. `chakravala_step_exact`: Bhaskara II's (1150 CE) Chakravala scaling step:
   composing `(a, b)` (`a^2 - D*b^2 = k`) with `(m, 1)` (`m^2 - D = k*k'`) yields
   `((a*m + D*b) / |k|)^2 - D * ((a + b*m) / |k|)^2 = k'` (cleared-denominator exact identity!).
6. `pell_neg_one_squares_to_one`: solving `x^2 - D*y^2 = -1` immediately yields
   the positive unit `(x^2 + D*y^2)^2 - D*(2*x*y)^2 = 1`!
-/

namespace ChakravalaPell

/-- Multiplication in `R[√D]`. -/
def pm {R : Type*} [CommRing R] (D : R) (u v : R × R) : R × R :=
  (u.1 * v.1 + D * u.2 * v.2, u.1 * v.2 + u.2 * v.1)

/-- Norm `N(x + y√D) = x^2 - D*y^2`. -/
def pn {R : Type*} [CommRing R] (D : R) (u : R × R) : R :=
  u.1 ^ 2 - D * u.2 ^ 2

/-- Binary powering in `R[√D]`. -/
def ppow {R : Type*} [CommRing R] (D : R) (u : R × R) : ℕ → R × R
  | 0 => (1, 0)
  | n + 1 => pm D u (ppow D u n)

/-- **1. Brahmagupta Samasa composition identity**. -/
theorem pell_samasa_mul {R : Type*} [CommRing R] (D : R) (u v : R × R) :
    pn D (pm D u v) = pn D u * pn D v := by
  unfold pn pm; ring

/-- **2. Doubling formula**: `N(u^2) = N(u)^2` explicitly as `(x^2 + D*y^2, 2*x*y)`. -/
theorem pell_samasa_double {R : Type*} [CommRing R] (D x y : R) :
    (x ^ 2 + D * y ^ 2) ^ 2 - D * (2 * x * y) ^ 2 = (x ^ 2 - D * y ^ 2) ^ 2 := by
  ring

/-- **3. Exact unit inverse**: `x^2 - D*y^2 = 1 ⇒ (x, y) * (x, -y) = (1, 0)`. -/
theorem pell_unit_inv {R : Type*} [CommRing R] {D x y : R} (hu : x ^ 2 - D * y ^ 2 = 1) :
    pm D (x, y) (x, -y) = (1, 0) := by
  unfold pm
  exact Prod.ext (by linear_combination hu) (by ring)

/-- **4. Power norm law**: `N(u^n) = N(u)^n` for ALL `n : ℕ`. -/
theorem pell_power_norm {R : Type*} [CommRing R] (D : R) (u : R × R) :
    ∀ n : ℕ, pn D (ppow D u n) = (pn D u) ^ n
  | 0 => by simp [ppow, pn]
  | n + 1 => by
    simp only [ppow]
    rw [pell_samasa_mul, pell_power_norm D u n, pow_succ']

/-- **5. Chakravala exact scaling identity**: `(a*m + D*b)^2 - D*(a + b*m)^2 = k^2 * k'`. -/
theorem chakravala_step_exact {R : Type*} [CommRing R] {D a b m k k' : R}
    (h1 : a ^ 2 - D * b ^ 2 = k) (h2 : m ^ 2 - D = k * k') :
    (a * m + D * b) ^ 2 - D * (a + b * m) ^ 2 = k ^ 2 * k' := by
  have hm := pell_samasa_mul D (a, b) (m, 1)
  unfold pn pm at hm
  dsimp only at hm
  calc (a * m + D * b) ^ 2 - D * (a + b * m) ^ 2
      = (a * m + D * b * 1) ^ 2 - D * (a * 1 + b * m) ^ 2 := by ring
    _ = (a ^ 2 - D * b ^ 2) * (m ^ 2 - D * 1 ^ 2) := hm
    _ = k * (k * k') := by rw [h1, one_pow, mul_one, h2]
    _ = k ^ 2 * k' := by ring

/-- **6. Negative-Pell doubling**: `x^2 - D*y^2 = -1 ⇒ (x^2 + D*y^2)^2 - D*(2*x*y)^2 = 1`. -/
theorem pell_neg_one_squares_to_one {R : Type*} [CommRing R] {D x y : R}
    (hneg : x ^ 2 - D * y ^ 2 = -1) :
    (x ^ 2 + D * y ^ 2) ^ 2 - D * (2 * x * y) ^ 2 = 1 := by
  rw [pell_samasa_double, hneg]; ring

end ChakravalaPell
