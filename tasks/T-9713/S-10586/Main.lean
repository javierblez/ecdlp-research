import Mathlib

namespace ECDLP.R1081

/-- Point `(u, v)` lies on the twisted Edwards curve `a*u^2 + v^2 = 1 + d*u^2*v^2`. -/
def OnTwEd {K : Type*} [Field K] (a d u v : K) : Prop :=
  a * u ^ 2 + v ^ 2 = 1 + d * u ^ 2 * v ^ 2

/-- Point `(x, y)` lies on the Montgomery curve `B*y^2 = x^3 + A*x^2 + x`. -/
def OnMont {K : Type*} [Field K] (A B x y : K) : Prop :=
  B * y ^ 2 = x ^ 3 + A * x ^ 2 + x

/-- Montgomery `A` coefficient of the twisted Edwards curve with parameters `a, d`. -/
def montA {K : Type*} [Field K] (a d : K) : K :=
  2 * (a + d) / (a - d)

/-- Montgomery `B` coefficient of the twisted Edwards curve with parameters `a, d`. -/
def montB {K : Type*} [Field K] (a d : K) : K :=
  4 / (a - d)

/-- Forward map, x-coordinate: `x = (1 + v) / (1 - v)`. -/
def edToMontX {K : Type*} [Field K] (v : K) : K :=
  (1 + v) / (1 - v)

/-- Forward map, y-coordinate: `y = (1 + v) / ((1 - v) * u)`. -/
def edToMontY {K : Type*} [Field K] (u v : K) : K :=
  (1 + v) / ((1 - v) * u)

/-- Backward map, u-coordinate: `u = x / y`. -/
def montToEdU {K : Type*} [Field K] (x y : K) : K :=
  x / y

/-- Backward map, v-coordinate: `v = (x - 1) / (x + 1)`. -/
def montToEdV {K : Type*} [Field K] (x : K) : K :=
  (x - 1) / (x + 1)

/-- H2 (R1081): the Montgomery-to-twisted-Edwards map is the exact two-sided
inverse of the forward map away from the exceptional locus, and it preserves
curve membership backward. -/
def H2 (K : Type*) [Field K] : Prop :=
  (∀ u v : K, (2 : K) ≠ 0 → u ≠ 0 → 1 - v ≠ 0 → 1 + v ≠ 0 →
      montToEdU (edToMontX v) (edToMontY u v) = u ∧
      montToEdV (edToMontX v) = v) ∧
  (∀ x y : K, (2 : K) ≠ 0 → x ≠ 0 → y ≠ 0 → x + 1 ≠ 0 →
      edToMontX (montToEdV x) = x ∧
      edToMontY (montToEdU x y) (montToEdV x) = y) ∧
  (∀ a d x y : K, a - d ≠ 0 → x ≠ 0 → y ≠ 0 → x + 1 ≠ 0 →
      OnMont (montA a d) (montB a d) x y →
      OnTwEd a d (montToEdU x y) (montToEdV x))

theorem h2_proof {K : Type*} [Field K] : ECDLP.R1081.H2 K := by
  refine ⟨?_, ?_, ?_⟩
  · -- Edwards -> Montgomery -> Edwards roundtrip.
    intro u v h2 hu h1mv h1pv
    have hx1 : edToMontX v + 1 ≠ 0 := by
      unfold edToMontX
      have heq : (1 + v) / (1 - v) + 1 = 2 / (1 - v) := by
        field_simp
        ring
      rw [heq]
      exact div_ne_zero h2 h1mv
    have hy : edToMontY u v ≠ 0 := by
      unfold edToMontY
      exact div_ne_zero h1pv (mul_ne_zero h1mv hu)
    constructor
    · unfold montToEdU edToMontX edToMontY
      field_simp [h2, hu, h1mv, h1pv]
    · unfold montToEdV edToMontX
      field_simp [h1mv]
      ring_nf
      rw [mul_assoc, inv_mul_cancel₀ h2, mul_one]
  · -- Montgomery -> Edwards -> Montgomery roundtrip.
    intro x y h2 hx hy hx1
    have h1mv : (1 : K) - montToEdV x ≠ 0 := by
      unfold montToEdV
      have heq : (1 : K) - (x - 1) / (x + 1) = 2 / (x + 1) := by
        field_simp
        ring
      rw [heq]
      exact div_ne_zero h2 hx1
    have hu : montToEdU x y ≠ 0 := by
      unfold montToEdU
      exact div_ne_zero hx hy
    constructor
    · unfold edToMontX montToEdV
      field_simp [hx1]
      ring_nf
      rw [mul_assoc, inv_mul_cancel₀ h2, mul_one]
    · unfold edToMontY montToEdU montToEdV
      field_simp [hx, hy, hx1]
      ring_nf
      rw [mul_assoc, inv_mul_cancel₀ h2, mul_one]
  · -- Backward soundness: Montgomery membership implies Edwards membership.
    intro a d x y had hx hy hx1 hon
    -- Clear the `(a - d)` denominator in the Montgomery equation once.
    have h4 : 4 * y ^ 2 = (a - d) * x ^ 3 + 2 * (a + d) * x ^ 2 + (a - d) * x := by
      unfold OnMont montA montB at hon
      field_simp at hon
      linear_combination hon
    unfold OnTwEd montToEdU montToEdV
    field_simp
    linear_combination -x * h4

end ECDLP.R1081
