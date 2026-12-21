import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace B19C_1

def edToMont {F : Type*} [Field F] (x y : F) : F × F :=
  ((1 + y) / (1 - y), (1 + y) / ((1 - y) * x))

def montToEd {F : Type*} [Field F] (u v : F) : F × F :=
  (u / v, (u - 1) / (u + 1))

/-- BBJLP (2008) Bidirectional Birational Equivalence between Twisted Edwards
    `a*x^2 + y^2 = 1 + d*x^2*y^2` and Montgomery `B*v^2 = u^3 + A*u^2 + u`
    (`A = 2*(a+d)/(a-d)`, `B = 4/(a-d)`) over ANY field `F` with `2 ≠ 0` and `a ≠ d`. -/
theorem twisted_edwards_montgomery_birational {F : Type*} [Field F] (a d : F)
    (h2 : (2 : F) ≠ 0) (had : a - d ≠ 0) :
    let A := 2 * (a + d) / (a - d)
    let B := 4 / (a - d)
    (∀ x y : F, x ≠ 0 → 1 - y ≠ 0 → 1 + y ≠ 0 →
      a * x ^ 2 + y ^ 2 = 1 + d * x ^ 2 * y ^ 2 →
      let p := edToMont x y
      B * p.2 ^ 2 = p.1 ^ 3 + A * p.1 ^ 2 + p.1 ∧ montToEd p.1 p.2 = (x, y)) ∧
    (∀ u v : F, u ≠ 0 → v ≠ 0 → u + 1 ≠ 0 →
      B * v ^ 2 = u ^ 3 + A * u ^ 2 + u →
      let q := montToEd u v
      a * q.1 ^ 2 + q.2 ^ 2 = 1 + d * q.1 ^ 2 * q.2 ^ 2 ∧ edToMont q.1 q.2 = (u, v)) := by
  dsimp only
  constructor
  · intro x y hx h1my h1py hed
    unfold edToMont montToEd; dsimp only
    constructor
    · field_simp
      have h1 : 1 - y ^ 2 = (a - d * y ^ 2) * x ^ 2 := by
        calc 1 - y ^ 2 = (1 + d * x ^ 2 * y ^ 2) - d * x ^ 2 * y ^ 2 - y ^ 2 := by ring
          _ = (a * x ^ 2 + y ^ 2) - d * x ^ 2 * y ^ 2 - y ^ 2 := by rw [← hed]
          _ = (a - d * y ^ 2) * x ^ 2 := by ring
      calc 4 * (1 + y) * (1 - y)
          = 4 * (1 - y ^ 2) := by ring
        _ = 4 * ((a - d * y ^ 2) * x ^ 2) := by rw [h1]
        _ = x ^ 2 * ((1 + y) * ((a - d) * (1 + y) + (1 - y) * 2 * (a + d)) + (a - d) * (1 - y) ^ 2) := by ring
    · have hden : (1 + y) / (1 - y) + 1 ≠ 0 := by
        have h : (1 + y) / (1 - y) + 1 = 2 / (1 - y) := by field_simp; ring
        rw [h]; exact div_ne_zero h2 h1my
      apply Prod.ext
      · field_simp
      · calc ((1 + y) / (1 - y) - 1) / ((1 + y) / (1 - y) + 1)
            = (2 * y / (1 - y)) / (2 / (1 - y)) := by
                congr 1
                · field_simp; ring
                · field_simp; ring
          _ = y := by field_simp
  · intro u v hu hv hu1 hmont
    unfold edToMont montToEd; dsimp only
    constructor
    · have h4v : 4 * v ^ 2 = u * (a * (u + 1) ^ 2 - d * (u - 1) ^ 2) := by
        have hm := congrArg (· * (a - d)) hmont
        have hlhs : 4 / (a - d) * v ^ 2 * (a - d) = 4 * v ^ 2 := by field_simp
        have hrhs : (u ^ 3 + 2 * (a + d) / (a - d) * u ^ 2 + u) * (a - d) =
            u * (a * (u + 1) ^ 2 - d * (u - 1) ^ 2) := by field_simp; ring
        rw [hlhs, hrhs] at hm
        exact hm
      have hdiff : (a * u ^ 2 * (u + 1) ^ 2 + (u - 1) ^ 2 * v ^ 2) -
          ((u + 1) ^ 2 * v ^ 2 + d * u ^ 2 * (u - 1) ^ 2) = 0 := by
        calc (a * u ^ 2 * (u + 1) ^ 2 + (u - 1) ^ 2 * v ^ 2) -
              ((u + 1) ^ 2 * v ^ 2 + d * u ^ 2 * (u - 1) ^ 2)
            = u * (u * (a * (u + 1) ^ 2 - d * (u - 1) ^ 2) - 4 * v ^ 2) := by ring
          _ = u * (4 * v ^ 2 - 4 * v ^ 2) := by rw [← h4v]
          _ = 0 := by ring
      have heq : a * u ^ 2 * (u + 1) ^ 2 + (u - 1) ^ 2 * v ^ 2 =
          (u + 1) ^ 2 * v ^ 2 + d * u ^ 2 * (u - 1) ^ 2 := sub_eq_zero.mp hdiff
      field_simp
      calc a * u ^ 2 * (u + 1) ^ 2 + v ^ 2 * (u - 1) ^ 2
          = a * u ^ 2 * (u + 1) ^ 2 + (u - 1) ^ 2 * v ^ 2 := by ring
        _ = (u + 1) ^ 2 * v ^ 2 + d * u ^ 2 * (u - 1) ^ 2 := heq
        _ = v ^ 2 * (u + 1) ^ 2 + u ^ 2 * (u - 1) ^ 2 * d := by ring
    · have h1m : 1 - (u - 1) / (u + 1) ≠ 0 := by
        have h : 1 - (u - 1) / (u + 1) = 2 / (u + 1) := by field_simp; ring
        rw [h]; exact div_ne_zero h2 hu1
      have h1p : 1 + (u - 1) / (u + 1) = 2 * u / (u + 1) := by field_simp; ring
      have h1m' : 1 - (u - 1) / (u + 1) = 2 / (u + 1) := by field_simp; ring
      apply Prod.ext
      · rw [h1p, h1m']; field_simp
      · rw [h1p, h1m']; field_simp

end B19C_1
