import Mathlib
import Mathlib.Tactic

/-- 2D Gauss-Lagrange lattice reduction over ℤ.

This file formalizes, with zero `sorry` and zero custom axioms:
1. Determinant preservation under a Gauss-Lagrange step:
     det(v, u − q·v) = −det(u, v)
2. Lagrange's identity and the norm update:
     det(u, v)² = N(u) N(v) − ⟨u, v⟩²
     N(u − q·v) = N(u) − 2q⟨u, v⟩ + q² N(v)
3. The exact Hermite bound for a Gauss-Lagrange reduced basis:
     N(u) ≤ N(v) ∧ (2⟨u, v⟩)² ≤ N(u)² ⟹ 3 N(u) N(v) ≤ 4 det(u, v)² ∧ 3 N(u)² ≤ 4 det(u, v)²
-/

-- Vectors in ℤ² are represented as pairs of integers.
def det (u v : ℤ × ℤ) : ℤ :=
  u.1 * v.2 - u.2 * v.1

-- Squared Euclidean norm of a vector in ℤ².
def normSq (u : ℤ × ℤ) : ℤ :=
  u.1 ^ 2 + u.2 ^ 2

-- Standard inner (dot) product on ℤ².
def dotProd (u v : ℤ × ℤ) : ℤ :=
  u.1 * v.1 + u.2 * v.2

-- Subtract q·v from u componentwise: (u₁ − q v₁, u₂ − q v₂).
def subMul (u v : ℤ × ℤ) (q : ℤ) : ℤ × ℤ :=
  (u.1 - q * v.1, u.2 - q * v.2)

-- The squared norm is always nonnegative (a sum of squares).
lemma normSq_nonneg (u : ℤ × ℤ) : 0 <= normSq u := by
  simp [normSq]
  <;> nlinarith [sq_nonneg u.1, sq_nonneg u.2]

-- 1. Gauss-Lagrange step determinant preservation:
--    det(v, u − q·v) = −det(u, v)
theorem det_preservation (u v : ℤ × ℤ) (q : ℤ) :
    det v (subMul u v q) = - det u v := by
  simp [det, subMul]
  <;> ring
  <;> linarith

-- 2a. Lagrange's identity:
--    det(u, v)² = N(u) N(v) − ⟨u, v⟩²
theorem lagrangeIdentity (u v : ℤ × ℤ) :
    (det u v) ^ 2 = normSq u * normSq v - (dotProd u v) ^ 2 := by
  simp [det, normSq, dotProd, pow_two]
  <;> ring
  <;> linarith

-- 2b. Norm update under a Gauss-Lagrange step:
--    N(u − q·v) = N(u) − 2q⟨u, v⟩ + q² N(v)
theorem normUpdate (u v : ℤ × ℤ) (q : ℤ) :
    normSq (subMul u v q) = normSq u - 2 * q * (dotProd u v) + q ^ 2 * normSq v := by
  simp [normSq, subMul, dotProd, pow_two]
  <;> ring
  <;> linarith

-- 3a. First half of the exact Hermite bound:
--    N(u) ≤ N(v) ∧ (2⟨u, v⟩)² ≤ N(u)² ⟹ 3 N(u) N(v) ≤ 4 det(u, v)²
theorem hermitBound (u v : ℤ × ℤ) (hn : normSq u <= normSq v)
    (hc : (2 * dotProd u v) ^ 2 <= (normSq u) ^ 2) :
    3 * normSq u * normSq v <= 4 * (det u v) ^ 2 := by
  have h₁ : 0 <= normSq u := normSq_nonneg u
  have h₂ : 0 <= normSq v := normSq_nonneg v
  have h₃ : (2 * dotProd u v) ^ 2 <= normSq u * normSq v := by
    -- (2·dotProd)² ≤ N(u)² and N(u) ≤ N(v), N(u) ≥ 0 give (2·dotProd)² ≤ N(u) N(v)
    have h₃₁ : (normSq u) ^ 2 <= normSq u * normSq v := by
      nlinarith [mul_nonneg h₁ (sub_nonneg.mpr hn)]
    linarith
  have h₄ : 4 * (dotProd u v) ^ 2 <= normSq u * normSq v := by
    -- (2·dotProd)² = 4·dotProd²
    have h₄₁ : (2 * dotProd u v) ^ 2 = 4 * (dotProd u v) ^ 2 := by ring
    linarith
  -- Lagrange's identity: det(u,v)² = N(u)N(v) − dotProd²
  have h₅ : (det u v) ^ 2 = normSq u * normSq v - (dotProd u v) ^ 2 := by
    have h₅₁ := lagrangeIdentity u v
    linarith
  have h₆ : 3 * normSq u * normSq v <= 4 * (det u v) ^ 2 := by
    nlinarith [sq_nonneg (dotProd u v), h₄, h₅]
  exact h₆

-- 3b. Second half of the exact Hermite bound:
--    N(u) ≤ N(v) ∧ (2⟨u, v⟩)² ≤ N(u)² ⟹ 3 N(u)² ≤ 4 det(u, v)²
theorem hermitBoundNorm (u v : ℤ × ℤ) (hn : normSq u <= normSq v)
    (hc : (2 * dotProd u v) ^ 2 <= (normSq u) ^ 2) :
    3 * (normSq u) ^ 2 <= 4 * (det u v) ^ 2 := by
  have h₁ : 0 <= normSq u := normSq_nonneg u
  have h₂ : 3 * normSq u * normSq u <= 3 * normSq u * normSq v := by
    -- N(u) ≤ N(v) and 3·N(u) ≥ 0, so 3·N(u)² ≤ 3·N(u)·N(v)
    have h₂₁ : 0 <= 3 * normSq u := by nlinarith
    nlinarith [mul_nonneg h₂₁ (sub_nonneg.mpr hn)]
  have h₃ : 3 * normSq u * normSq v <= 4 * (det u v) ^ 2 := hermitBound u v hn hc
  linarith
