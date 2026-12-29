import Mathlib.Tactic

/-- β-equivariance of a=0 division polynomials and compressed degree lower bound for j=0 curves E_b : y² = x³ + b.

For any commutative ring R with β³ = 1:
1. ψ₃(β·x) = β·ψ₃(x) where ψ₃(x) = 3x(x³ + 4b)
2. ψ₄,fac(β·x) = ψ₄,fac(x) where ψ₄,fac(x) = x⁶ + 20bx³ - 8b²
3. For n ≥ 2: n² - 1 ≤ 3·d_u + 2 → (n² - 3)/3 ≤ d_u

This formalizes the 3-sparsity yet quadratic degree-growth barrier on j=0 curves:
β-equivariance compresses division polynomials into polynomials in u = x³ (cutting nonzero monomials by 3×),
but compressed degree still grows quadratically as d_u ≥ (n² - 3)/3, preserving the exponential algebraic degree barrier.
-/

theorem psi3_beta_equivariance {R : Type*} [CommRing R] (β x b : R) (h : β ^ 3 = 1) :
    3 * (β * x) * ((β * x) ^ 3 + 4 * b) = β * (3 * x * (x ^ 3 + 4 * b)) := by
  have h₁ : (β * x) ^ 3 = x ^ 3 := by
    calc
      (β * x) ^ 3 = β ^ 3 * x ^ 3 := by ring_nf
      _ = 1 * x ^ 3 := by rw [h]
      _ = x ^ 3 := by ring_nf
  
  rw [h₁]
  calc
    3 * (β * x) * (x ^ 3 + 4 * b) = β * (3 * x) * (x ^ 3 + 4 * b) := by ring_nf
    _ = β * (3 * x * (x ^ 3 + 4 * b)) := by ring_nf

theorem psi4_fac_beta_equivariance {R : Type*} [CommRing R] (β x b : R) (h : β ^ 3 = 1) :
    (β * x) ^ 6 + 20 * b * (β * x) ^ 3 - 8 * b ^ 2 = x ^ 6 + 20 * b * x ^ 3 - 8 * b ^ 2 := by
  have h₁ : (β * x) ^ 3 = x ^ 3 := by
    calc
      (β * x) ^ 3 = β ^ 3 * x ^ 3 := by ring_nf
      _ = 1 * x ^ 3 := by rw [h]
      _ = x ^ 3 := by ring_nf
  
  have h₂ : (β * x) ^ 6 = x ^ 6 := by
    calc
      (β * x) ^ 6 = β ^ 6 * x ^ 6 := by ring_nf
      _ = (β ^ 3) ^ 2 * x ^ 6 := by ring_nf
      _ = 1 ^ 2 * x ^ 6 := by rw [h]
      _ = x ^ 6 := by ring_nf
  
  rw [h₂, h₁]
  <;> ring_nf

theorem compressed_degree_lower_bound (n d_u : ℕ) (hn : 2 ≤ n) (h : n ^ 2 - 1 ≤ 3 * d_u + 2) :
    (n ^ 2 - 3) / 3 ≤ d_u := by
  have h₁ : n ^ 2 - 3 ≤ 3 * d_u := by
    omega
  
  have h₂ : (n ^ 2 - 3) / 3 ≤ d_u := by
    omega
  
  exact h₂
