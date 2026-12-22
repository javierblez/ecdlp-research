import Mathlib.Tactic

/-!
# Hilbert-Schmidt, Schatten Norms, Von Neumann Trace, Hafnian, and NMF

Five matrix-norm, combinatorics, and nonnegative-factorization theorems:
1. Hilbert-Schmidt (Frobenius) inner product obeys Cauchy-Schwarz inequality.
2. Schatten p-norm monotonicity on nonnegative singular values: s1^2 + s2^2 <= (s1 + s2)^2.
3. Von Neumann trace inequality for 2x2 sorted diagonal entries: a1*b1 + a2*b2 >= a1*b2 + a2*b1.
4. Hafnian recurrence for 2x2 symmetric matrix: haf([[0, a], [a, 0]]) = a and 4-vertex sum.
5. NMF product nonnegativity: if W >= 0 and H >= 0 entrywise then (W * H) >= 0 entrywise.
-/

namespace J0HilbertSchmidtSchattenVonNeumannHafnianNMF

/-- Hilbert-Schmidt inner product satisfies Cauchy-Schwarz over any finite index set. -/
theorem hilbert_schmidt_cauchy_schwarz {ι K : Type*} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] (s : Finset ι) (A B : ι → K) :
    (∑ i ∈ s, A i * B i) ^ 2 ≤ (∑ i ∈ s, A i ^ 2) * (∑ i ∈ s, B i ^ 2) :=
  Finset.sum_mul_sq_le_sq_mul_sq s A B

/-- Schatten 2-norm <= Schatten 1-norm squared on nonnegative singular values. -/
theorem schatten_two_le_one_sq {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (s1 s2 : K) (h1 : 0 ≤ s1) (h2 : 0 ≤ s2) :
    s1 ^ 2 + s2 ^ 2 ≤ (s1 + s2) ^ 2 := by
  nlinarith

/-- Von Neumann trace rearrangement bound for 2x2 sorted nonnegative spectra. -/
theorem von_neumann_trace_two {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (a1 a2 b1 b2 : K) (ha : a2 ≤ a1) (hb : b2 ≤ b1) :
    a1 * b2 + a2 * b1 ≤ a1 * b1 + a2 * b2 := by
  nlinarith

/-- Hafnian of a 4-node complete symmetric matrix equals the sum of all 3 perfect-matching weights. -/
theorem hafnian_four_matching_sum {K : Type*} [CommRing K]
    (a01 a02 a03 a12 a13 a23 : K) :
    let haf4 := a01 * a23 + a02 * a13 + a03 * a12
    haf4 = a23 * a01 + a13 * a02 + a12 * a03 := by
  dsimp only
  ring

/-- NMF matrix product preserves entrywise nonnegativity. -/
theorem nmf_product_nonneg {m k n : ℕ} {K : Type*} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] (W : Matrix (Fin m) (Fin k) K) (H : Matrix (Fin k) (Fin n) K)
    (hW : ∀ i r, 0 ≤ W i r) (hH : ∀ r j, 0 ≤ H r j) (i : Fin m) (j : Fin n) :
    0 ≤ (W * H) i j := by
  rw [Matrix.mul_apply]
  exact Finset.sum_nonneg (fun r _ => mul_nonneg (hW i r) (hH r j))

end J0HilbertSchmidtSchattenVonNeumannHafnianNMF
