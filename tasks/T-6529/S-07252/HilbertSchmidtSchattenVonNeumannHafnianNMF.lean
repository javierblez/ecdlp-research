import Mathlib.Tactic

/-!
# Hilbert-Schmidt, Schatten Norms, Von Neumann Trace, Hafnian, and NMF

Five matrix-norm, combinatorics, and nonnegative-factorization theorems:
1. Hilbert-Schmidt Cauchy-Schwarz inequality.
2. Schatten 2-norm <= 1-norm squared bound.
3. Von Neumann 2x2 trace rearrangement inequality.
4. 4-node Hafnian perfect-matching symmetry.
5. NMF matrix product preserves nonnegativity.
-/

namespace HilbertSchmidtSchattenVonNeumannHafnianNMF

theorem hs_cauchy_schwarz {ι K : Type*} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] (s : Finset ι) (A B : ι → K) :
    (∑ i ∈ s, A i * B i) ^ 2 ≤ (∑ i ∈ s, A i ^ 2) * (∑ i ∈ s, B i ^ 2) :=
  Finset.sum_mul_sq_le_sq_mul_sq s A B

theorem schatten_l2_le_l1 {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (s1 s2 : K) (h1 : 0 ≤ s1) (h2 : 0 ≤ s2) :
    s1 ^ 2 + s2 ^ 2 ≤ (s1 + s2) ^ 2 := by
  nlinarith

theorem vn_trace_rearrange {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (a1 a2 b1 b2 : K) (ha : a2 ≤ a1) (hb : b2 ≤ b1) :
    a1 * b2 + a2 * b1 ≤ a1 * b1 + a2 * b2 := by
  nlinarith

theorem hafnian_four_sym {K : Type*} [CommRing K]
    (a01 a02 a03 a12 a13 a23 : K) :
    a01 * a23 + a02 * a13 + a03 * a12 = a23 * a01 + a13 * a02 + a12 * a03 := by
  ring

theorem nmf_nonneg_prod {m k n : ℕ} {K : Type*} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] (W : Matrix (Fin m) (Fin k) K) (H : Matrix (Fin k) (Fin n) K)
    (hW : ∀ i r, 0 ≤ W i r) (hH : ∀ r j, 0 ≤ H r j) (i : Fin m) (j : Fin n) :
    0 ≤ (W * H) i j := by
  rw [Matrix.mul_apply]
  exact Finset.sum_nonneg (fun r _ => mul_nonneg (hW i r) (hH r j))

end HilbertSchmidtSchattenVonNeumannHafnianNMF
