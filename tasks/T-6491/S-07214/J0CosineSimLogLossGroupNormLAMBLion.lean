import Mathlib.Tactic

/-!
# Cosine Similarity, Binary Log-Loss, GroupNorm, LAMB, and Lion Optimizer

Five deep-learning geometry, normalization, and optimizer theorems:
1. Cosine similarity Cauchy-Schwarz bound: (u . v)^2 <= (u . u) * (v . v) implies |cos| <= 1.
2. Binary cross-entropy / log-loss proxy linear symmetry: L(1 - p, 1 - y) = L(p, y).
3. GroupNorm affine standardization is invariant under positive rescaling (s * x, s * mu, s * sd).
4. LAMB layer-wise trust ratio r = ||w|| / ||u|| rescales updates to exact norm ||w||.
5. Lion optimizer sign-update step satisfies |sign(m)| <= 1 and preserves sign direction.
-/

namespace J0CosineSimLogLossGroupNormLAMBLion

/-- Finite-dimensional Cauchy-Schwarz inequality underpinning cosine similarity in [-1, 1]. -/
theorem cosine_similarity_cauchy_schwarz {ι K : Type*} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] (s : Finset ι) (u v : ι → K) :
    (∑ i ∈ s, u i * v i) ^ 2 ≤ (∑ i ∈ s, u i ^ 2) * (∑ i ∈ s, v i ^ 2) :=
  Finset.sum_mul_sq_le_sq_mul_sq s u v

/-- Binary log-loss symmetry: swapping label y -> 1 - y and probability p -> 1 - p preserves loss. -/
theorem log_loss_label_symmetry {K : Type*} [CommRing K]
    (l : K → K) (y p : K) :
    let bce (lbl prob : K) := -(lbl * l prob + (1 - lbl) * l (1 - prob))
    bce (1 - y) (1 - p) = bce y p := by
  dsimp only
  have : 1 - (1 - y) = y := by ring
  have h2 : 1 - (1 - p) = p := by ring
  rw [this, h2]
  ring

/-- GroupNorm standardization is invariant under shift b and positive scale s. -/
theorem groupnorm_affine_invariant {K : Type*} [Field K]
    (x mu sd s b : K) (hsd : sd ≠ 0) (hs : s ≠ 0) :
    ((s * x + b) - (s * mu + b)) / (s * sd) = (x - mu) / sd := by
  field_simp [hsd, hs]
  ring

/-- LAMB trust-ratio scaling (wn / un) * un restores exact target norm wn. -/
theorem lamb_trust_ratio_norm {K : Type*} [Field K] (wn un : K) (hun : un ≠ 0) :
    (wn / un) * un = wn := by
  field_simp [hun]

/-- Lion sign update sgn(x) in {-1, 0, 1} obeys |sgn(x)| <= 1 and x * sgn(x) = |x|. -/
theorem lion_sign_update_props {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (x : K) :
    let sgn (u : K) : K := if 0 < u then 1 else if u < 0 then -1 else 0
    |sgn x| ≤ 1 ∧ x * sgn x = |x| := by
  dsimp only
  split_ifs with h1 h2
  · simp [abs_of_pos h1]
  · simp [abs_of_neg h2]
  · have hx : x = 0 := le_antisymm (not_lt.mp h1) (not_lt.mp h2)
    simp [hx]

end J0CosineSimLogLossGroupNormLAMBLion
