import Mathlib.Tactic

/-!
# Cosine Similarity, Binary Log-Loss, GroupNorm, LAMB, and Lion Optimizer

Five deep-learning geometry, normalization, and optimizer theorems:
1. Cauchy-Schwarz inequality underpinning cosine similarity in [-1, 1].
2. Binary log-loss symmetry under simultaneous label and probability flip.
3. GroupNorm affine invariance under shift and nonzero scaling.
4. LAMB trust ratio exact norm rescaling.
5. Lion sign update bounds and inner product identity x * sgn(x) = |x|.
-/

namespace CosineSimLogLossGroupNormLAMBLion

theorem cosine_cauchy_schwarz {ι K : Type*} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] (s : Finset ι) (u v : ι → K) :
    (∑ i ∈ s, u i * v i) ^ 2 ≤ (∑ i ∈ s, u i ^ 2) * (∑ i ∈ s, v i ^ 2) :=
  Finset.sum_mul_sq_le_sq_mul_sq s u v

theorem log_loss_symmetry {K : Type*} [CommRing K]
    (l : K → K) (y p : K) :
    let bce (lbl prob : K) := -(lbl * l prob + (1 - lbl) * l (1 - prob))
    bce (1 - y) (1 - p) = bce y p := by
  dsimp only
  rw [show 1 - (1 - y) = y by ring, show 1 - (1 - p) = p by ring]
  ring

theorem groupnorm_affine_inv {K : Type*} [Field K]
    (x mu sd s b : K) (hsd : sd ≠ 0) (hs : s ≠ 0) :
    ((s * x + b) - (s * mu + b)) / (s * sd) = (x - mu) / sd := by
  field_simp [hsd, hs]; ring

theorem lamb_trust_ratio {K : Type*} [Field K] (wn un : K) (hun : un ≠ 0) :
    (wn / un) * un = wn := by
  field_simp [hun]

theorem lion_sign_props {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (x : K) :
    let sgn (u : K) : K := if 0 < u then 1 else if u < 0 then -1 else 0
    |sgn x| ≤ 1 ∧ x * sgn x = |x| := by
  dsimp only
  split_ifs with h1 h2
  · simp [abs_of_pos h1]
  · simp [abs_of_neg h2]
  · simp [le_antisymm (not_lt.mp h1) (not_lt.mp h2)]

end CosineSimLogLossGroupNormLAMBLion
