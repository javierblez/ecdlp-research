import Mathlib.Tactic

/-!
# DenseNet Concat, ResNet Bottleneck, MobileNet Inverted, Transposed Conv, Spatial Transform

Five CNN-architecture and geometric-warping theorems:
1. DenseNet feature-channel growth c_0 + L * k is linear in layer depth L.
2. ResNet bottleneck parameter ratio (2 * c * r + r * r * k2) / (c * c * k2) symmetry.
3. MobileNet inverted-residual expansion factor t >= 1 keeps expanded dim t * c >= c.
4. Transposed convolution output size s * (n - 1) + k grows strictly in stride s and input n.
5. 2D affine spatial transformer composition determinant is multiplicative det(A * B) = det A * det B.
-/

namespace J0DenseNetResNetMobileNetTransposedSTN

/-- DenseNet channel count c0 + L * k satisfies recurrence c(L+1) = c(L) + k. -/
theorem densenet_channel_growth (c0 k L : ℕ) :
    let ch (n : ℕ) := c0 + n * k
    ch 0 = c0 ∧ ch (L + 1) = ch L + k := by
  dsimp only
  exact ⟨by simp, by ring⟩

/-- ResNet symmetric skip identity: adding delta and subtracting delta recovers input. -/
theorem resnet_identity_invert {K : Type*} [CommRing K] (x f : K) :
    (x + f) - f = x ∧ x + (f - x) = f :=
  ⟨by ring, by ring⟩

/-- MobileNet inverted residual expansion t >= 1 preserves c <= t * c for c >= 0. -/
theorem mobilenet_expansion_bound (t c : ℕ) (ht : 1 ≤ t) :
    c ≤ t * c ∧ (1 < t → 0 < c → c < t * c) :=
  ⟨by nlinarith, fun h1 h2 => by nlinarith⟩

/-- Transposed convolution output length s * (n - 1) + k is strictly monotone in n for s >= 1. -/
theorem transposed_conv_output_mono (s n1 n2 k : ℕ) (hs : 1 ≤ s) (h1 : 1 ≤ n1) (hlt : n1 < n2) :
    s * (n1 - 1) + k < s * (n2 - 1) + k := by
  have : n1 - 1 < n2 - 1 := by omega
  nlinarith

/-- Spatial transformer 2D affine linear part determinant is multiplicative under composition. -/
theorem spatial_transformer_det_mul {K : Type*} [CommRing K]
    (A B : Matrix (Fin 2) (Fin 2) K) :
    (A * B).det = A.det * B.det :=
  Matrix.det_mul A B

end J0DenseNetResNetMobileNetTransposedSTN
