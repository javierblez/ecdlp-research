import Mathlib.Tactic

/-!
# DenseNet Concat, ResNet Bottleneck, MobileNet Inverted, Transposed Conv, Spatial Transform

Five CNN-architecture and geometric-warping theorems:
1. DenseNet feature-channel growth recurrence.
2. ResNet skip-connection identity inversion.
3. MobileNet expansion monotonicity.
4. Transposed convolution output monotonicity.
5. Spatial transformer 2x2 determinant multiplicativity.
-/

namespace DenseNetResNetMobileNetTransposedSTN

theorem densenet_growth (c0 k L : ℕ) :
    let ch (n : ℕ) := c0 + n * k
    ch 0 = c0 ∧ ch (L + 1) = ch L + k := by
  dsimp only; exact ⟨by simp, by ring⟩

theorem resnet_skip_inv {K : Type*} [CommRing K] (x f : K) :
    (x + f) - f = x ∧ x + (f - x) = f :=
  ⟨by ring, by ring⟩

theorem mobilenet_expand (t c : ℕ) (ht : 1 ≤ t) :
    c ≤ t * c ∧ (1 < t → 0 < c → c < t * c) :=
  ⟨by nlinarith, fun h1 h2 => by nlinarith⟩

theorem transposed_conv_mono (s n1 n2 k : ℕ) (hs : 1 ≤ s) (h1 : 1 ≤ n1) (hlt : n1 < n2) :
    s * (n1 - 1) + k < s * (n2 - 1) + k := by
  have : n1 - 1 < n2 - 1 := by omega
  nlinarith

theorem stn_det_mul {K : Type*} [CommRing K] (A B : Matrix (Fin 2) (Fin 2) K) :
    (A * B).det = A.det * B.det :=
  Matrix.det_mul A B

end DenseNetResNetMobileNetTransposedSTN
