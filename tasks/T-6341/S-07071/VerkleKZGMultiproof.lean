import Mathlib.Tactic

/-!
Verkle / EIP-6800 KZG multiproof identities.
1. Constructive Ruffini-Horner quotient.
2. Arbitrary-m multi-opening batching.
3. Single-pairing collapse from bilinearity.
-/

open Finset

/-- Evaluation of `∑_{k<d} c k * X^k`. -/
def evalPoly {F : Type*} [CommRing F] (c : ℕ → F) (d : ℕ) (X : F) : F :=
  ∑ k ∈ range d, c k * X ^ k

/-- Constructive quotient `∑_{k<d} c k * ∑_{j<k} X^j z^{k-1-j}`. -/
def hornerQuot {F : Type*} [CommRing F] (c : ℕ → F) (z X : F) (d : ℕ) : F :=
  ∑ k ∈ range d, c k * ∑ j ∈ range k, X ^ j * z ^ (k - 1 - j)

/-- Geometric factorisation `X^k - z^k = (X - z) * ∑_{j<k} X^j z^{k-1-j}`. -/
lemma geom_factor {F : Type*} [CommRing F] (X z : F) (k : ℕ) :
    (X - z) * ∑ j ∈ range k, X ^ j * z ^ (k - 1 - j) = X ^ k - z ^ k := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    rw [sum_range_succ]
    have hsplit :
        ∑ j ∈ range k, X ^ j * z ^ (k + 1 - 1 - j) =
          z * ∑ j ∈ range k, X ^ j * z ^ (k - 1 - j) := by
      rw [mul_sum]
      refine sum_congr rfl ?_
      intro j hj
      have hjk : j < k := mem_range.mp hj
      have h1 : k + 1 - 1 - j = (k - 1 - j) + 1 := by omega
      rw [h1, pow_succ]
      ring
    rw [hsplit]
    have hlast : k + 1 - 1 - k = 0 := by omega
    rw [hlast, pow_zero, mul_one]
    calc
      (X - z) * (z * ∑ j ∈ range k, X ^ j * z ^ (k - 1 - j) + X ^ k)
          = z * ((X - z) * ∑ j ∈ range k, X ^ j * z ^ (k - 1 - j)) + (X - z) * X ^ k := by
            ring
      _ = z * (X ^ k - z ^ k) + (X - z) * X ^ k := by
            rw [ih]
      _ = X ^ (k + 1) - z ^ (k + 1) := by
            ring

/-- The Horner quotient satisfies `(X - z) * q(X) = f(X) - f(z)`. -/
theorem verkle_ruffini_horner {F : Type*} [CommRing F]
    (c : ℕ → F) (z X : F) (d : ℕ) :
    (X - z) * hornerQuot c z X d = evalPoly c d X - evalPoly c d z := by
  unfold hornerQuot evalPoly
  rw [mul_sum, ← sum_sub_distrib]
  refine sum_congr rfl ?_
  intro k hk
  have := geom_factor X z k
  calc
    (X - z) * (c k * ∑ j ∈ range k, X ^ j * z ^ (k - 1 - j))
        = c k * ((X - z) * ∑ j ∈ range k, X ^ j * z ^ (k - 1 - j)) := by
          ring
    _ = c k * (X ^ k - z ^ k) := by
          rw [this]
    _ = c k * X ^ k - c k * z ^ k := by
          ring

/-- Batched multi-opening: `h(t) - y_agg = g(t)`. -/
theorem verkle_multi_opening {F : Type*} [CommRing F]
    (m d : ℕ) (r t : F)
    (c : ℕ → ℕ → F) (z inv : ℕ → F)
    (hinv : ∀ i < m, (t - z i) * inv i = 1) :
    let q := fun i X => hornerQuot (c i) (z i) X d
    let f := fun i X => evalPoly (c i) d X
    let g := fun X => ∑ i ∈ range m, r ^ i * q i X
    let h := fun X => ∑ i ∈ range m, r ^ i * inv i * f i X
    let y := ∑ i ∈ range m, r ^ i * inv i * f i (z i)
    h t - y = g t := by
  intro q f g h y
  have hterm : ∀ i ∈ range m,
      r ^ i * inv i * f i t - r ^ i * inv i * f i (z i) = r ^ i * q i t := by
    intro i hi
    have hi' : i < m := mem_range.mp hi
    have hq := verkle_ruffini_horner (c i) (z i) t d
    have hmul : inv i * ((t - z i) * q i t) = q i t := by
      rw [← mul_assoc, mul_comm (inv i) (t - z i), hinv i hi', one_mul]
    calc
      r ^ i * inv i * f i t - r ^ i * inv i * f i (z i)
          = r ^ i * (inv i * (f i t - f i (z i))) := by
            ring
      _ = r ^ i * (inv i * ((t - z i) * q i t)) := by
            rw [← hq]
      _ = r ^ i * q i t := by
            rw [hmul]
  calc
    h t - y
        = ∑ i ∈ range m, (r ^ i * inv i * f i t - r ^ i * inv i * f i (z i)) := by
          simp [h, y, sum_sub_distrib]
    _ = ∑ i ∈ range m, r ^ i * q i t :=
          sum_congr rfl hterm
    _ = g t := by
          simp [g]

/-- Single-pairing KZG multiproof collapse. -/
theorem verkle_kzg_collapse
    {F G1 G2 GT : Type*} [CommRing F]
    [AddCommGroup G1] [Module F G1]
    [AddCommGroup G2] [Module F G2]
    [AddCommGroup GT] [Module F GT]
    (e : G1 → G2 → GT)
    (he1 : ∀ (a : F) (P : G1) (Q : G2), e (a • P) Q = a • e P Q)
    (he2 : ∀ (P : G1) (b : F) (Q : G2), e P (b • Q) = b • e P Q)
    (gen1 : G1) (gen2 : G2)
    (τ t q ht hg wh wg yagg gt : F)
    (D E Wh Wg W : G1)
    (hD : D = ht • gen1)
    (hE : E = hg • gen1)
    (hWh : Wh = wh • gen1)
    (hWg : Wg = wg • gen1)
    (hW : W = Wh + q • Wg)
    (hopenH : ht - (yagg + gt) = (τ - t) * wh)
    (hopenG : hg - gt = (τ - t) * wg) :
    e (D + q • E - (yagg + (1 + q) * gt) • gen1 + t • W) gen2 =
      e W (τ • gen2) := by
  have hWscalar : W = (wh + q * wg) • gen1 := by
    rw [hW, hWh, hWg, add_smul, mul_smul]
  have hleft :
      D + q • E - (yagg + (1 + q) * gt) • gen1 + t • W =
        (τ * (wh + q * wg)) • gen1 := by
    rw [hD, hE, hWscalar]
    have hagg : yagg + (1 + q) * gt = (yagg + gt) + q * gt := by
      ring
    rw [hagg]
    have hpoly :
        ht + q * hg - ((yagg + gt) + q * gt) + t * (wh + q * wg) =
          τ * (wh + q * wg) := by
      have hH : ht - (yagg + gt) = (τ - t) * wh := hopenH
      have hG : hg - gt = (τ - t) * wg := hopenG
      calc
        ht + q * hg - ((yagg + gt) + q * gt) + t * (wh + q * wg)
            = (ht - (yagg + gt)) + q * (hg - gt) + t * (wh + q * wg) := by
              ring
        _ = (τ - t) * wh + q * ((τ - t) * wg) + t * (wh + q * wg) := by
              rw [hH, hG]
        _ = τ * (wh + q * wg) := by
              ring
    simp only [← add_smul, ← sub_smul, smul_smul]
    rw [hpoly]
  rw [hleft, hWscalar, he1, he1, he2]
  simp only [mul_smul]
  exact smul_comm τ (wh + q * wg) (e gen1 gen2)
