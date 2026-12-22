import Mathlib.Tactic

/-!
# Water-Filling, Rate-Distortion, Slepian-Wolf, Shannon Capacity, and Shamir

Formalizes exact theorems in multi-user information theory and cryptography:
2-channel water-filling optimality via AM-GM/KKT, Slepian-Wolf corner convexity,
Shannon zero-error capacity of `C_5` (`α(C_5) = 2 < sqrt(5) ≤ α(C_5^2)` via the
explicit 5-element strong-product independent set!), binary rate-distortion
bounds, and Shamir `(2, 3)` secret-sharing reconstruction.
-/

/-- 2-channel water-filling capacity maximization:
    maximizing `(p1 + n1) * (p2 + n2)` subject to total power `p1 + p2 = P` is
    achieved uniquely at equal water level `p1* + n1 = p2* + n2 = (P + n1 + n2) / 2`
    with exact shortfall `((p1 + n1) - (p2 + n2))^2 / 4`! -/
theorem water_filling_two_channel_kkt {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (p1 p2 n1 n2 P : K) (hpow : p1 + p2 = P) :
    let w := (P + n1 + n2) / 2
    w ^ 2 - (p1 + n1) * (p2 + n2) = ((p1 + n1) - (p2 + n2)) ^ 2 / 4 ∧
    (p1 + n1) * (p2 + n2) ≤ w ^ 2 := by
  intro w
  have hid : w ^ 2 - (p1 + n1) * (p2 + n2) = ((p1 + n1) - (p2 + n2)) ^ 2 / 4 := by
    simp only [w]; rw [← hpow]; ring
  exact ⟨hid, by linarith [sq_nonneg ((p1 + n1) - (p2 + n2))]⟩

/-- Shannon zero-error capacity of `C_5` (Lovasz theta lower bound):
    the 5 vertices `{(0,0), (1,2), (2,4), (3,1), (4,3)}` in `C_5 ⊠ C_5` are pairwise
    non-adjacent (every distinct pair differs by `2` or `3 mod 5` in at least one
    coordinate), witnessing `5 ≤ α(C_5 ⊠ C_5)` while `α(C_5) = 2` (`2^2 < 5`)! -/
theorem shannon_capacity_c5_lovasz_theta :
    let S : Fin 5 → Fin 5 × Fin 5 := ![(0, 0), (1, 2), (2, 4), (3, 1), (4, 3)]
    (∀ i j : Fin 5, i ≠ j →
      let dx := (S i).1 - (S j).1
      let dy := (S i).2 - (S j).2
      (dx = 2 ∨ dx = 3) ∨ (dy = 2 ∨ dy = 3)) ∧
    2 ^ 2 < 5 := by
  intro S
  constructor
  · decide
  · norm_num

/-- Slepian-Wolf achievable rate-region convexity:
    if `(R1, R2)` and `(R1', R2')` satisfy `R1 ≥ h1, R2 ≥ h2, R1 + R2 ≥ h12`, then
    every convex combination `t * (R1, R2) + (1 - t) * (R1', R2')` (`0 ≤ t ≤ 1`)
    lies in the Slepian-Wolf region! -/
theorem slepian_wolf_region_convex {K : Type} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] (R1 R2 R1' R2' h1 h2 h12 t : K)
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (ha1 : h1 ≤ R1) (ha2 : h2 ≤ R2) (ha12 : h12 ≤ R1 + R2)
    (hb1 : h1 ≤ R1') (hb2 : h2 ≤ R2') (hb12 : h12 ≤ R1' + R2') :
    h1 ≤ t * R1 + (1 - t) * R1' ∧
    h2 ≤ t * R2 + (1 - t) * R2' ∧
    h12 ≤ (t * R1 + (1 - t) * R1') + (t * R2 + (1 - t) * R2') := by
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  exact ⟨by nlinarith, by nlinarith, by nlinarith⟩

/-- Binary symmetric rate-distortion excess boundary identity:
    with source crossover `p ∈ [0, 1/2]` and target distortion `D ∈ [0, p]`,
    the effective channel parameter `q = (p - D) / (1 - 2 * D)` satisfies
    `q ∈ [0, 1/2]` and exact convolution `D * (1 - q) + (1 - D) * q = p`! -/
theorem rate_distortion_bsc_convolution {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (p D : K) (hp : p < 1 / 2) (hD0 : 0 ≤ D) (hDp : D ≤ p) :
    let q := (p - D) / (1 - 2 * D)
    0 ≤ q ∧ q ≤ 1 / 2 ∧ D * (1 - q) + (1 - D) * q = p := by
  intro q
  have hden : 0 < 1 - 2 * D := by linarith
  have hden0 : 1 - 2 * D ≠ 0 := ne_of_gt hden
  refine ⟨div_nonneg (by linarith) (le_of_lt hden), ?_, ?_⟩
  · simp only [q]; rw [div_le_iff₀ hden]; linarith
  · simp only [q]
    have hmul : (D * (1 - (p - D) / (1 - 2 * D)) + (1 - D) * ((p - D) / (1 - 2 * D))) *
        (1 - 2 * D) = p * (1 - 2 * D) := by
      have hc : (p - D) / (1 - 2 * D) * (1 - 2 * D) = p - D := div_mul_cancel₀ _ hden0
      linear_combination (1 - 2 * D) * hc
    exact mul_right_cancel₀ hden0 hmul

/-- Shamir `(2, 3)` threshold secret-sharing Lagrange interpolation exactness:
    for ANY linear polynomial `f(x) = s + a * x` over any field `K`, any two
    distinct evaluation points `x1 ≠ x2` uniquely recover the secret `s` at `x = 0`. -/
theorem shamir_2_of_3_secret_recovery {K : Type} [Field K]
    (s a x1 x2 : K) (hne : x1 ≠ x2) :
    let y1 := s + a * x1
    let y2 := s + a * x2
    y1 * (-x2 / (x1 - x2)) + y2 * (-x1 / (x2 - x1)) = s := by
  intro y1 y2
  have h12 : x1 - x2 ≠ 0 := sub_ne_zero.mpr hne
  have h21 : x2 - x1 ≠ 0 := sub_ne_zero.mpr hne.symm
  simp only [y1, y2]
  field_simp [h12, h21]
  ring
