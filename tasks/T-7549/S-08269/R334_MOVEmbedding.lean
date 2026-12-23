import Mathlib.Tactic

namespace ECDLP.R334

/-- Supersingular `k = 2` embedding: if `r > 2` divides `p + 1`, then
`r ∣ p^2 - 1` but `r ∤ p - 1`, so the embedding degree is exactly 2. -/
theorem mov_supersingular_k2 (p r : ℤ) (hr : 2 < r) (hdvd : r ∣ p + 1) :
    r ∣ p ^ 2 - 1 ∧ ¬ r ∣ p - 1 := by
  rcases hdvd with ⟨q, hq⟩
  constructor
  · refine ⟨(p - 1) * q, ?_⟩
    linear_combination (p - 1) * hq
  · intro h2
    rcases h2 with ⟨s, hs⟩
    have hdiff : r ∣ (p + 1) - (p - 1) := dvd_sub ⟨q, hq⟩ ⟨s, hs⟩
    have h2dvd : r ∣ 2 := by
      have : (p + 1) - (p - 1) = 2 := by ring
      rwa [this] at hdiff
    rcases h2dvd with ⟨t, ht⟩
    have htpos : 0 < t := by
      by_contra hnonpos
      have htle : t ≤ 0 := le_of_not_gt hnonpos
      have : r * t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) htle
      linarith
    have hrle : r ≤ r * t := by
      have : r * 1 ≤ r * t := mul_le_mul_of_nonneg_left htpos (by linarith)
      simpa using this
    linarith

/-- `Φ_3(p) = p^2+p+1` divides `p^3-1`. -/
theorem mov_phi3_div (p r : ℤ) (h : r ∣ p ^ 2 + p + 1) : r ∣ p ^ 3 - 1 := by
  rcases h with ⟨q, hq⟩
  refine ⟨(p - 1) * q, ?_⟩
  linear_combination (p - 1) * hq

/-- `Φ_4(p) = p^2+1` divides `p^4-1`. -/
theorem mov_phi4_div (p r : ℤ) (h : r ∣ p ^ 2 + 1) : r ∣ p ^ 4 - 1 := by
  rcases h with ⟨q, hq⟩
  refine ⟨(p ^ 2 - 1) * q, ?_⟩
  linear_combination (p ^ 2 - 1) * hq

/-- `Φ_6(p) = p^2-p+1` divides `p^6-1`. -/
theorem mov_phi6_div (p r : ℤ) (h : r ∣ p ^ 2 - p + 1) : r ∣ p ^ 6 - 1 := by
  rcases h with ⟨q, hq⟩
  refine ⟨(p + 1) * (p ^ 3 - 1) * q, ?_⟩
  linear_combination (p + 1) * (p ^ 3 - 1) * hq

/-- `Φ_12(p) = p^4-p^2+1` divides `p^12-1` (BN/BLS12 pairing-friendly
embedding divisibility). -/
theorem mov_phi12_div (p r : ℤ) (h : r ∣ p ^ 4 - p ^ 2 + 1) :
    r ∣ p ^ 12 - 1 := by
  rcases h with ⟨q, hq⟩
  refine ⟨(p ^ 6 - 1) * (p ^ 2 + 1) * q, ?_⟩
  linear_combination (p ^ 6 - 1) * (p ^ 2 + 1) * hq

/-- Non-degenerate pairing extraction: if `g` has exact order `r ≥ 2` and
`h = g^k`, then any exponent `k'` with `g^k' = h` satisfies
`k' ≡ k (mod r)`; moreover `g^r = 1` and `g ≠ 1`. -/
theorem mov_pairing_nondeg_extract {G : Type*} [Group G]
    (g h : G) (r k k' : ℕ) (hr : 2 ≤ r) (hord : orderOf g = r)
    (hpow : h = g ^ k) (heq : g ^ k' = h) :
    k' % r = k % r ∧ g ≠ 1 ∧ g ^ r = 1 := by
  rw [hpow] at heq
  have hmod : k' ≡ k [MOD orderOf g] :=
    (pow_eq_pow_iff_modEq (x := g) (m := k) (n := k')).mp heq
  rw [hord] at hmod
  have hmod' : k' % r = k % r := by
    simpa [Nat.ModEq] using hmod
  have hne : g ≠ 1 := by
    intro h1
    rw [h1, orderOf_one] at hord
    omega
  have hpowr : g ^ r = 1 := by
    have hdvd : orderOf g ∣ r := by rw [hord]
    exact orderOf_dvd_iff_pow_eq_one.mp hdvd
  exact ⟨hmod', hne, hpowr⟩

/-- Large-`k` bits barrier: if no exponent `1 ≤ e ≤ B` satisfies
`p^e ≡ 1 (mod r)`, then any positive embedding degree `k` with
`r ∣ p^k-1` must exceed `B`. -/
theorem mov_large_k_bits_barrier (p r B k : ℕ) (hk : 0 < k)
    (hno : ∀ e : ℕ, 1 ≤ e → e ≤ B → ¬ (r ∣ p ^ e - 1))
    (hdvd : r ∣ p ^ k - 1) : B < k := by
  by_contra hle
  have hle' : k ≤ B := Nat.le_of_not_lt hle
  exact hno k hk hle' hdvd

/-- Packaged MOV/Frey-Rück embedding-degree support. -/
theorem main (p r : ℤ) (hr : 2 < r) (hdvd2 : r ∣ p + 1)
    (hdvd3 : r ∣ p ^ 2 + p + 1) (hdvd4 : r ∣ p ^ 2 + 1)
    (hdvd6 : r ∣ p ^ 2 - p + 1) (hdvd12 : r ∣ p ^ 4 - p ^ 2 + 1) :
    (r ∣ p ^ 2 - 1 ∧ ¬ r ∣ p - 1) ∧
    (r ∣ p ^ 3 - 1) ∧ (r ∣ p ^ 4 - 1) ∧
    (r ∣ p ^ 6 - 1) ∧ (r ∣ p ^ 12 - 1) := by
  exact ⟨mov_supersingular_k2 p r hr hdvd2,
    mov_phi3_div p r hdvd3,
    mov_phi4_div p r hdvd4,
    mov_phi6_div p r hdvd6,
    mov_phi12_div p r hdvd12⟩

end ECDLP.R334
