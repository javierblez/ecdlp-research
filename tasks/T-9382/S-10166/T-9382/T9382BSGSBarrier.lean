import Mathlib.Tactic

namespace ECDLP.T9382.BSGSBarrier

/-- Euclidean BSGS decomposition existence: for M ≥ 1, M * G ≥ r, and n < r,
there exist i < G and j < M such that n = i * M + j. -/
theorem bsgs_decomp_exists {r M G n : ℕ} (hM : 1 ≤ M) (hcov : r ≤ M * G) (hn : n < r) :
    ∃ i j : ℕ, i < G ∧ j < M ∧ n = i * M + j := by
  have hMpos : 0 < M := by omega
  refine ⟨n / M, n % M, ?_, Nat.mod_lt n hMpos, ?_⟩
  · have hlt : n < G * M := by
      calc
        n < r := hn
        _ ≤ M * G := hcov
        _ = G * M := Nat.mul_comm M G
    exact Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  · have hdm := Nat.div_add_mod n M
    linarith [Nat.mul_comm M (n / M)]

/-- Uniqueness of the BSGS representation n = i * M + j with j < M. -/
theorem bsgs_decomp_unique {M i₁ j₁ i₂ j₂ : ℕ}
    (hj₁ : j₁ < M) (hj₂ : j₂ < M) (heq : i₁ * M + j₁ = i₂ * M + j₂) :
    i₁ = i₂ ∧ j₁ = j₂ := by
  have hMpos : 0 < M := by omega
  have h1 : (i₁ * M + j₁) / M = i₁ := by
    rw [Nat.mul_comm i₁ M, Nat.mul_add_div hMpos, Nat.div_eq_of_lt hj₁, add_zero]
  have h2 : (i₂ * M + j₂) / M = i₂ := by
    rw [Nat.mul_comm i₂ M, Nat.mul_add_div hMpos, Nat.div_eq_of_lt hj₂, add_zero]
  have hi : i₁ = i₂ := by
    rw [← h1, ← h2, heq]
  subst hi
  exact ⟨rfl, by omega⟩

/-- Group-level BSGS collision identity in any additive commutative group:
if Q = n • P and n = i * M + j, then Q - (i * M) • P = j • P and Q - i • (M • P) = j • P. -/
theorem bsgs_group_identity {A : Type*} [AddCommGroup A] {P Q : A} {n i j M : ℕ}
    (hQ : Q = n • P) (hn : n = i * M + j) :
    Q - (i * M) • P = j • P ∧ Q - i • (M • P) = j • P := by
  have h1 : Q - (i * M) • P = j • P := by
    rw [hQ, hn, add_nsmul, add_sub_cancel_left]
  have h2 : Q - i • (M • P) = j • P := by
    rw [← mul_nsmul', h1]
  exact ⟨h1, h2⟩

/-- Full deterministic BSGS completeness: for any [AddCommGroup A], generator P,
target Q = n • P with n < r, and M ≥ 1 with M * G ≥ r, there exist unique
i < G, j < M such that n = i * M + j and Q - i • (M • P) = j • P. -/
theorem bsgs_complete {A : Type*} [AddCommGroup A] {P Q : A} {r M G n : ℕ}
    (hM : 1 ≤ M) (hcov : r ≤ M * G) (hn : n < r) (hQ : Q = n • P) :
    ∃ i j : ℕ, i < G ∧ j < M ∧ n = i * M + j ∧
      Q - (i * M) • P = j • P ∧ Q - i • (M • P) = j • P ∧
      ∀ i' j' : ℕ, j' < M → n = i' * M + j' → i' = i ∧ j' = j := by
  rcases bsgs_decomp_exists hM hcov hn with ⟨i, j, hi, hj, hnij⟩
  rcases bsgs_group_identity hQ hnij with ⟨hid1, hid2⟩
  refine ⟨i, j, hi, hj, hnij, hid1, hid2, ?_⟩
  intro i' j' hj' hnij'
  exact bsgs_decomp_unique hj' hj (by rw [← hnij', hnij])

/-- Converse BSGS recovery soundness: any match Q - i • (M • P) = j • P certifies
Q = (i * M + j) • P in A. -/
theorem bsgs_soundness {A : Type*} [AddCommGroup A] {P Q : A} {i j M : ℕ}
    (hmatch : Q - i • (M • P) = j • P) :
    Q = (i * M + j) • P := by
  have hsub : Q - (i * M) • P = j • P := by
    rwa [mul_nsmul']
  calc
    Q = (Q - (i * M) • P) + (i * M) • P := by abel
    _ = j • P + (i * M) • P := by rw [hsub]
    _ = (i * M) • P + j • P := add_comm _ _
    _ = (i * M + j) • P := (add_nsmul P (i * M) j).symm

/-- Every BSGS pair (i, j) with i < G and j < M represents an exponent strictly below M * G. -/
theorem bsgs_covered_lt_mul {M G i j : ℕ} (hi : i < G) (hj : j < M) :
    i * M + j < M * G := by
  have h1 : (i + 1) * M ≤ G * M := Nat.mul_le_mul_right M hi
  have h2 : i * M + M = (i + 1) * M := by ring
  have h3 : G * M = M * G := Nat.mul_comm G M
  omega

/-- Strict necessity of M * G ≥ r: if M * G < r, the explicit exponent n = M * G < r
cannot be written as i * M + j for any i < G and j < M. -/
theorem bsgs_uncovered_exponent {r M G : ℕ} (hshort : M * G < r) :
    ∃ n : ℕ, n < r ∧ ∀ i j : ℕ, i < G → j < M → i * M + j ≠ n := by
  refine ⟨M * G, hshort, ?_⟩
  intro i j hi hj heq
  have hlt := bsgs_covered_lt_mul hi hj
  omega

/-- Exact iff characterization of deterministic BSGS exponent coverage for M ≥ 1. -/
theorem bsgs_coverage_iff {r M G : ℕ} (hM : 1 ≤ M) :
    (∀ n : ℕ, n < r → ∃ i j : ℕ, i < G ∧ j < M ∧ n = i * M + j) ↔ r ≤ M * G := by
  constructor
  · intro hall
    by_contra hlt
    have hshort : M * G < r := Nat.lt_of_not_ge hlt
    rcases hall (M * G) hshort with ⟨i, j, hi, hj, heq⟩
    have hcov := bsgs_covered_lt_mul hi hj
    omega
  · intro hcov n hn
    exact bsgs_decomp_exists hM hcov hn

/-- Sharp integer AM-GM space-time lower bound: every complete BSGS configuration
M * G ≥ r satisfies (M + G)^2 ≥ 4 * r. -/
theorem bsgs_am_gm_lower_bound {r M G : ℕ} (hcov : r ≤ M * G) :
    4 * r ≤ (M + G) ^ 2 := by
  zify at hcov ⊢
  nlinarith [sq_nonneg ((M : ℤ) - (G : ℤ))]

/-- Exact sharpness of (M + G)^2 ≥ 4 * r: achieved at M = G = s for r = s^2. -/
theorem bsgs_am_gm_sharp (s : ℕ) :
    s * s = s ^ 2 ∧ (s + s) ^ 2 = 4 * s ^ 2 := by
  constructor <;> ring

/-- Strict suboptimality of unbalanced BSGS: if M ≠ G and M * G ≥ r, then
(M + G)^2 ≥ 4 * r + 1. -/
theorem bsgs_unbalanced_strict {r M G : ℕ} (hcov : r ≤ M * G) (hne : M ≠ G) :
    4 * r + 1 ≤ (M + G) ^ 2 := by
  have hdiff : ((M : ℤ) - (G : ℤ)) ^ 2 ≥ 1 := by
    have hneZ : (M : ℤ) - (G : ℤ) ≠ 0 := by omega
    have hpos : 0 < ((M : ℤ) - (G : ℤ)) ^ 2 := sq_pos_of_ne_zero hneZ
    omega
  zify at hcov ⊢
  nlinarith

/-- Integer square-root work floor: if M * G ≥ r and s^2 ≤ r, then M + G ≥ 2 * s. -/
theorem bsgs_sqrt_floor_bound {r M G s : ℕ} (hcov : r ≤ M * G) (hs : s ^ 2 ≤ r) :
    2 * s ≤ M + G := by
  have hsq : (2 * s) ^ 2 ≤ (M + G) ^ 2 := by
    have h4 := bsgs_am_gm_lower_bound hcov
    nlinarith
  nlinarith

/-- Optimal worst-case giant-step count via ceiling division G = (r + M - 1) / M:
satisfies completeness M * G ≥ r and exact minimality M * (G - 1) < r (for r ≥ 1). -/
theorem bsgs_ceil_div_optimal {r M : ℕ} (hr : 1 ≤ r) (hM : 1 ≤ M) :
    let G := (r + M - 1) / M
    r ≤ M * G ∧ M * (G - 1) < r := by
  dsimp only
  set G := (r + M - 1) / M
  have hMpos : 0 < M := by omega
  have hdm : M * G + (r + M - 1) % M = r + M - 1 := Nat.div_add_mod (r + M - 1) M
  have hmod : (r + M - 1) % M < M := Nat.mod_lt (r + M - 1) hMpos
  have hcov : r ≤ M * G := by omega
  have hGpos : 1 ≤ G := Nat.div_pos (by omega) hMpos
  have hmin : M * (G - 1) < r := by
    have hmul : M * (G - 1) + M = M * G := by
      calc
        M * (G - 1) + M = M * (G - 1) + M * 1 := by ring
        _ = M * (G - 1 + 1) := by rw [← mul_add]
        _ = M * G := by rw [Nat.sub_add_cancel hGpos]
    omega
  exact ⟨hcov, hmin⟩

/-- Sharp average-case work bound: for any complete BSGS configuration M * G ≥ r,
(2 * M + G)^2 ≥ 8 * r (corresponding to M baby steps plus expected G/2 giant steps),
with exact equality at the balanced average-case optimum G = 2 * M, r = 2 * M^2. -/
theorem bsgs_avg_work_lower_bound {r M G : ℕ} (hcov : r ≤ M * G) :
    8 * r ≤ (2 * M + G) ^ 2 := by
  zify at hcov ⊢
  nlinarith [sq_nonneg (2 * (M : ℤ) - (G : ℤ))]

/-- Exact sharpness of (2 * M + G)^2 ≥ 8 * r at G = 2 * M and r = 2 * M^2. -/
theorem bsgs_avg_work_sharp (M : ℕ) :
    M * (2 * M) = 2 * M ^ 2 ∧ (2 * M + 2 * M) ^ 2 = 8 * (2 * M ^ 2) := by
  constructor <;> ring

/-- Exact shifted boundary inequality for the 0-indexed average giant-step count (G - 1)/2:
for every complete BSGS configuration M * G ≥ r with G ≥ 1,
(2 * M + G - 1)^2 + 4 * M + 2 * G - 1 ≥ 8 * r,
whereas the unshifted bound (2 * M + G - 1)^2 ≥ 8 * r fails strictly at the optimum
G = 2 * M, r = 2 * M^2 for every M ≥ 1. -/
theorem bsgs_avg_shifted_boundary {r M G : ℕ} (hcov : r ≤ M * G) (hG : 1 ≤ G) :
    8 * r ≤ (2 * M + G - 1) ^ 2 + 4 * M + 2 * G - 1 := by
  have h8 := bsgs_avg_work_lower_bound hcov
  have h1 : 1 ≤ 2 * M + G := by omega
  have h2 : 1 ≤ (2 * M + G - 1) ^ 2 + 4 * M + 2 * G := by omega
  zify [h1, h2] at h8 ⊢
  nlinarith

/-- Explicit obstruction showing (2 * M + G - 1)^2 < 8 * r at the balanced optimum
G = 2 * M, r = 2 * M^2 for every M ≥ 1 (e.g., M = 1, G = 2, r = 2 gives 3^2 = 9 < 16). -/
theorem bsgs_avg_minus_one_strictly_lt {M : ℕ} (hM : 1 ≤ M) :
    (2 * M + 2 * M - 1) ^ 2 < 8 * (2 * M ^ 2) := by
  have h1 : 1 ≤ 2 * M + 2 * M := by omega
  zify [h1]
  nlinarith

end ECDLP.T9382.BSGSBarrier
