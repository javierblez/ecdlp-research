import Mathlib.Tactic

/-!
# T-8110: Pippenger sublinear `O(λ n / c)` group-addition complexity bound

Standalone Lean 4 + Mathlib formalization in namespace `ECDLP.R351` proving:
1. `ECDLP.R351.H3`: for `n > 0`, `m > 0`, window width `c ≥ 4` with `m * c = lam`,
   and bucket count `0 ≤ B ≤ n`,
   - `m * (n + 2 * B) ≤ 3 * m * n`,
   - `c * (m * (n + 2 * B)) ≤ 3 * lam * n`,
   - `3 * lam * n < c * lam * n`.
2. `ECDLP.R351.pippenger_total_ops_with_doublings`: including the `lam` inter-window
   doublings (`m * (n + 2 * B) + lam`), for `c ≥ 5` and `c ≤ n`,
   `c * (m * (n + 2 * B) + lam) ≤ 4 * lam * n < c * lam * n`.
3. `ECDLP.R351.signed_half_bucket_strict_saving`: for `m > 0` and half-bucket count `H ≥ 2`,
   signed-window folding (`H` buckets) strictly reduces the bucket-collapse cost relative
   to unsigned buckets (`2 * H - 1` buckets).
4. `ECDLP.R351.pippenger_concrete_256`: concrete verification of the `H3` bounds for
   `lam = 256` across `n ∈ {16, 64, 256, 1024}`.
-/

namespace ECDLP.R351

/-- **T-8110 target theorem `ECDLP.R351.H3`**:
For `n > 0`, `m > 0`, window width `c ≥ 4` with `m * c = lam`, and `0 ≤ B ≤ n`:
1. `m * (n + 2 * B) ≤ 3 * m * n`,
2. `c * (m * (n + 2 * B)) ≤ 3 * lam * n`,
3. `3 * lam * n < c * lam * n`. -/
theorem H3 (n m c lam B : ℤ)
    (hn : 0 < n) (hm : 0 < m) (hc : 4 ≤ c) (hlam : m * c = lam)
    (hB_lo : 0 ≤ B) (hB_hi : B ≤ n) :
    m * (n + 2 * B) ≤ 3 * m * n ∧
    c * (m * (n + 2 * B)) ≤ 3 * lam * n ∧
    3 * lam * n < c * lam * n := by
  have h1 : m * (n + 2 * B) ≤ 3 * m * n := by nlinarith
  have hc_pos : 0 < c := by linarith
  have hlam_pos : 0 < lam := by nlinarith
  have h2 : c * (m * (n + 2 * B)) ≤ 3 * lam * n := by
    have hcm : c * (m * (n + 2 * B)) ≤ c * (3 * m * n) := by nlinarith
    have heq : c * (3 * m * n) = 3 * lam * n := by
      rw [← hlam]
      ring
    linarith
  have h3 : 3 * lam * n < c * lam * n := by
    have hln : 0 < lam * n := mul_pos hlam_pos hn
    nlinarith
  exact ⟨h1, h2, h3⟩

/-- Full Pippenger operation bound including the `lam` inter-window doublings:
when `c ≥ 5`, `c ≤ n`, `m * c = lam`, and `0 ≤ B ≤ n`, total group operations
`T = m * (n + 2 * B) + lam` satisfy `c * T ≤ 4 * lam * n < c * lam * n`. -/
theorem pippenger_total_ops_with_doublings (n m c lam B : ℤ)
    (hn : 0 < n) (hm : 0 < m) (hc : 5 ≤ c) (hcn : c ≤ n)
    (hlam : m * c = lam) (hB_lo : 0 ≤ B) (hB_hi : B ≤ n) :
    let T : ℤ := m * (n + 2 * B) + lam
    c * T ≤ 4 * lam * n ∧ 4 * lam * n < c * lam * n := by
  intro T
  have hH3 := H3 n m c lam B hn hm (by linarith) hlam hB_lo hB_hi
  have hlam_pos : 0 < lam := by nlinarith
  have h1 : c * T ≤ 4 * lam * n := by
    dsimp only [T]
    have hmul : c * lam ≤ n * lam := by nlinarith
    linarith [hH3.2.1]
  have h2 : 4 * lam * n < c * lam * n := by
    have hln : 0 < lam * n := mul_pos hlam_pos hn
    nlinarith
  exact ⟨h1, h2⟩

/-- Signed-window half-bucket strict saving: for `m > 0` windows and half-bucket count
`H ≥ 2` (`H = 2^(c-1)` vs unsigned `2*H - 1 = 2^c - 1`), the signed-bucket cost
`m * (n + 2 * H)` is strictly smaller than the unsigned-bucket cost `m * (n + 2 * (2 * H - 1))`,
saving `2 * m * (H - 1)` group additions. -/
theorem signed_half_bucket_strict_saving (n m H : ℤ) (hm : 0 < m) (hH : 2 ≤ H) :
    m * (n + 2 * (2 * H - 1)) - m * (n + 2 * H) = 2 * m * (H - 1) ∧
    m * (n + 2 * H) < m * (n + 2 * (2 * H - 1)) := by
  have hdiff : m * (n + 2 * (2 * H - 1)) - m * (n + 2 * H) = 2 * m * (H - 1) := by ring
  have hpos : 0 < 2 * m * (H - 1) := by nlinarith
  exact ⟨hdiff, by linarith⟩

/-- Concrete `lam = 256` verification of the `H3` complexity inequalities at
`(n, c, m, B) = (16, 4, 64, 8)`, `(64, 4, 64, 8)`, `(256, 8, 32, 128)`, and `(1024, 8, 32, 128)`. -/
theorem pippenger_concrete_256 :
    (64 * (16 + 2 * 8) ≤ 3 * 64 * 16 ∧ 4 * (64 * (16 + 2 * 8)) ≤ 3 * 256 * 16 ∧ 3 * 256 * 16 < 4 * 256 * 16) ∧
    (64 * (64 + 2 * 8) ≤ 3 * 64 * 64 ∧ 4 * (64 * (64 + 2 * 8)) ≤ 3 * 256 * 64 ∧ 3 * 256 * 64 < 4 * 256 * 64) ∧
    (32 * (256 + 2 * 128) ≤ 3 * 32 * 256 ∧ 8 * (32 * (256 + 2 * 128)) ≤ 3 * 256 * 256 ∧ 3 * 256 * 256 < 8 * 256 * 256) ∧
    (32 * (1024 + 2 * 128) ≤ 3 * 32 * 1024 ∧ 8 * (32 * (1024 + 2 * 128)) ≤ 3 * 256 * 1024 ∧ 3 * 256 * 1024 < 8 * 256 * 1024) := by
  decide

end ECDLP.R351
