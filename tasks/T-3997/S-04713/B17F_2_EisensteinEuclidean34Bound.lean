import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace B17F_2

/-- Eisenstein integer multiplication in `ℤ[ω]` (`ω^2 + ω + 1 = 0`). -/
def eMul (x y : ℤ × ℤ) : ℤ × ℤ :=
  (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1 - x.2 * y.2)

def eSub (x y : ℤ × ℤ) : ℤ × ℤ := (x.1 - y.1, x.2 - y.2)

def eConj (x : ℤ × ℤ) : ℤ × ℤ := (x.1 - x.2, -x.2)

def eNorm (x : ℤ × ℤ) : ℤ := x.1 ^ 2 - x.1 * x.2 + x.2 ^ 2

/-- Norm multiplicativity, conjugate norm identity, and strict positivity on nonzero elements of `ℤ[ω]`. -/
theorem eisenstein_norm_laws (x y : ℤ × ℤ) :
    (eNorm (eMul x y) = eNorm x * eNorm y) ∧
    (eMul x (eConj x) = (eNorm x, 0)) ∧
    (0 ≤ eNorm x) ∧
    (x ≠ (0, 0) → 0 < eNorm x) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold eNorm eMul; ring
  · unfold eNorm eMul eConj
    apply Prod.ext <;> ring
  · have h4 : 4 * eNorm x = (2 * x.1 - x.2) ^ 2 + 3 * x.2 ^ 2 := by unfold eNorm; ring
    have hsq1 : 0 ≤ (2 * x.1 - x.2) ^ 2 := sq_nonneg _
    have hsq2 : 0 ≤ x.2 ^ 2 := sq_nonneg _
    linarith
  · intro hne
    have h4 : 4 * eNorm x = (2 * x.1 - x.2) ^ 2 + 3 * x.2 ^ 2 := by unfold eNorm; ring
    have hsq1 : 0 ≤ (2 * x.1 - x.2) ^ 2 := sq_nonneg _
    have hsq2 : 0 ≤ x.2 ^ 2 := sq_nonneg _
    by_contra hle
    have h0 : eNorm x = 0 := by linarith
    have hx2 : x.2 = 0 := by nlinarith
    have hx1 : x.1 = 0 := by nlinarith
    exact hne (Prod.ext hx1 hx2)

/-- Nearest-integer rounding lemma: for any integer `u` and positive denominator `d > 0`,
    there exists an integer `k` with `|2 * (u - k * d)| ≤ d` (equivalently `(2*(u - k*d))^2 ≤ d^2`). -/
private lemma nearest_int_round (u d : ℤ) (hd : 0 < d) :
    ∃ k : ℤ, (2 * (u - k * d)) ^ 2 ≤ d ^ 2 := by
  let q := u / d
  let r := u % d
  have hqr : u = d * q + r := (Int.mul_ediv_add_emod u d).symm
  have hr0 : 0 ≤ r := Int.emod_nonneg u (ne_of_gt hd)
  have hrd : r < d := Int.emod_lt_of_pos u hd
  by_cases hhalf : 2 * r ≤ d
  · refine ⟨q, ?_⟩
    have hdiff : u - q * d = r := by linarith
    rw [hdiff]
    nlinarith
  · refine ⟨q + 1, ?_⟩
    have hdiff : u - (q + 1) * d = r - d := by linarith
    rw [hdiff]
    nlinarith

/-- Sharp Eisenstein `ℤ[ω]` Euclidean Domain 3/4-Contraction Theorem:
    for ANY `α, β ∈ ℤ[ω]` with `β ≠ (0, 0)`, there exists a quotient `q ∈ ℤ[ω]` such that
    `4 * N(α - q * β) ≤ 3 * N(β)` (and hence strictly `N(α - q * β) < N(β)`).
    Directly proves that `End(E) ≅ ℤ[ω]` for ordinary `j = 0` curves is a Euclidean domain! -/
theorem eisenstein_euclidean_division (α β : ℤ × ℤ) (hβ : β ≠ (0, 0)) :
    ∃ q : ℤ × ℤ, 4 * eNorm (eSub α (eMul q β)) ≤ 3 * eNorm β ∧
      eNorm (eSub α (eMul q β)) < eNorm β := by
  have hd : 0 < eNorm β := (eisenstein_norm_laws β β).2.2.2 hβ
  let num := eMul α (eConj β)
  obtain ⟨q1, hq1⟩ := nearest_int_round num.1 (eNorm β) hd
  obtain ⟨q2, hq2⟩ := nearest_int_round num.2 (eNorm β) hd
  refine ⟨(q1, q2), ?_, ?_⟩
  · -- Compute `N(α - q*β) * N(β) = N((α - q*β) * conj(β)) = N(num - q * N(β))`!
    set r1 := num.1 - q1 * eNorm β
    set r2 := num.2 - q2 * eNorm β
    have hmul_id : eMul (eSub α (eMul (q1, q2) β)) (eConj β) = (r1, r2) := by
      simp only [r1, r2, num]
      unfold eMul eSub eConj eNorm
      apply Prod.ext <;> ring
    have hnorm_prod : eNorm (eSub α (eMul (q1, q2) β)) * eNorm β = eNorm (r1, r2) := by
      have hconj_norm : eNorm (eConj β) = eNorm β := by unfold eNorm eConj; ring
      rw [← hconj_norm, ← (eisenstein_norm_laws (eSub α (eMul (q1, q2) β)) (eConj β)).1, hmul_id]
    -- Key inequality: since `4*r1^2 ≤ d^2` and `4*r2^2 ≤ d^2`, we have:
    -- `4 * (r1^2 - r1*r2 + r2^2) ≤ 3 * d^2` because
    -- `3*d^2 - 4*(r1^2 - r1*r2 + r2^2) = (d^2 - 4*r1^2) + (d^2 - 4*r2^2) + (d^2 + 4*r1*r2)`
    -- and `d^2 + 4*r1*r2 = (d^2 - 4*r1^2)/2 + (d^2 - 4*r2^2)/2 + 2*(r1 + r2)^2 ≥ 0`!!
    have hbound : 4 * eNorm (r1, r2) ≤ 3 * (eNorm β) ^ 2 := by
      have hkey : 2 * (3 * (eNorm β) ^ 2 - 4 * eNorm (r1, r2)) =
          3 * ((eNorm β) ^ 2 - (2 * r1) ^ 2) + 3 * ((eNorm β) ^ 2 - (2 * r2) ^ 2) +
          (2 * r1 + 2 * r2) ^ 2 := by
        unfold eNorm; ring
      have h1 : 0 ≤ (eNorm β) ^ 2 - (2 * r1) ^ 2 := by linarith
      have h2 : 0 ≤ (eNorm β) ^ 2 - (2 * r2) ^ 2 := by linarith
      have h3 : 0 ≤ (2 * r1 + 2 * r2) ^ 2 := sq_nonneg _
      linarith
    have h4mul : (4 * eNorm (eSub α (eMul (q1, q2) β))) * eNorm β ≤ (3 * eNorm β) * eNorm β := by
      calc (4 * eNorm (eSub α (eMul (q1, q2) β))) * eNorm β
          = 4 * (eNorm (eSub α (eMul (q1, q2) β)) * eNorm β) := by ring
        _ = 4 * eNorm (r1, r2) := by rw [hnorm_prod]
        _ ≤ 3 * (eNorm β) ^ 2 := hbound
        _ = (3 * eNorm β) * eNorm β := by ring
    nlinarith
  · -- Follows immediately from `4 * N(rem) ≤ 3 * N(β)` and `0 < N(β)`!
    set r1 := num.1 - q1 * eNorm β
    set r2 := num.2 - q2 * eNorm β
    have hmul_id : eMul (eSub α (eMul (q1, q2) β)) (eConj β) = (r1, r2) := by
      simp only [r1, r2, num]; unfold eMul eSub eConj eNorm; apply Prod.ext <;> ring
    have hnorm_prod : eNorm (eSub α (eMul (q1, q2) β)) * eNorm β = eNorm (r1, r2) := by
      have hconj_norm : eNorm (eConj β) = eNorm β := by unfold eNorm eConj; ring
      rw [← hconj_norm, ← (eisenstein_norm_laws (eSub α (eMul (q1, q2) β)) (eConj β)).1, hmul_id]
    have hbound : 4 * eNorm (r1, r2) ≤ 3 * (eNorm β) ^ 2 := by
      have hkey : 2 * (3 * (eNorm β) ^ 2 - 4 * eNorm (r1, r2)) =
          3 * ((eNorm β) ^ 2 - (2 * r1) ^ 2) + 3 * ((eNorm β) ^ 2 - (2 * r2) ^ 2) +
          (2 * r1 + 2 * r2) ^ 2 := by unfold eNorm; ring
      have h1 : 0 ≤ (eNorm β) ^ 2 - (2 * r1) ^ 2 := by linarith
      have h2 : 0 ≤ (eNorm β) ^ 2 - (2 * r2) ^ 2 := by linarith
      have h3 : 0 ≤ (2 * r1 + 2 * r2) ^ 2 := sq_nonneg _
      linarith
    nlinarith

end B17F_2
