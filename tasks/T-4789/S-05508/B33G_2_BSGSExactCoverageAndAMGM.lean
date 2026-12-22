import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace B33G_2

/-- Baby-Step Giant-Step (Shanks 1971) Exact Collision Coverage & Sharp AM-GM Space-Time Optimality
    Theorem (`(B + G_s)^2 ≥ 4*N`, equality iff `B = G_s ∧ N = B^2`) over ANY `AddCommGroup G`. -/
theorem bsgs_exact_coverage_and_amgm_optimality {G : Type*} [AddCommGroup G]
    (P Q : G) (B Gs N x : ℕ)
    (hB : 0 < B) (hcov : N ≤ B * Gs) (hx : x < N) (hQ : Q = (x : ℤ) • P) :
    (∃ q r : ℕ, q < Gs ∧ r < B ∧ x = q * B + r ∧ Q - ((q * B : ℕ) : ℤ) • P = (r : ℤ) • P) ∧
    (4 * N ≤ (B + Gs) ^ 2) ∧
    (4 * N = (B + Gs) ^ 2 ↔ B = Gs ∧ N = B ^ 2) := by
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨x / B, x % B, ?_, Nat.mod_lt x hB, ?_, ?_⟩
    · have hlt : x < B * Gs := lt_of_lt_of_le hx hcov
      exact (Nat.div_lt_iff_lt_mul hB).mpr (by rw [mul_comm]; exact hlt)
    · have hdiv := Nat.div_add_mod x B
      rw [mul_comm] at hdiv; exact hdiv.symm
    · have hdiv : (x : ℤ) = ((x / B * B : ℕ) : ℤ) + ((x % B : ℕ) : ℤ) := by
        have hnat : x = x / B * B + x % B := by
          have h := Nat.div_add_mod x B; rw [mul_comm] at h; exact h.symm
        exact_mod_cast hnat
      rw [hQ, hdiv, add_zsmul]; abel
  · have hsq : 4 * (B * Gs) ≤ (B + Gs) ^ 2 := by
      have hZ : (4 : ℤ) * ((B : ℤ) * (Gs : ℤ)) ≤ ((B : ℤ) + (Gs : ℤ)) ^ 2 := by
        nlinarith [sq_nonneg ((B : ℤ) - (Gs : ℤ))]
      exact_mod_cast hZ
    omega
  · constructor
    · intro heq
      have hZ : (4 : ℤ) * (N : ℤ) = ((B : ℤ) + (Gs : ℤ)) ^ 2 := by exact_mod_cast heq
      have hcovZ : (N : ℤ) ≤ (B : ℤ) * (Gs : ℤ) := by exact_mod_cast hcov
      have hdiff : ((B : ℤ) - (Gs : ℤ)) ^ 2 ≤ 0 := by nlinarith
      have hBGZ : (B : ℤ) = (Gs : ℤ) := by nlinarith [sq_nonneg ((B : ℤ) - (Gs : ℤ))]
      have hBG : B = Gs := by exact_mod_cast hBGZ
      subst hBG
      refine ⟨rfl, ?_⟩
      have h4N : 4 * N = 4 * B ^ 2 := by
        calc 4 * N = (B + B) ^ 2 := heq
          _ = 4 * B ^ 2 := by ring
      omega
    · rintro ⟨rfl, rfl⟩; ring

end B33G_2
