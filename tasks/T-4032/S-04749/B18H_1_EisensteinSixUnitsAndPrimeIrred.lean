import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace B18H_1

def eMul (x y : ℤ × ℤ) : ℤ × ℤ :=
  (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1 - x.2 * y.2)

def eNorm (x : ℤ × ℤ) : ℤ := x.1 ^ 2 - x.1 * x.2 + x.2 ^ 2

private lemma eNorm_nonneg (x : ℤ × ℤ) : 0 ≤ eNorm x := by
  have h4 : 4 * eNorm x = (2 * x.1 - x.2) ^ 2 + 3 * x.2 ^ 2 := by unfold eNorm; ring
  nlinarith [sq_nonneg (2 * x.1 - x.2), sq_nonneg x.2]

/-- Complete 6-Unit Classification of the `j = 0` CM ring `ℤ[ω]` (`Aut(E) ≅ G_6`):
    `eNorm u = 1 ↔ u ∈ {(1, 0), (-1, 0), (0, 1), (0, -1), (1, 1), (-1, -1)}`. -/
theorem eisenstein_six_units_iff (u : ℤ × ℤ) :
    eNorm u = 1 ↔
      u = (1, 0) ∨ u = (-1, 0) ∨ u = (0, 1) ∨ u = (0, -1) ∨ u = (1, 1) ∨ u = (-1, -1) := by
  rcases u with ⟨a, b⟩
  constructor
  · intro h
    have h4 : (2 * a - b) ^ 2 + 3 * b ^ 2 = 4 := by
      unfold eNorm at h; linarith
    have hb2 : b ^ 2 ≤ 1 := by nlinarith [sq_nonneg (2 * a - b)]
    have hb_lo : -1 ≤ b := by nlinarith
    have hb_hi : b ≤ 1 := by nlinarith
    have hb_cases : b = -1 ∨ b = 0 ∨ b = 1 := by omega
    rcases hb_cases with rfl | rfl | rfl
    · have ha : (2 * a + 1) ^ 2 = 1 := by linarith
      have ha_lo : -1 ≤ a := by nlinarith
      have ha_hi : a ≤ 0 := by nlinarith
      have hac : a = 0 ∨ a = -1 := by omega
      rcases hac with rfl | rfl
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
    · have ha : (2 * a) ^ 2 = 4 := by linarith
      have ha_lo : -1 ≤ a := by nlinarith
      have ha_hi : a ≤ 1 := by nlinarith
      have ha_ne0 : a ≠ 0 := by intro h0; rw [h0] at ha; norm_num at ha
      have hac : a = 1 ∨ a = -1 := by omega
      rcases hac with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    · have ha : (2 * a - 1) ^ 2 = 1 := by linarith
      have ha_lo : 0 ≤ a := by nlinarith
      have ha_hi : a ≤ 1 := by nlinarith
      have hac : a = 0 ∨ a = 1 := by omega
      rcases hac with rfl | rfl
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  · rintro (h | h | h | h | h | h) <;> cases h <;> unfold eNorm <;> norm_num

/-- Prime-Norm Irreducibility Theorem in `ℤ[ω]`:
    if `eNorm π = p` for a rational prime `p` (e.g. Frobenius `π` of a `j = 0` curve over `F_p`),
    then EVERY factorization `π = α * β` in `ℤ[ω]` forces `eNorm α = 1` or `eNorm β = 1`
    (so `α` or `β` is one of the 6 Eisenstein units — proving `π` is irreducible in `End(E)`!). -/
theorem eisenstein_prime_norm_irreducible (p : ℕ) (hp : Nat.Prime p) (π α β : ℤ × ℤ)
    (hnorm : eNorm π = (p : ℤ)) (hfac : eMul α β = π) :
    eNorm α = 1 ∨ eNorm β = 1 := by
  have hmul : eNorm α * eNorm β = (p : ℤ) := by
    have hm : eNorm (eMul α β) = eNorm α * eNorm β := by unfold eNorm eMul; ring
    rw [← hm, hfac, hnorm]
  have ha0 : 0 ≤ eNorm α := eNorm_nonneg α
  have hb0 : 0 ≤ eNorm β := eNorm_nonneg β
  lift eNorm α to ℕ using ha0 with na hna
  lift eNorm β to ℕ using hb0 with nb hnb
  have hnat : na * nb = p := by exact_mod_cast hmul
  rcases hp.eq_one_or_self_of_dvd na ⟨nb, hnat.symm⟩ with hna1 | hnap
  · left; exact_mod_cast hna1
  · right
    have hnb1 : nb = 1 := by
      have hppos : 0 < p := hp.pos
      nlinarith
    exact_mod_cast hnb1

end B18H_1
