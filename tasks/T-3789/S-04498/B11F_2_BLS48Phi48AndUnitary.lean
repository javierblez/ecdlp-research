import Mathlib.Tactic.Ring

namespace B11F_2

/-- Inductive power congruence lift over `ℤ`: `r ∣ (a - b) → ∀ k, r ∣ (a^k - b^k)`. -/
private theorem dvd_pow_sub (r a b : ℤ) (h : r ∣ a - b) (k : ℕ) : r ∣ a ^ k - b ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    obtain ⟨q1, hq1⟩ := h
    obtain ⟨q2, hq2⟩ := ih
    refine ⟨q1 * a ^ k + b * q2, ?_⟩
    calc a ^ (k + 1) - b ^ (k + 1) = (a - b) * a ^ k + b * (a ^ k - b ^ k) := by ring
      _ = r * (q1 * a ^ k + b * q2) := by rw [hq1, hq2]; ring

/-- General `BLS48` Optimal-Ate, `Φ_48(p)`, and unitary `p^24 ≡ -1 (mod r)` divisibility theorem:
    for ANY `u r p : ℤ` with `r = u^16 - u^8 + 1` and `r ∣ (p - u)`, proves:
    `r ∣ (p^16 - p^8 + 1)` (embedding degree `k = 48`) and `r ∣ (p^24 + 1)` (`F_{p^48}/F_{p^24}` unitary law). -/
theorem bls48_phi48_and_p24_of_congr (u r p : ℤ)
    (hr : r = u ^ 16 - u ^ 8 + 1) (hpu : r ∣ p - u) :
    r ∣ (p ^ 16 - p ^ 8 + 1) ∧ r ∣ (p ^ 24 + 1) := by
  obtain ⟨q16, hq16⟩ := dvd_pow_sub r p u hpu 16
  obtain ⟨q8, hq8⟩ := dvd_pow_sub r p u hpu 8
  obtain ⟨q24, hq24⟩ := dvd_pow_sub r p u hpu 24
  constructor
  · refine ⟨q16 - q8 + 1, ?_⟩
    calc p ^ 16 - p ^ 8 + 1
        = (p ^ 16 - u ^ 16) - (p ^ 8 - u ^ 8) + (u ^ 16 - u ^ 8 + 1) := by ring
      _ = r * q16 - r * q8 + r := by rw [hq16, hq8, ← hr]
      _ = r * (q16 - q8 + 1) := by ring
  · refine ⟨q24 + (u ^ 8 + 1), ?_⟩
    calc p ^ 24 + 1 = (p ^ 24 - u ^ 24) + (u ^ 8 + 1) * (u ^ 16 - u ^ 8 + 1) := by ring
      _ = r * q24 + (u ^ 8 + 1) * r := by rw [hq24, ← hr]
      _ = r * (q24 + (u ^ 8 + 1)) := by ring

/-- Instantiation for every `BLS48` seed `u = 3*m + 1` and prime `p = 3*m^2*r + u`:
    proves `r ∣ (p - u)`, `r ∣ (p^16 - p^8 + 1)`, and `r ∣ (p^24 + 1)` simultaneously. -/
theorem bls48_ate_phi48_and_p24 (m : ℤ) :
    let u := 3 * m + 1
    let r := u ^ 16 - u ^ 8 + 1
    let p := 3 * m ^ 2 * r + u
    r ∣ (p - u) ∧ r ∣ (p ^ 16 - p ^ 8 + 1) ∧ r ∣ (p ^ 24 + 1) := by
  intro u r p
  have hpu : r ∣ p - u := ⟨3 * m ^ 2, by dsimp only [p]; ring⟩
  have h := bls48_phi48_and_p24_of_congr u r p rfl hpu
  exact ⟨hpu, h.1, h.2⟩

end B11F_2
