import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace B47H_2

def eAdd (z w : ℤ × ℤ) : ℤ × ℤ := (z.1 + w.1, z.2 + w.2)
def eSub (z w : ℤ × ℤ) : ℤ × ℤ := (z.1 - w.1, z.2 - w.2)
def eMul (z w : ℤ × ℤ) : ℤ × ℤ :=
  (z.1 * w.1 - z.2 * w.2, z.1 * w.2 + z.2 * w.1 - z.2 * w.2)
def eConj (z : ℤ × ℤ) : ℤ × ℤ := (z.1 - z.2, -z.2)
def eNorm (z : ℤ × ℤ) : ℤ := z.1 ^ 2 - z.1 * z.2 + z.2 ^ 2
def eDvd (d z : ℤ × ℤ) : Prop := ∃ q : ℤ × ℤ, z = eMul d q

private theorem eNorm_nonneg (z : ℤ × ℤ) : 0 ≤ eNorm z := by
  rcases z with ⟨a, b⟩; unfold eNorm; dsimp only
  have h4 : 4 * (a ^ 2 - a * b + b ^ 2) = (2 * a - b) ^ 2 + 3 * b ^ 2 := by ring
  nlinarith [sq_nonneg (2 * a - b), sq_nonneg b]

private theorem eNorm_eq_zero_iff (z : ℤ × ℤ) : eNorm z = 0 ↔ z = (0, 0) := by
  rcases z with ⟨a, b⟩; unfold eNorm; dsimp only
  constructor
  · intro h
    have h4 : (2 * a - b) ^ 2 + 3 * b ^ 2 = 0 := by
      linarith [show 4 * (a ^ 2 - a * b + b ^ 2) = (2 * a - b) ^ 2 + 3 * b ^ 2 by ring]
    have hb : b = 0 := by nlinarith [sq_nonneg (2 * a - b), sq_nonneg b]
    have ha : a = 0 := by nlinarith [sq_nonneg (2 * a - b)]
    exact Prod.ext ha hb
  · intro h; rcases Prod.mk.inj h with ⟨rfl, rfl⟩; ring

private theorem eEuclid (α β : ℤ × ℤ) (hβ : β ≠ (0, 0)) :
    ∃ q r : ℤ × ℤ, α = eAdd (eMul q β) r ∧ eNorm r < eNorm β := by
  rcases α with ⟨a, b⟩; rcases β with ⟨c, d⟩
  set N := eNorm (c, d)
  have hNpos : 0 < N := by
    have hge := eNorm_nonneg (c, d)
    have hne : N ≠ 0 := fun h0 => hβ ((eNorm_eq_zero_iff (c, d)).mp h0)
    omega
  set x := a * c - a * d + b * d
  set y := b * c - a * d
  set q1 := (2 * x + N) / (2 * N)
  set q2 := (2 * y + N) / (2 * N)
  set q : ℤ × ℤ := (q1, q2)
  set r : ℤ × ℤ := eSub (a, b) (eMul q (c, d))
  have h2Npos : 0 < 2 * N := by omega
  have hu : -N ≤ 2 * (x - N * q1) ∧ 2 * (x - N * q1) ≤ N := by
    have hdiv : 2 * x + N = (2 * N) * q1 + (2 * x + N) % (2 * N) :=
      (Int.mul_ediv_add_emod (2 * x + N) (2 * N)).symm
    have hrem0 : 0 ≤ (2 * x + N) % (2 * N) := Int.emod_nonneg _ (by omega)
    have hrem1 : (2 * x + N) % (2 * N) < 2 * N := Int.emod_lt_of_pos _ h2Npos
    constructor <;> linarith
  have hv : -N ≤ 2 * (y - N * q2) ∧ 2 * (y - N * q2) ≤ N := by
    have hdiv : 2 * y + N = (2 * N) * q2 + (2 * y + N) % (2 * N) :=
      (Int.mul_ediv_add_emod (2 * y + N) (2 * N)).symm
    have hrem0 : 0 ≤ (2 * y + N) % (2 * N) := Int.emod_nonneg _ (by omega)
    have hrem1 : (2 * y + N) % (2 * N) < 2 * N := Int.emod_lt_of_pos _ h2Npos
    constructor <;> linarith
  set u := x - N * q1; set v := y - N * q2
  have hnrN : eNorm r * N = eNorm (u, v) := by
    unfold r eSub eMul eNorm; dsimp only [u, v, x, y, q, N, eNorm]; ring
  have h4uv : 4 * eNorm (u, v) ≤ 3 * N ^ 2 := by
    unfold eNorm; dsimp only
    have hu2 : (2 * u) ^ 2 ≤ N ^ 2 := by nlinarith [hu.1, hu.2]
    have hv2 : (2 * v) ^ 2 ≤ N ^ 2 := by nlinarith [hv.1, hv.2]
    have huv : -(N ^ 2) ≤ (2 * u) * (2 * v) ∧ (2 * u) * (2 * v) ≤ N ^ 2 := by
      constructor <;> nlinarith [hu.1, hu.2, hv.1, hv.2]
    have h4 : 4 * (u ^ 2 - u * v + v ^ 2) = (2 * u) ^ 2 - (2 * u) * (2 * v) + (2 * v) ^ 2 := by ring
    linarith
  have hlt : eNorm r < N := by nlinarith
  refine ⟨q, r, ?_, hlt⟩
  unfold r eAdd eSub; dsimp only; apply Prod.ext <;> ring

private theorem eDvd_linear {d α β : ℤ × ℤ} (hα : eDvd d α) (hβ : eDvd d β) (u v : ℤ × ℤ) :
    eDvd d (eAdd (eMul u α) (eMul v β)) := by
  rcases hα with ⟨q1, rfl⟩; rcases hβ with ⟨q2, rfl⟩
  refine ⟨eAdd (eMul u q1) (eMul v q2), ?_⟩
  unfold eAdd eMul; apply Prod.ext <;> ring

/-- Eisenstein Ring `ℤ[ω]` Bézout Identity & Greatest Common Divisor Theorem (`PID` Foundation):
    Proved via `Nat.strongRecOn` on the Eisenstein Norm! -/
theorem eisenstein_bezout_gcd_pid_foundation :
    (∀ d α β u v : ℤ × ℤ, eDvd d α → eDvd d β → eDvd d (eAdd (eMul u α) (eMul v β))) ∧
    (∀ α β : ℤ × ℤ, ∃ d u v : ℤ × ℤ,
      eDvd d α ∧ eDvd d β ∧ eAdd (eMul u α) (eMul v β) = d ∧
      (∀ c : ℤ × ℤ, eDvd c α → eDvd c β → eDvd c d)) := by
  refine ⟨fun d α β u v h1 h2 => eDvd_linear h1 h2 u v, ?_⟩
  have hmain : ∀ n : ℕ, ∀ α β : ℤ × ℤ, (eNorm β).toNat = n →
      ∃ d u v : ℤ × ℤ, eDvd d α ∧ eDvd d β ∧ eAdd (eMul u α) (eMul v β) = d := by
    intro n
    refine Nat.strongRecOn n ?_
    intro n ih α β hβn
    by_cases hβ0 : β = (0, 0)
    · subst hβ0
      refine ⟨α, (1, 0), (0, 0), ⟨(1, 0), ?_⟩, ⟨(0, 0), ?_⟩, ?_⟩
      · unfold eMul; apply Prod.ext <;> ring
      · unfold eMul; apply Prod.ext <;> ring
      · unfold eAdd eMul; apply Prod.ext <;> ring
    · rcases eEuclid α β hβ0 with ⟨q, r, hα_eq, hr_lt⟩
      have hβ_nn : 0 ≤ eNorm β := eNorm_nonneg β
      have hr_nn : 0 ≤ eNorm r := eNorm_nonneg r
      have hlt_nat : (eNorm r).toNat < n := by omega
      rcases ih (eNorm r).toNat hlt_nat β r rfl with ⟨d, u1, v1, hdβ, hdr, hbez⟩
      have hdα : eDvd d α := by
        rw [hα_eq]
        rcases hdβ with ⟨k1, hk1⟩; rcases hdr with ⟨k2, hk2⟩
        refine ⟨eAdd (eMul q k1) k2, ?_⟩
        rw [hk1, hk2]; unfold eAdd eMul; apply Prod.ext <;> ring
      refine ⟨d, v1, eSub u1 (eMul v1 q), hdα, hdβ, ?_⟩
      rw [← hbez, hα_eq]
      unfold eAdd eSub eMul; apply Prod.ext <;> ring
  intro α β
  rcases hmain (eNorm β).toNat α β rfl with ⟨d, u, v, hdα, hdβ, hbez⟩
  refine ⟨d, u, v, hdα, hdβ, hbez, ?_⟩
  intro c hcα hcβ
  rw [← hbez]
  exact eDvd_linear hcα hcβ u v

end B47H_2
