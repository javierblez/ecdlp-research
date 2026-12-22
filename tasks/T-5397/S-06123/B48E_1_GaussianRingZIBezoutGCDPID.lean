import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace B48E_1

def gAdd (z w : ℤ × ℤ) : ℤ × ℤ := (z.1 + w.1, z.2 + w.2)
def gSub (z w : ℤ × ℤ) : ℤ × ℤ := (z.1 - w.1, z.2 - w.2)
def gMul (z w : ℤ × ℤ) : ℤ × ℤ := (z.1 * w.1 - z.2 * w.2, z.1 * w.2 + z.2 * w.1)
def gNorm (z : ℤ × ℤ) : ℤ := z.1 ^ 2 + z.2 ^ 2
def gDvd (d z : ℤ × ℤ) : Prop := ∃ q : ℤ × ℤ, z = gMul d q

private theorem gNorm_nonneg (z : ℤ × ℤ) : 0 ≤ gNorm z := by
  unfold gNorm; nlinarith [sq_nonneg z.1, sq_nonneg z.2]

private theorem gNorm_eq_zero_iff (z : ℤ × ℤ) : gNorm z = 0 ↔ z = (0, 0) := by
  rcases z with ⟨a, b⟩; unfold gNorm; dsimp only
  constructor
  · intro h
    have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    have hb : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
    exact Prod.ext ha hb
  · intro h; rcases Prod.mk.inj h with ⟨rfl, rfl⟩; ring

private theorem gEuclid (α β : ℤ × ℤ) (hβ : β ≠ (0, 0)) :
    ∃ q r : ℤ × ℤ, α = gAdd (gMul q β) r ∧ 2 * gNorm r ≤ gNorm β := by
  rcases α with ⟨a, b⟩; rcases β with ⟨c, d⟩
  set N := gNorm (c, d)
  have hNpos : 0 < N := by
    have hge := gNorm_nonneg (c, d)
    have hne : N ≠ 0 := fun h0 => hβ ((gNorm_eq_zero_iff (c, d)).mp h0)
    omega
  set x := a * c + b * d
  set y := b * c - a * d
  set q1 := (2 * x + N) / (2 * N)
  set q2 := (2 * y + N) / (2 * N)
  set q : ℤ × ℤ := (q1, q2)
  set r : ℤ × ℤ := gSub (a, b) (gMul q (c, d))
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
  have hnrN : gNorm r * N = gNorm (u, v) := by
    unfold r gSub gMul gNorm; dsimp only [u, v, x, y, q, N, gNorm]; ring
  have h4uv : 4 * gNorm (u, v) ≤ 2 * N ^ 2 := by
    unfold gNorm; dsimp only
    have hu2 : (2 * u) ^ 2 ≤ N ^ 2 := by nlinarith [hu.1, hu.2]
    have hv2 : (2 * v) ^ 2 ≤ N ^ 2 := by nlinarith [hv.1, hv.2]
    have h4 : 4 * (u ^ 2 + v ^ 2) = (2 * u) ^ 2 + (2 * v) ^ 2 := by ring
    linarith
  have hbound : 2 * gNorm r ≤ N := by nlinarith
  refine ⟨q, r, ?_, hbound⟩
  unfold r gAdd gSub; dsimp only; apply Prod.ext <;> ring

private theorem gDvd_linear {d α β : ℤ × ℤ} (hα : gDvd d α) (hβ : gDvd d β) (u v : ℤ × ℤ) :
    gDvd d (gAdd (gMul u α) (gMul v β)) := by
  rcases hα with ⟨q1, rfl⟩; rcases hβ with ⟨q2, rfl⟩
  refine ⟨gAdd (gMul u q1) (gMul v q2), ?_⟩
  unfold gAdd gMul; apply Prod.ext <;> ring

/-- Gaussian Integer Ring `ℤ[i]` (`j = 1728` CM Endomorphism Ring) Euclidean Division (`2*N(r) ≤ N(β)`) &
    Full Bézout / GCD Theorem (`PID` Foundation via `Nat.strongRecOn`). -/
theorem gaussian_zi_euclid_and_bezout_pid :
    (∀ α β : ℤ × ℤ, gNorm (gMul α β) = gNorm α * gNorm β) ∧
    (∀ α β : ℤ × ℤ, β ≠ (0, 0) → ∃ q r : ℤ × ℤ, α = gAdd (gMul q β) r ∧ 2 * gNorm r ≤ gNorm β) ∧
    (∀ α β : ℤ × ℤ, ∃ d u v : ℤ × ℤ,
      gDvd d α ∧ gDvd d β ∧ gAdd (gMul u α) (gMul v β) = d ∧
      (∀ c : ℤ × ℤ, gDvd c α → gDvd c β → gDvd c d)) := by
  refine ⟨fun α β => by unfold gNorm gMul; ring, gEuclid, ?_⟩
  have hmain : ∀ n : ℕ, ∀ α β : ℤ × ℤ, (gNorm β).toNat = n →
      ∃ d u v : ℤ × ℤ, gDvd d α ∧ gDvd d β ∧ gAdd (gMul u α) (gMul v β) = d := by
    intro n
    refine Nat.strongRecOn n ?_
    intro n ih α β hβn
    by_cases hβ0 : β = (0, 0)
    · subst hβ0
      refine ⟨α, (1, 0), (0, 0), ⟨(1, 0), ?_⟩, ⟨(0, 0), ?_⟩, ?_⟩
      · unfold gMul; apply Prod.ext <;> ring
      · unfold gMul; apply Prod.ext <;> ring
      · unfold gAdd gMul; apply Prod.ext <;> ring
    · rcases gEuclid α β hβ0 with ⟨q, r, hα_eq, hr_le⟩
      have hβ_pos : 0 < gNorm β := by
        have hge := gNorm_nonneg β
        have hne : gNorm β ≠ 0 := fun h0 => hβ0 ((gNorm_eq_zero_iff β).mp h0)
        omega
      have hr_nn : 0 ≤ gNorm r := gNorm_nonneg r
      have hr_lt : gNorm r < gNorm β := by omega
      have hlt_nat : (gNorm r).toNat < n := by omega
      rcases ih (gNorm r).toNat hlt_nat β r rfl with ⟨d, u1, v1, hdβ, hdr, hbez⟩
      have hdα : gDvd d α := by
        rw [hα_eq]
        rcases hdβ with ⟨k1, hk1⟩; rcases hdr with ⟨k2, hk2⟩
        refine ⟨gAdd (gMul q k1) k2, ?_⟩
        rw [hk1, hk2]; unfold gAdd gMul; apply Prod.ext <;> ring
      refine ⟨d, v1, gSub u1 (gMul v1 q), hdα, hdβ, ?_⟩
      rw [← hbez, hα_eq]
      unfold gAdd gSub gMul; apply Prod.ext <;> ring
  intro α β
  rcases hmain (gNorm β).toNat α β rfl with ⟨d, u, v, hdα, hdβ, hbez⟩
  refine ⟨d, u, v, hdα, hdβ, hbez, ?_⟩
  intro c hcα hcβ
  rw [← hbez]
  exact gDvd_linear hcα hcβ u v

end B48E_1
