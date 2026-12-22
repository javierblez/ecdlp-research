import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace B51A_1

def z2Add (z w : ℤ × ℤ) : ℤ × ℤ := (z.1 + w.1, z.2 + w.2)
def z2Sub (z w : ℤ × ℤ) : ℤ × ℤ := (z.1 - w.1, z.2 - w.2)
def z2Mul (z w : ℤ × ℤ) : ℤ × ℤ := (z.1 * w.1 - 2 * z.2 * w.2, z.1 * w.2 + z.2 * w.1)
def z2Norm (z : ℤ × ℤ) : ℤ := z.1 ^ 2 + 2 * z.2 ^ 2
def z2Dvd (d z : ℤ × ℤ) : Prop := ∃ q : ℤ × ℤ, z = z2Mul d q

private theorem z2Norm_nonneg (z : ℤ × ℤ) : 0 ≤ z2Norm z := by
  unfold z2Norm; nlinarith [sq_nonneg z.1, sq_nonneg z.2]

private theorem z2Norm_eq_zero_iff (z : ℤ × ℤ) : z2Norm z = 0 ↔ z = (0, 0) := by
  rcases z with ⟨a, b⟩; unfold z2Norm; dsimp only
  constructor
  · intro h; exact Prod.ext (by nlinarith [sq_nonneg a, sq_nonneg b]) (by nlinarith [sq_nonneg a, sq_nonneg b])
  · intro h; rcases Prod.mk.inj h with ⟨rfl, rfl⟩; ring

private theorem z2Euclid (α β : ℤ × ℤ) (hβ : β ≠ (0, 0)) :
    ∃ q r : ℤ × ℤ, α = z2Add (z2Mul q β) r ∧ 4 * z2Norm r ≤ 3 * z2Norm β := by
  rcases α with ⟨a, b⟩; rcases β with ⟨c, d⟩
  set N := z2Norm (c, d)
  have hNpos : 0 < N := by
    have hge := z2Norm_nonneg (c, d)
    have hne : N ≠ 0 := fun h0 => hβ ((z2Norm_eq_zero_iff (c, d)).mp h0)
    omega
  set x := a * c + 2 * b * d
  set y := b * c - a * d
  set q1 := (2 * x + N) / (2 * N)
  set q2 := (2 * y + N) / (2 * N)
  set q : ℤ × ℤ := (q1, q2)
  set r : ℤ × ℤ := z2Sub (a, b) (z2Mul q (c, d))
  have h2Npos : 0 < 2 * N := by omega
  have hu : -N ≤ 2 * (x - N * q1) ∧ 2 * (x - N * q1) ≤ N := by
    have hdiv : 2 * x + N = (2 * N) * q1 + (2 * x + N) % (2 * N) :=
      (Int.mul_ediv_add_emod (2 * x + N) (2 * N)).symm
    have h0 : 0 ≤ (2 * x + N) % (2 * N) := Int.emod_nonneg _ (by omega)
    have h1 : (2 * x + N) % (2 * N) < 2 * N := Int.emod_lt_of_pos _ h2Npos
    constructor <;> linarith
  have hv : -N ≤ 2 * (y - N * q2) ∧ 2 * (y - N * q2) ≤ N := by
    have hdiv : 2 * y + N = (2 * N) * q2 + (2 * y + N) % (2 * N) :=
      (Int.mul_ediv_add_emod (2 * y + N) (2 * N)).symm
    have h0 : 0 ≤ (2 * y + N) % (2 * N) := Int.emod_nonneg _ (by omega)
    have h1 : (2 * y + N) % (2 * N) < 2 * N := Int.emod_lt_of_pos _ h2Npos
    constructor <;> linarith
  set u := x - N * q1; set v := y - N * q2
  have hnrN : z2Norm r * N = z2Norm (u, v) := by
    unfold r z2Sub z2Mul z2Norm; dsimp only [u, v, x, y, q, N, z2Norm]; ring
  have h4uv : 4 * z2Norm (u, v) ≤ 3 * N ^ 2 := by
    unfold z2Norm; dsimp only
    have hu2 : (2 * u) ^ 2 ≤ N ^ 2 := by nlinarith [hu.1, hu.2]
    have hv2 : (2 * v) ^ 2 ≤ N ^ 2 := by nlinarith [hv.1, hv.2]
    have h4 : 4 * (u ^ 2 + 2 * v ^ 2) = (2 * u) ^ 2 + 2 * (2 * v) ^ 2 := by ring
    linarith
  have hbound : 4 * z2Norm r ≤ 3 * N := by nlinarith
  refine ⟨q, r, ?_, hbound⟩
  unfold r z2Add z2Sub; dsimp only; apply Prod.ext <;> ring

private theorem z2Dvd_linear {d α β : ℤ × ℤ} (hα : z2Dvd d α) (hβ : z2Dvd d β) (u v : ℤ × ℤ) :
    z2Dvd d (z2Add (z2Mul u α) (z2Mul v β)) := by
  rcases hα with ⟨q1, rfl⟩; rcases hβ with ⟨q2, rfl⟩
  refine ⟨z2Add (z2Mul u q1) (z2Mul v q2), ?_⟩
  unfold z2Add z2Mul; apply Prod.ext <;> ring

/-- Bandersnatch CM Endomorphism Ring `ℤ[√-2]` (`D = -8, j = 8000`): Norm Multiplicativity,
    Unit Classification `{±1}`, Sharp `3/4`-Covering-Radius Euclidean Division & Bézout/GCD (`PID`). -/
theorem bandersnatch_zsqrt_neg2_euclid_and_bezout_pid :
    (∀ α β : ℤ × ℤ, z2Norm (z2Mul α β) = z2Norm α * z2Norm β) ∧
    (∀ u : ℤ × ℤ, z2Norm u = 1 ↔ u = (1, 0) ∨ u = (-1, 0)) ∧
    (∀ α β : ℤ × ℤ, β ≠ (0, 0) → ∃ q r : ℤ × ℤ, α = z2Add (z2Mul q β) r ∧ 4 * z2Norm r ≤ 3 * z2Norm β) ∧
    (∀ α β : ℤ × ℤ, ∃ d u v : ℤ × ℤ,
      z2Dvd d α ∧ z2Dvd d β ∧ z2Add (z2Mul u α) (z2Mul v β) = d ∧
      (∀ c : ℤ × ℤ, z2Dvd c α → z2Dvd c β → z2Dvd c d)) := by
  refine ⟨fun α β => by unfold z2Norm z2Mul; ring, ?_, z2Euclid, ?_⟩
  · rintro ⟨a, b⟩; unfold z2Norm; dsimp only
    constructor
    · intro h
      have hb : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
      subst hb
      have ha2 : a ^ 2 = 1 := by linarith
      have ha : a = 1 ∨ a = -1 := by
        have : (a - 1) * (a + 1) = 0 := by linarith
        rcases mul_eq_zero.mp this with h1 | h2
        · left; linarith
        · right; linarith
      rcases ha with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (h | h) <;> (rcases Prod.mk.inj h with ⟨rfl, rfl⟩; ring)
  · have hmain : ∀ n : ℕ, ∀ α β : ℤ × ℤ, (z2Norm β).toNat = n →
        ∃ d u v : ℤ × ℤ, z2Dvd d α ∧ z2Dvd d β ∧ z2Add (z2Mul u α) (z2Mul v β) = d := by
      intro n; refine Nat.strongRecOn n ?_
      intro n ih α β hβn
      by_cases hβ0 : β = (0, 0)
      · subst hβ0
        refine ⟨α, (1, 0), (0, 0), ⟨(1, 0), ?_⟩, ⟨(0, 0), ?_⟩, ?_⟩
        · unfold z2Mul; apply Prod.ext <;> ring
        · unfold z2Mul; apply Prod.ext <;> ring
        · unfold z2Add z2Mul; apply Prod.ext <;> ring
      · rcases z2Euclid α β hβ0 with ⟨q, r, hα_eq, hr_le⟩
        have hβ_pos : 0 < z2Norm β := by
          have hge := z2Norm_nonneg β
          have hne : z2Norm β ≠ 0 := fun h0 => hβ0 ((z2Norm_eq_zero_iff β).mp h0)
          omega
        have hr_nn := z2Norm_nonneg r
        have hr_lt : z2Norm r < z2Norm β := by omega
        rcases ih (z2Norm r).toNat (by omega) β r rfl with ⟨d, u1, v1, hdβ, hdr, hbez⟩
        have hdα : z2Dvd d α := by
          rw [hα_eq]; rcases hdβ with ⟨k1, hk1⟩; rcases hdr with ⟨k2, hk2⟩
          refine ⟨z2Add (z2Mul q k1) k2, ?_⟩
          rw [hk1, hk2]; unfold z2Add z2Mul; apply Prod.ext <;> ring
        refine ⟨d, v1, z2Sub u1 (z2Mul v1 q), hdα, hdβ, ?_⟩
        rw [← hbez, hα_eq]; unfold z2Add z2Sub z2Mul; apply Prod.ext <;> ring
    intro α β
    rcases hmain (z2Norm β).toNat α β rfl with ⟨d, u, v, hdα, hdβ, hbez⟩
    refine ⟨d, u, v, hdα, hdβ, hbez, ?_⟩
    intro c hcα hcβ; rw [← hbez]; exact z2Dvd_linear hcα hcβ u v

end B51A_1
