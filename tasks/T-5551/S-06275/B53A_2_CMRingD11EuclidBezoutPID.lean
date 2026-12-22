import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace B53A_2

def d11Add (z w : ℤ × ℤ) : ℤ × ℤ := (z.1 + w.1, z.2 + w.2)
def d11Sub (z w : ℤ × ℤ) : ℤ × ℤ := (z.1 - w.1, z.2 - w.2)
def d11Mul (z w : ℤ × ℤ) : ℤ × ℤ := (z.1 * w.1 - 3 * z.2 * w.2, z.1 * w.2 + z.2 * w.1 + z.2 * w.2)
def d11Norm (z : ℤ × ℤ) : ℤ := z.1 ^ 2 + z.1 * z.2 + 3 * z.2 ^ 2
def d11Dvd (d z : ℤ × ℤ) : Prop := ∃ q : ℤ × ℤ, z = d11Mul d q

private theorem d11Norm_nonneg (z : ℤ × ℤ) : 0 ≤ d11Norm z := by
  unfold d11Norm
  have h4 : 4 * (z.1 ^ 2 + z.1 * z.2 + 3 * z.2 ^ 2) = (2 * z.1 + z.2) ^ 2 + 11 * z.2 ^ 2 := by ring
  nlinarith [sq_nonneg (2 * z.1 + z.2), sq_nonneg z.2]

private theorem d11Norm_eq_zero_iff (z : ℤ × ℤ) : d11Norm z = 0 ↔ z = (0, 0) := by
  rcases z with ⟨a, b⟩; unfold d11Norm; dsimp only
  constructor
  · intro h
    have h4 : (2 * a + b) ^ 2 + 11 * b ^ 2 = 0 := by linarith
    have hb : b = 0 := by nlinarith [sq_nonneg (2 * a + b), sq_nonneg b]
    subst hb
    exact Prod.ext (by nlinarith [sq_nonneg a]) rfl
  · intro h; rcases Prod.mk.inj h with ⟨rfl, rfl⟩; ring

private theorem d11Euclid (α β : ℤ × ℤ) (hβ : β ≠ (0, 0)) :
    ∃ q r : ℤ × ℤ, α = d11Add (d11Mul q β) r ∧ 16 * d11Norm r ≤ 15 * d11Norm β := by
  rcases α with ⟨a, b⟩; rcases β with ⟨c, d⟩
  set N := d11Norm (c, d)
  have hNpos : 0 < N := by
    have hge := d11Norm_nonneg (c, d)
    have hne : N ≠ 0 := fun h0 => hβ ((d11Norm_eq_zero_iff (c, d)).mp h0)
    omega
  set x := a * c + a * d + 3 * b * d
  set y := b * c - a * d
  set q2 := (2 * y + N) / (2 * N)
  set v := y - N * q2
  set q1 := (2 * x + v + N) / (2 * N)
  set u := x - N * q1
  set w := 2 * u + v
  set q : ℤ × ℤ := (q1, q2)
  set r : ℤ × ℤ := d11Sub (a, b) (d11Mul q (c, d))
  have h2Npos : 0 < 2 * N := by omega
  have hv : -N ≤ 2 * v ∧ 2 * v ≤ N := by
    have hdiv : 2 * y + N = (2 * N) * q2 + (2 * y + N) % (2 * N) :=
      (Int.mul_ediv_add_emod (2 * y + N) (2 * N)).symm
    have h0 : 0 ≤ (2 * y + N) % (2 * N) := Int.emod_nonneg _ (by omega)
    have h1 : (2 * y + N) % (2 * N) < 2 * N := Int.emod_lt_of_pos _ h2Npos
    constructor <;> linarith
  have hw : -N ≤ w ∧ w ≤ N := by
    have hdiv : 2 * x + v + N = (2 * N) * q1 + (2 * x + v + N) % (2 * N) :=
      (Int.mul_ediv_add_emod (2 * x + v + N) (2 * N)).symm
    have h0 : 0 ≤ (2 * x + v + N) % (2 * N) := Int.emod_nonneg _ (by omega)
    have h1 : (2 * x + v + N) % (2 * N) < 2 * N := Int.emod_lt_of_pos _ h2Npos
    have hw_eq : w = (2 * x + v) - (2 * N) * q1 := by dsimp only [w, u]; ring
    constructor <;> linarith
  have hnrN : d11Norm r * N = d11Norm (u, v) := by
    unfold r d11Sub d11Mul d11Norm; dsimp only [u, v, x, y, q, N, d11Norm]; ring
  have h16uv : 16 * d11Norm (u, v) ≤ 15 * N ^ 2 := by
    unfold d11Norm; dsimp only
    have hw2 : w ^ 2 ≤ N ^ 2 := by nlinarith [hw.1, hw.2]
    have hv2 : (2 * v) ^ 2 ≤ N ^ 2 := by nlinarith [hv.1, hv.2]
    have h16 : 16 * (u ^ 2 + u * v + 3 * v ^ 2) = 4 * w ^ 2 + 11 * (2 * v) ^ 2 := by
      dsimp only [w]; ring
    linarith
  refine ⟨q, r, ?_, by nlinarith⟩
  unfold r d11Add d11Sub; dsimp only; apply Prod.ext <;> ring

private theorem d11Dvd_linear {d α β : ℤ × ℤ} (hα : d11Dvd d α) (hβ : d11Dvd d β) (u v : ℤ × ℤ) :
    d11Dvd d (d11Add (d11Mul u α) (d11Mul v β)) := by
  rcases hα with ⟨q1, rfl⟩; rcases hβ with ⟨q2, rfl⟩
  refine ⟨d11Add (d11Mul u q1) (d11Mul v q2), ?_⟩
  unfold d11Add d11Mul; apply Prod.ext <;> ring

/-- Fifth & Final Norm-Euclidean Imaginary Quadratic CM Ring `ℤ[(1 + √-11)/2]` (`D = -11, j = -32768`):
    Norm Multiplicativity, Unit Classification `{±1}`, Sharp `15/16`-Radius Division & Bézout/GCD (`PID`). -/
theorem cm_ring_d11_euclid_and_bezout_pid :
    (∀ α β : ℤ × ℤ, d11Norm (d11Mul α β) = d11Norm α * d11Norm β) ∧
    (∀ u : ℤ × ℤ, d11Norm u = 1 ↔ u = (1, 0) ∨ u = (-1, 0)) ∧
    (∀ α β : ℤ × ℤ, β ≠ (0, 0) → ∃ q r : ℤ × ℤ, α = d11Add (d11Mul q β) r ∧ 16 * d11Norm r ≤ 15 * d11Norm β) ∧
    (∀ α β : ℤ × ℤ, ∃ d u v : ℤ × ℤ,
      d11Dvd d α ∧ d11Dvd d β ∧ d11Add (d11Mul u α) (d11Mul v β) = d ∧
      (∀ c : ℤ × ℤ, d11Dvd c α → d11Dvd c β → d11Dvd c d)) := by
  refine ⟨fun α β => by unfold d11Norm d11Mul; ring, ?_, d11Euclid, ?_⟩
  · rintro ⟨a, b⟩; unfold d11Norm; dsimp only
    constructor
    · intro h
      have h4 : (2 * a + b) ^ 2 + 11 * b ^ 2 = 4 := by linarith
      have hb : b = 0 := by nlinarith [sq_nonneg (2 * a + b), sq_nonneg b]
      subst hb
      have hfac : (a - 1) * (a + 1) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with h1 | h2
      · left; exact Prod.ext (by linarith) rfl
      · right; exact Prod.ext (by linarith) rfl
    · rintro (h | h) <;> (rcases Prod.mk.inj h with ⟨rfl, rfl⟩; ring)
  · have hmain : ∀ n : ℕ, ∀ α β : ℤ × ℤ, (d11Norm β).toNat = n →
        ∃ d u v : ℤ × ℤ, d11Dvd d α ∧ d11Dvd d β ∧ d11Add (d11Mul u α) (d11Mul v β) = d := by
      intro n; refine Nat.strongRecOn n ?_
      intro n ih α β hβn
      by_cases hβ0 : β = (0, 0)
      · subst hβ0
        refine ⟨α, (1, 0), (0, 0), ⟨(1, 0), ?_⟩, ⟨(0, 0), ?_⟩, ?_⟩
        · unfold d11Mul; apply Prod.ext <;> ring
        · unfold d11Mul; apply Prod.ext <;> ring
        · unfold d11Add d11Mul; apply Prod.ext <;> ring
      · rcases d11Euclid α β hβ0 with ⟨q, r, hα_eq, hr_le⟩
        have hβ_pos : 0 < d11Norm β := by
          have hge := d11Norm_nonneg β
          have hne : d11Norm β ≠ 0 := fun h0 => hβ0 ((d11Norm_eq_zero_iff β).mp h0)
          omega
        have hr_nn := d11Norm_nonneg r
        have hr_lt : d11Norm r < d11Norm β := by omega
        rcases ih (d11Norm r).toNat (by omega) β r rfl with ⟨d, u1, v1, hdβ, hdr, hbez⟩
        have hdα : d11Dvd d α := by
          rw [hα_eq]; rcases hdβ with ⟨k1, hk1⟩; rcases hdr with ⟨k2, hk2⟩
          refine ⟨d11Add (d11Mul q k1) k2, ?_⟩
          rw [hk1, hk2]; unfold d11Add d11Mul; apply Prod.ext <;> ring
        refine ⟨d, v1, d11Sub u1 (d11Mul v1 q), hdα, hdβ, ?_⟩
        rw [← hbez, hα_eq]; unfold d11Add d11Sub d11Mul; apply Prod.ext <;> ring
    intro α β
    rcases hmain (d11Norm β).toNat α β rfl with ⟨d, u, v, hdα, hdβ, hbez⟩
    refine ⟨d, u, v, hdα, hdβ, hbez, ?_⟩
    intro c hcα hcβ; rw [← hbez]; exact d11Dvd_linear hcα hcβ u v

end B53A_2
