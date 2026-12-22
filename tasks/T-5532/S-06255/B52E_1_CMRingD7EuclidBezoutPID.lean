import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace B52E_1

def d7Add (z w : ℤ × ℤ) : ℤ × ℤ := (z.1 + w.1, z.2 + w.2)
def d7Sub (z w : ℤ × ℤ) : ℤ × ℤ := (z.1 - w.1, z.2 - w.2)
def d7Mul (z w : ℤ × ℤ) : ℤ × ℤ := (z.1 * w.1 - 2 * z.2 * w.2, z.1 * w.2 + z.2 * w.1 + z.2 * w.2)
def d7Norm (z : ℤ × ℤ) : ℤ := z.1 ^ 2 + z.1 * z.2 + 2 * z.2 ^ 2
def d7Dvd (d z : ℤ × ℤ) : Prop := ∃ q : ℤ × ℤ, z = d7Mul d q

private theorem d7Norm_nonneg (z : ℤ × ℤ) : 0 ≤ d7Norm z := by
  unfold d7Norm
  have h4 : 4 * (z.1 ^ 2 + z.1 * z.2 + 2 * z.2 ^ 2) = (2 * z.1 + z.2) ^ 2 + 7 * z.2 ^ 2 := by ring
  nlinarith [sq_nonneg (2 * z.1 + z.2), sq_nonneg z.2]

private theorem d7Norm_eq_zero_iff (z : ℤ × ℤ) : d7Norm z = 0 ↔ z = (0, 0) := by
  rcases z with ⟨a, b⟩; unfold d7Norm; dsimp only
  constructor
  · intro h
    have h4 : (2 * a + b) ^ 2 + 7 * b ^ 2 = 0 := by linarith
    have hb : b = 0 := by nlinarith [sq_nonneg (2 * a + b), sq_nonneg b]
    subst hb
    exact Prod.ext (by nlinarith [sq_nonneg a]) rfl
  · intro h; rcases Prod.mk.inj h with ⟨rfl, rfl⟩; ring

private theorem d7Euclid (α β : ℤ × ℤ) (hβ : β ≠ (0, 0)) :
    ∃ q r : ℤ × ℤ, α = d7Add (d7Mul q β) r ∧ 16 * d7Norm r ≤ 11 * d7Norm β := by
  rcases α with ⟨a, b⟩; rcases β with ⟨c, d⟩
  set N := d7Norm (c, d)
  have hNpos : 0 < N := by
    have hge := d7Norm_nonneg (c, d)
    have hne : N ≠ 0 := fun h0 => hβ ((d7Norm_eq_zero_iff (c, d)).mp h0)
    omega
  set x := a * c + a * d + 2 * b * d
  set y := b * c - a * d
  set q2 := (2 * y + N) / (2 * N)
  set v := y - N * q2
  set q1 := (2 * x + v + N) / (2 * N)
  set u := x - N * q1
  set w := 2 * u + v
  set q : ℤ × ℤ := (q1, q2)
  set r : ℤ × ℤ := d7Sub (a, b) (d7Mul q (c, d))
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
  have hnrN : d7Norm r * N = d7Norm (u, v) := by
    unfold r d7Sub d7Mul d7Norm; dsimp only [u, v, x, y, q, N, d7Norm]; ring
  have h16uv : 16 * d7Norm (u, v) ≤ 11 * N ^ 2 := by
    unfold d7Norm; dsimp only
    have hw2 : w ^ 2 ≤ N ^ 2 := by nlinarith [hw.1, hw.2]
    have hv2 : (2 * v) ^ 2 ≤ N ^ 2 := by nlinarith [hv.1, hv.2]
    have h16 : 16 * (u ^ 2 + u * v + 2 * v ^ 2) = 4 * w ^ 2 + 7 * (2 * v) ^ 2 := by
      dsimp only [w]; ring
    linarith
  refine ⟨q, r, ?_, by nlinarith⟩
  unfold r d7Add d7Sub; dsimp only; apply Prod.ext <;> ring

private theorem d7Dvd_linear {d α β : ℤ × ℤ} (hα : d7Dvd d α) (hβ : d7Dvd d β) (u v : ℤ × ℤ) :
    d7Dvd d (d7Add (d7Mul u α) (d7Mul v β)) := by
  rcases hα with ⟨q1, rfl⟩; rcases hβ with ⟨q2, rfl⟩
  refine ⟨d7Add (d7Mul u q1) (d7Mul v q2), ?_⟩
  unfold d7Add d7Mul; apply Prod.ext <;> ring

/-- Class-Number-1 Heegner CM Ring `ℤ[(1 + √-7)/2]` (`D = -7, j = -3375`): Norm Multiplicativity,
    Unit Classification `{±1}`, Exact `11/16`-Radius Euclidean Division & Bézout/GCD (`PID`). -/
theorem cm_ring_d7_euclid_and_bezout_pid :
    (∀ α β : ℤ × ℤ, d7Norm (d7Mul α β) = d7Norm α * d7Norm β) ∧
    (∀ u : ℤ × ℤ, d7Norm u = 1 ↔ u = (1, 0) ∨ u = (-1, 0)) ∧
    (∀ α β : ℤ × ℤ, β ≠ (0, 0) → ∃ q r : ℤ × ℤ, α = d7Add (d7Mul q β) r ∧ 16 * d7Norm r ≤ 11 * d7Norm β) ∧
    (∀ α β : ℤ × ℤ, ∃ d u v : ℤ × ℤ,
      d7Dvd d α ∧ d7Dvd d β ∧ d7Add (d7Mul u α) (d7Mul v β) = d ∧
      (∀ c : ℤ × ℤ, d7Dvd c α → d7Dvd c β → d7Dvd c d)) := by
  refine ⟨fun α β => by unfold d7Norm d7Mul; ring, ?_, d7Euclid, ?_⟩
  · rintro ⟨a, b⟩; unfold d7Norm; dsimp only
    constructor
    · intro h
      have h4 : (2 * a + b) ^ 2 + 7 * b ^ 2 = 4 := by linarith
      have hb : b = 0 := by nlinarith [sq_nonneg (2 * a + b), sq_nonneg b]
      subst hb
      have hfac : (a - 1) * (a + 1) = 0 := by linarith
      rcases mul_eq_zero.mp hfac with h1 | h2
      · left; exact Prod.ext (by linarith) rfl
      · right; exact Prod.ext (by linarith) rfl
    · rintro (h | h) <;> (rcases Prod.mk.inj h with ⟨rfl, rfl⟩; ring)
  · have hmain : ∀ n : ℕ, ∀ α β : ℤ × ℤ, (d7Norm β).toNat = n →
        ∃ d u v : ℤ × ℤ, d7Dvd d α ∧ d7Dvd d β ∧ d7Add (d7Mul u α) (d7Mul v β) = d := by
      intro n; refine Nat.strongRecOn n ?_
      intro n ih α β hβn
      by_cases hβ0 : β = (0, 0)
      · subst hβ0
        refine ⟨α, (1, 0), (0, 0), ⟨(1, 0), ?_⟩, ⟨(0, 0), ?_⟩, ?_⟩
        · unfold d7Mul; apply Prod.ext <;> ring
        · unfold d7Mul; apply Prod.ext <;> ring
        · unfold d7Add d7Mul; apply Prod.ext <;> ring
      · rcases d7Euclid α β hβ0 with ⟨q, r, hα_eq, hr_le⟩
        have hβ_pos : 0 < d7Norm β := by
          have hge := d7Norm_nonneg β
          have hne : d7Norm β ≠ 0 := fun h0 => hβ0 ((d7Norm_eq_zero_iff β).mp h0)
          omega
        have hr_nn := d7Norm_nonneg r
        have hr_lt : d7Norm r < d7Norm β := by omega
        rcases ih (d7Norm r).toNat (by omega) β r rfl with ⟨d, u1, v1, hdβ, hdr, hbez⟩
        have hdα : d7Dvd d α := by
          rw [hα_eq]; rcases hdβ with ⟨k1, hk1⟩; rcases hdr with ⟨k2, hk2⟩
          refine ⟨d7Add (d7Mul q k1) k2, ?_⟩
          rw [hk1, hk2]; unfold d7Add d7Mul; apply Prod.ext <;> ring
        refine ⟨d, v1, d7Sub u1 (d7Mul v1 q), hdα, hdβ, ?_⟩
        rw [← hbez, hα_eq]; unfold d7Add d7Sub d7Mul; apply Prod.ext <;> ring
    intro α β
    rcases hmain (d7Norm β).toNat α β rfl with ⟨d, u, v, hdα, hdβ, hbez⟩
    refine ⟨d, u, v, hdα, hdβ, hbez, ?_⟩
    intro c hcα hcβ; rw [← hbez]; exact d7Dvd_linear hcα hcβ u v

end B52E_1
