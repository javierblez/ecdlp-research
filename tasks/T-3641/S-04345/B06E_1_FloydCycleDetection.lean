import Mathlib.Logic.Function.Iterate
import Mathlib.Tactic.Linarith

namespace B06E_1

/-- Once an orbit closes `f^[tail + per] x = f^[tail] x`, it is periodic for all `n ≥ tail`. -/
theorem iterate_periodic_ge {α : Type*} (f : α → α) (x : α) (tail per : ℕ)
    (hcyc : f^[tail + per] x = f^[tail] x) :
    ∀ n, tail ≤ n → f^[n + per] x = f^[n] x := by
  intro n hn
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  have h1 : tail + d + per = d + (tail + per) := by omega
  have h2 : tail + d = d + tail := by omega
  rw [h1, Function.iterate_add_apply, hcyc, ← Function.iterate_add_apply, ← h2]

/-- Multi-period invariance: `f^[n + k * per] x = f^[n] x` for all `n ≥ tail` and `k : ℕ`. -/
theorem iterate_periodic_mul {α : Type*} (f : α → α) (x : α) (tail per : ℕ)
    (hcyc : f^[tail + per] x = f^[tail] x) (n : ℕ) (hn : tail ≤ n) :
    ∀ k : ℕ, f^[n + k * per] x = f^[n] x
  | 0 => by simp
  | k + 1 => by
    have hstep : n + (k + 1) * per = (n + k * per) + per := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
    rw [hstep, iterate_periodic_ge f x tail per hcyc (n + k * per) (by omega),
        iterate_periodic_mul f x tail per hcyc n hn k]

/-- Floyd's tortoise-and-hare cycle detection theorem: if `f^[tail + per] x = f^[tail] x` with
    `per > 0`, then there exists a positive step `m ≤ tail + per` such that `f^[2*m] x = f^[m] x`. -/
theorem floyd_cycle_detection {α : Type*} (f : α → α) (x : α) (tail per : ℕ)
    (hper : 0 < per) (hcyc : f^[tail + per] x = f^[tail] x) :
    ∃ m : ℕ, 0 < m ∧ m ≤ tail + per ∧ f^[2 * m] x = f^[m] x := by
  let k := tail / per + 1
  let m := k * per
  refine ⟨m, ?_, ?_, ?_⟩
  · exact Nat.mul_pos (Nat.succ_pos _) hper
  · have hmod := Nat.div_add_mod tail per
    have hmul : k * per = (tail / per) * per + per := by
      dsimp only [k]; rw [Nat.add_mul, Nat.one_mul]
    have hle : (tail / per) * per ≤ tail := by
      rw [Nat.mul_comm]; exact Nat.mul_div_le tail per
    omega
  · have hm_ge : tail ≤ m := by
      have h1 := Nat.div_add_mod tail per
      have h2 := Nat.mod_lt tail hper
      have h3 : m = per * (tail / per) + per := by
        dsimp only [m, k]; rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
      omega
    have h2m : 2 * m = m + k * per := by
      dsimp only [m]; omega
    rw [h2m]
    exact iterate_periodic_mul f x tail per hcyc m hm_ge k

end B06E_1
