import Mathlib.Logic.Function.Iterate

namespace B20G_2

/-- Ultimate periodicity of a rho-shaped orbit: if `f^[μ + λ] x0 = f^[μ] x0`, then for ALL `k ≥ μ`
    and ALL `m : ℕ`, `f^[k + m * λ] x0 = f^[k] x0`. -/
theorem rho_orbit_periodic {α : Type*} (f : α → α) (x0 : α) (μ lam : ℕ)
    (hcyc : f^[μ + lam] x0 = f^[μ] x0) :
    ∀ (k m : ℕ), μ ≤ k → f^[k + m * lam] x0 = f^[k] x0 := by
  have h1 : ∀ k : ℕ, μ ≤ k → f^[k + lam] x0 = f^[k] x0 := by
    intro k hk
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    have hadd1 : μ + d + lam = d + (μ + lam) := by omega
    have hadd2 : μ + d = d + μ := by omega
    calc f^[μ + d + lam] x0 = f^[d + (μ + lam)] x0 := by rw [hadd1]
      _ = f^[d] (f^[μ + lam] x0) := Function.iterate_add_apply f d (μ + lam) x0
      _ = f^[d] (f^[μ] x0) := by rw [hcyc]
      _ = f^[d + μ] x0 := (Function.iterate_add_apply f d μ x0).symm
      _ = f^[μ + d] x0 := by rw [hadd2]
  intro k m hk
  induction m with
  | zero => simp
  | succ j ih =>
      have heq : k + (j + 1) * lam = (k + j * lam) + lam := by
        rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
      rw [heq, h1 (k + j * lam) (Nat.le_trans hk (Nat.le_add_right k _)), ih]

/-- Floyd's Tortoise-and-Hare `O(1)`-memory Pollard-rho cycle detection theorem:
    if `f^[μ + λ] x0 = f^[μ] x0` with `λ > 0`, then:
    1. Every multiple `t ≥ μ` of `λ` satisfies `f^[2 * t] x0 = f^[t] x0`.
    2. Explicitly, `t = (μ / lam + 1) * lam` satisfies
       `0 < t`, `μ ≤ t`, `t ≤ μ + lam`, and `f^[2 * t] x0 = f^[t] x0`! -/
theorem floyd_tortoise_hare_detection {α : Type*} (f : α → α) (x0 : α) (μ lam : ℕ)
    (hlam : 0 < lam) (hcyc : f^[μ + lam] x0 = f^[μ] x0) :
    (∀ t : ℕ, μ ≤ t → lam ∣ t → f^[2 * t] x0 = f^[t] x0) ∧
    (∃ t : ℕ, 0 < t ∧ μ ≤ t ∧ t ≤ μ + lam ∧ f^[2 * t] x0 = f^[t] x0) := by
  have hfloyd : ∀ t : ℕ, μ ≤ t → lam ∣ t → f^[2 * t] x0 = f^[t] x0 := by
    intro t ht hdvd
    rcases hdvd with ⟨m, hm⟩
    subst hm
    have h2t : 2 * (lam * m) = lam * m + m * lam := by
      rw [Nat.two_mul, Nat.mul_comm m lam]
    rw [h2t]
    exact rho_orbit_periodic f x0 μ lam hcyc (lam * m) m ht
  refine ⟨hfloyd, ?_⟩
  let q := μ / lam + 1
  have hlt : μ % lam < lam := Nat.mod_lt μ hlam
  have hdiv : lam * (μ / lam) + μ % lam = μ := Nat.div_add_mod μ lam
  have hmul : lam * q = lam * (μ / lam) + lam := Nat.mul_succ lam (μ / lam)
  refine ⟨lam * q, Nat.mul_pos hlam (Nat.succ_pos _), by omega, by omega, hfloyd (lam * q) (by omega) ⟨q, rfl⟩⟩

end B20G_2
