import Mathlib.Tactic

/-!
# Teichmüller `p`-adic Lifting & Lifting-the-Exponent Laws (D-05/D-06)

Original Lean 4 + Mathlib formalization of the exact `p`-adic precision-boost
theorem powering Teichmüller lifts `τ(a) = lim_{k→∞} a^{p^k}` (used in Satoh's
`p`-adic canonical-lift point counting and Witt vectors, `T-0001`):

1. `teich_lte_step`: for ANY prime `p`, integer `a`, and `k ≥ 1`,
   **`p ^ k ∣ (a - 1) ⇒ p ^ (k + 1) ∣ (a ^ p - 1)`**!
   (Exact elementary binomial-theorem proof: write `a = 1 + m*p^k`, every
   binomial term for `j = 1..p` is divisible by `p^{k+1}`!)
2. `teich_lte_iter`: by induction on `t`, **`p ^ k ∣ (a - 1) ⇒ p ^ (k + t) ∣ (a ^ (p^t) - 1)`**!
3. `teich_fermat_lift`: for ANY prime `p` and `a` with `¬ p ∣ a`,
   **`p ^ (k + 1) ∣ ((a ^ (p ^ k)) ^ (p - 1) - 1)`** identically for ALL `k : ℕ`!
   (Exact proof that the Teichmüller sequence `a^{p^k}` converges to a
   `(p - 1)`-st root of unity in `ℤ_p`!)
4. `teich_cauchy_step`: **`p ^ (k + 1) ∣ (a ^ (p ^ (k + 1)) - a ^ (p ^ k))`**!
   (Exact proof that `{a^{p^k}}` is strictly `p`-adically Cauchy!)
5. `teich_mul_hom`: `(a * b) ^ (p ^ k) = a ^ (p ^ k) * b ^ (p ^ k)` (strict
   multiplicativity of the Teichmüller lift!).
6. `teich_residue_preserved`: `p ∣ (a ^ (p ^ k) - a)` for ALL `k : ℕ`
   (the lift reduces back to `a` modulo `p`!).
-/

namespace TeichmullerLift

/-- **1. Lifting-the-Exponent core step**: `p` prime, `k ≥ 1`, `p^k ∣ (a - 1) ⇒ p^(k+1) ∣ (a^p - 1)`. -/
theorem teich_lte_step {p k : ℕ} (hp : Nat.Prime p) (hk : 1 ≤ k) {a : ℤ}
    (hdvd : (p : ℤ) ^ k ∣ (a - 1)) :
    (p : ℤ) ^ (k + 1) ∣ (a ^ p - 1) := by
  have hp_pos : p ≠ 0 := hp.ne_zero
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hp_pos
  rcases hdvd with ⟨m, hm⟩
  have ha : a = 1 + m * ((q + 1 : ℕ) : ℤ) ^ k := by linarith
  rw [ha, add_comm 1, add_pow, Finset.sum_range_succ']
  simp only [pow_zero, one_pow, one_mul, mul_one, Nat.choose_zero_right, Nat.cast_one]
  rw [add_sub_cancel_right]
  apply Finset.dvd_sum
  intro j hj
  by_cases hj1 : j = 0
  · subst hj1
    simp only [zero_add, pow_one, Nat.choose_one_right]
    exact ⟨m, by rw [pow_succ]; ring⟩
  · have hge2 : 2 ≤ j + 1 := by omega
    have hpow_dvd : ((q + 1 : ℕ) : ℤ) ^ (k + 1) ∣ (((q + 1 : ℕ) : ℤ) ^ k) ^ (j + 1) := by
      rw [← pow_mul]
      exact pow_dvd_pow ((q + 1 : ℕ) : ℤ) (by nlinarith)
    have hterm_dvd : ((q + 1 : ℕ) : ℤ) ^ (k + 1) ∣ (m * ((q + 1 : ℕ) : ℤ) ^ k) ^ (j + 1) := by
      rw [mul_pow]; exact dvd_mul_of_dvd_right hpow_dvd _
    exact dvd_mul_of_dvd_left hterm_dvd _

/-- **2. Iterated LTE precision boost**: `p^k ∣ (a - 1) ⇒ p^(k + t) ∣ (a^(p^t) - 1)`. -/
theorem teich_lte_iter {p k : ℕ} (hp : Nat.Prime p) (hk : 1 ≤ k) {a : ℤ}
    (hdvd : (p : ℤ) ^ k ∣ (a - 1)) :
    ∀ t : ℕ, (p : ℤ) ^ (k + t) ∣ (a ^ (p ^ t) - 1)
  | 0 => by simpa using hdvd
  | t + 1 => by
    have ih := teich_lte_iter hp hk hdvd t
    have hstep := teich_lte_step hp (by omega : 1 ≤ k + t) ih
    rw [show k + (t + 1) = k + t + 1 by omega,
        show p ^ (t + 1) = p ^ t * p from pow_succ p t, pow_mul]
    exact hstep

/-- **3. Exact root-of-unity lift**: `p ∤ a ⇒ p^(k+1) ∣ ((a^(p^k))^(p-1) - 1)` for ALL `k : ℕ`. -/
theorem teich_fermat_lift {p : ℕ} [Fact p.Prime] {a : ℤ} (hndvd : ¬ (p : ℤ) ∣ a) (k : ℕ) :
    (p : ℤ) ^ (k + 1) ∣ ((a ^ (p ^ k)) ^ (p - 1) - 1) := by
  have hp : p.Prime := Fact.out
  have hbase : (p : ℤ) ^ 1 ∣ (a ^ (p - 1) - 1) := by
    rw [pow_one]
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp
    have hne : (a : ZMod p) ≠ 0 := fun h0 =>
      hndvd ((ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp h0)
    push_cast
    rw [ZMod.pow_card_sub_one_eq_one hne, sub_self]
  have h := teich_lte_iter hp (le_refl 1) hbase k
  rw [show 1 + k = k + 1 by omega, ← pow_mul, mul_comm (p - 1) (p ^ k), pow_mul] at h
  exact h

/-- **4. Exact `p`-adic Cauchy convergence**: `p^(k+1) ∣ (a^(p^(k+1)) - a^(p^k))`! -/
theorem teich_cauchy_step {p : ℕ} [Fact p.Prime] (a : ℤ) (k : ℕ) :
    (p : ℤ) ^ (k + 1) ∣ (a ^ (p ^ (k + 1)) - a ^ (p ^ k)) := by
  by_cases hpa : (p : ℤ) ∣ a
  · have h1 : (p : ℤ) ^ (k + 1) ∣ a ^ (p ^ k) := by
      have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
      have hge : k + 1 ≤ p ^ k := by
        induction k with
        | zero => simp
        | succ n ihn =>
          rw [pow_succ]; nlinarith
      exact dvd_trans (pow_dvd_pow (p : ℤ) hge) (pow_dvd_pow_of_dvd hpa _)
    have h2 : (p : ℤ) ^ (k + 1) ∣ a ^ (p ^ (k + 1)) := by
      rw [show p ^ (k + 1) = p ^ k * p from pow_succ p k, pow_mul]
      exact dvd_trans h1 (dvd_pow_self _ (Fact.out : p.Prime).ne_zero)
    exact dvd_sub h2 h1
  · have hferm := teich_fermat_lift hpa k
    have hfac : a ^ (p ^ (k + 1)) - a ^ (p ^ k) =
        a ^ (p ^ k) * ((a ^ (p ^ k)) ^ (p - 1) - 1) := by
      have hp1 : 1 ≤ p := (Fact.out : p.Prime).pos
      calc a ^ (p ^ (k + 1)) - a ^ (p ^ k)
          = a ^ (p ^ k * p) - a ^ (p ^ k) := by rw [pow_succ]
        _ = (a ^ (p ^ k)) ^ p - a ^ (p ^ k) := by rw [pow_mul]
        _ = (a ^ (p ^ k)) ^ (1 + (p - 1)) - a ^ (p ^ k) := by congr 2; omega
        _ = a ^ (p ^ k) * (a ^ (p ^ k)) ^ (p - 1) - a ^ (p ^ k) := by rw [pow_add, pow_one]
        _ = a ^ (p ^ k) * ((a ^ (p ^ k)) ^ (p - 1) - 1) := by ring
    rw [hfac]
    exact dvd_mul_of_dvd_right hferm _

/-- **5. Strict multiplicativity** of every finite Teichmüller approximation. -/
theorem teich_mul_hom (p k : ℕ) (a b : ℤ) :
    (a * b) ^ (p ^ k) = a ^ (p ^ k) * b ^ (p ^ k) :=
  mul_pow a b (p ^ k)

/-- **6. Exact residue preservation mod `p`**: `p ∣ (a^(p^k) - a)` for ALL `k : ℕ`. -/
theorem teich_residue_preserved {p : ℕ} [Fact p.Prime] (a : ℤ) :
    ∀ k : ℕ, (p : ℤ) ∣ (a ^ (p ^ k) - a)
  | 0 => by simp
  | k + 1 => by
    have ih := @teich_residue_preserved p _ a k
    have h1 : (p : ℤ) ∣ (p : ℤ) ^ (k + 1) := ⟨(p : ℤ) ^ k, by rw [pow_succ']⟩
    have hstep := dvd_trans h1 (teich_cauchy_step a k)
    rw [show a ^ (p ^ (k + 1)) - a =
        (a ^ (p ^ (k + 1)) - a ^ (p ^ k)) + (a ^ (p ^ k) - a) by ring]
    exact dvd_add hstep ih

end TeichmullerLift
