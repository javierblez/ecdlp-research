import Mathlib
import Mathlib.Tactic

open Nat

/- ECDLP T-10308: Zero-sorry Lean 4 formalization of:
  (1) Limb-fold Int.ModEq: for p = 2^k - c (c > 0, p > 0),
      (L + H * 2^k) % p = (L + c * H) % p.
  (2) G6 orbit canonical-representative wraparound: for prime p with a
      primitive cube root beta (beta^2 + beta + 1 = 0 mod p, beta != 1 mod p),
      and x != 0 mod p, x0=x%p, x1=(beta*x)%p, x2=(beta^2*x)%p satisfy x0+x1+x2 in {p, 2p}.
-/

lemma mod_add_three {a b c m : ℕ} (hm : 0 < m) :
    (a % m + b % m + c % m) % m = (a + b + c) % m := by
  calc
    (a % m + b % m + c % m) % m = (a % m + (b % m + c % m)) % m := by ring_nf
    _ = (a % m + ((b % m + c % m) % m)) % m := by simp [Nat.add_mod]
    _ = (a % m + (b + c) % m) % m := by
      have h : ((b % m + c % m) % m) = (b + c) % m := by simp [Nat.add_mod]
      rw [h]
    _ = (a + (b + c)) % m := by simp [Nat.add_mod]
    _ = (a + b + c) % m := by ring_nf

theorem limb_fold {k c L H p : ℕ} (hc : 0 < c) (hp : 0 < p) (hp_def : p = 2^k - c) :
    (L + H * 2^k) % p = (L + c * H) % p := by
  -- Since p = 2^k - c > 0, we have c < 2^k, hence c ≤ 2^k
  have h₁ : c ≤ 2^k := by
    by_contra h
    have h₂ : 2^k < c := by omega
    have h₃ : 2^k ≤ c := by omega
    -- 2^k ≤ c → 2^k - c = 0 → p = 0 → contradiction
    have h₄ : 2^k - c = 0 := by
      rw [Nat.sub_eq_zero_iff_le]
      <;> assumption
    have h₅ : p = 0 := by
      rw [hp_def]
      exact h₄
    linarith
  
  -- 2^k = p + c
  have h₂ : 2^k = p + c := by
    have h₃ : 2^k - c = p := by linarith
    have h₄ : 2^k - c + c = 2^k := by
      have h₅ : c ≤ 2^k := h₁
      have h₆ : 2^k - c + c = 2^k := by
        rw [Nat.sub_add_cancel h₅]
        <;> ring_nf
      exact h₆
    have h₅ : p + c = 2^k := by
      calc
        p + c = (2^k - c) + c := by rw [h₃]
        _ = 2^k := by rw [h₄]
    linarith
  
  calc
    (L + H * 2^k) % p = (L + H * (p + c)) % p := by rw [h₂]
    _ = (L + H * p + H * c) % p := by ring_nf
    _ = (L + c * H) % p := by
      calc
        (L + H * p + H * c) % p = ((L + c * H) + H * p) % p := by ring_nf
        _ = ((L + c * H) % p + (H * p) % p) % p := by simp [Nat.add_mod]
        _ = ((L + c * H) % p + 0) % p := by
          have h₃ : (H * p) % p = 0 := by simp [Nat.mul_mod, Nat.mod_mod]
          rw [h₃]
        _ = (L + c * H) % p := by simp [Nat.add_mod]

theorem g6_orbit_sum {p : ℕ} (hp : p.Prime) {β x : ℕ}
    (hβ : (β * β + β + 1) % p = 0)
    (hβne : β % p ≠ 1)
    (hx : x % p ≠ 0) :
    (x % p) + (β * x) % p + (β * β * x) % p = p ∨
    (x % p) + (β * x) % p + (β * β * x) % p = 2 * p := by
  have h₁ : 0 < p := Nat.Prime.pos hp
  
  -- Step 1: Show S = x0+x1+x2 satisfies S % p = 0.
  have h₂ : ((x % p) + (β * x) % p + (β * β * x) % p) % p = 0 := by
    have h₃ : ((x % p) + (β * x) % p + (β * β * x) % p) % p = (x + β * x + β * β * x) % p := by
      calc
        ((x % p) + (β * x) % p + (β * β * x) % p) % p
          = (((x % p) + (β * x) % p) % p + (β * β * x) % p) % p := by
            -- (u + v) % p = (u % p + v % p) % p  with u = (x % p + β * x % p), v = β * β * x % p
            rw [← Nat.add_mod]
            <;> simp [Nat.mod_mod]
          _ = ((x + β * x) % p + (β * β * x) % p) % p := by
            simp [Nat.add_mod]
          _ = (x + β * x + β * β * x) % p := by
            simp [Nat.add_mod]
    
    -- p ∣ (β²+β+1), so p ∣ x·(β²+β+1) = x + β·x + β²·x
    have h₄ : (x + β * x + β * β * x) % p = 0 := by
      have h₅ : (x * (β * β + β + 1)) % p = 0 := by
        calc
          (x * (β * β + β + 1)) % p = (x % p * ((β * β + β + 1) % p)) % p := by simp [Nat.mul_mod]
          _ = (x % p * 0) % p := by rw [hβ]
          _ = 0 := by simp
      have h₆ : x + β * x + β * β * x = x * (1 + β + β * β) := by ring_nf
      have h₇ : x * (1 + β + β * β) = x * (β * β + β + 1) := by ring_nf
      calc
        (x + β * x + β * β * x) % p = (x * (1 + β + β * β)) % p := by rw [h₆]
        _ = (x * (β * β + β + 1)) % p := by rw [h₇]
        _ = 0 := h₅
    
    calc
      ((x % p) + (β * x) % p + (β * β * x) % p) % p = (x + β * x + β * β * x) % p := h₃
      _ = 0 := h₄
  
  -- Step 2: Bounds. Each canonical rep is < p, and x0 = x % p ≥ 1.
  have h₃ : 1 ≤ (x % p) := by
    have h₄ : x % p ≠ 0 := hx
    have h₅ : x % p > 0 := by
      by_contra h
      have h₆ : x % p = 0 := by omega
      contradiction
    omega
  
  have h₄ : (β * x) % p < p := Nat.mod_lt (β * x) h₁
  have h₅ : (β * β * x) % p < p := Nat.mod_lt (β * β * x) h₁
  have h₆ : x % p < p := Nat.mod_lt x h₁
  
  have h₇ : (x % p) + (β * x) % p + (β * β * x) % p ≤ 3 * (p - 1) := by
    have h₇₁ : x % p ≤ p - 1 := by omega
    have h₇₂ : (β * x) % p ≤ p - 1 := by omega
    have h₇₃ : (β * β * x) % p ≤ p - 1 := by omega
    omega
  
  have h₈ : (x % p) + (β * x) % p + (β * β * x) % p < 3 * p := by omega
  
  -- Step 3: p ∣ sum, 0 < sum < 3p → sum ∈ {p, 2p}
  have h₉ : p ∣ (x % p) + (β * x) % p + (β * β * x) % p := by
    have h₁₀ : ((x % p) + (β * x) % p + (β * β * x) % p) % p = 0 := h₂
    exact Nat.dvd_of_mod_eq_zero h₁₀
  
  have h₁₀ : (x % p) + (β * x) % p + (β * β * x) % p = p ∨ (x % p) + (β * x) % p + (β * β * x) % p = 2 * p := by
    have h₁₁ : 0 < (x % p) + (β * x) % p + (β * β * x) % p := by
      omega
    obtain ⟨n, hn⟩ := h₉
    have h₁₂ : (x % p) + (β * x) % p + (β * β * x) % p = p * n := by linarith
    have h₁₃ : p * n < 3 * p := by
      calc
        p * n = (x % p) + (β * x) % p + (β * β * x) % p := by linarith
        _ < 3 * p := h₈
    have h₁₄ : 0 < p * n := by
      calc
        0 < (x % p) + (β * x) % p + (β * β * x) % p := h₁₁
        _ = p * n := by linarith
    have h₁₅ : 0 < n := by
      by_contra h
      have h₁₆ : n = 0 := by omega
      rw [h₁₆] at h₁₄
      linarith
    have h₁₆ : n < 3 := by
      by_contra h
      have h₁₇ : n ≥ 3 := by omega
      have h₁₈ : 3 * p ≤ p * n := by
        calc
          3 * p = p * 3 := by ring
          _ ≤ p * n := Nat.mul_le_mul_left p (by omega)
      have h₁₉ : p * n < 3 * p := h₁₃
      omega
    -- n < 3 and 0 < n, so n = 1 or n = 2
    have h₁₇ : n = 1 ∨ n = 2 := by omega
    cases h₁₇ with
    | inl h₁₇ =>
      -- n = 1, so sum = p
      have h₁₈ : (x % p) + (β * x) % p + (β * β * x) % p = p := by
        calc
          (x % p) + (β * x) % p + (β * β * x) % p = p * n := h₁₂
          _ = p * 1 := by rw [h₁₇]
          _ = p := by ring_nf
      exact Or.inl h₁₈
    | inr h₁₇ =>
      -- n = 2, so sum = 2p
      have h₁₈ : (x % p) + (β * x) % p + (β * β * x) % p = 2 * p := by
        calc
          (x % p) + (β * x) % p + (β * β * x) % p = p * n := h₁₂
          _ = p * 2 := by rw [h₁₇]
          _ = 2 * p := by ring_nf
      exact Or.inr h₁₈
  
  exact h₁₀
