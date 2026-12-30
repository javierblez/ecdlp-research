import Mathlib

/-!
# T-10308 — H1 mod-p congruence and G6 canonical wraparound

Zero-sorry Lean 4 + Mathlib formalization of:

1. `limb_fold_modEq`: the exact `Int.ModEq` form over `ℤ`, i.e.
   `Int.ModEq p (L + H * 2^k) (L + c * H)`, for `p = 2^k - c`,
   `0 < c`, `0 < p`, and integer limbs `L H`.
2. `g6_orbit_sum`: for a prime `p` and a nonzero `x`, the canonical
   representatives `x % p`, `(β*x) % p`, `(β^2*x) % p` of the G6 orbit sum
   `x + β*x + β^2*x` to either `p` or `2p`, whenever `β^2 + β + 1 ≡ 0 (mod p)`.

The `Int.ModEq` statement is the exact form requested by the task.  The
proof of `limb_fold_modEq` uses the integer identity
`(L + H*2^k) - (L + c*H) = H*p` and the standard facts that adding a multiple
of `p` does not change a residue and that `(H*p) % p = 0`.
-/

namespace ECDLP.T10308

/-- **H1 (exact `Int.ModEq` form).** For `p = 2^k - c`, `c > 0`, `p > 0`,
and integer limbs `L H`, the folded integer is congruent to the folded
representative modulo `p`. -/
theorem limb_fold_modEq {k c p : ℕ} (hc : 0 < c) (hp : 0 < p)
    (hp_def : p = 2 ^ k - c) (L H : ℤ) :
    Int.ModEq (p : ℤ) (L + H * (2 : ℤ) ^ k) (L + c * H) := by
  have hc_lt : c < 2 ^ k := by
    have : 0 < 2 ^ k - c := by
      rw [← hp_def]
      exact hp
    exact Nat.sub_pos_iff_lt.mp this
  have hc_le : c ≤ 2 ^ k := le_of_lt hc_lt
  have h2k : (2 : ℤ) ^ k = (p : ℤ) + (c : ℤ) := by
    have hcast : ((2 ^ k - c : ℕ) : ℤ) = (2 : ℤ) ^ k - (c : ℤ) :=
      Int.ofNat_sub hc_le
    rw [← hp_def] at hcast
    omega
  have hdiff : (L + H * (2 : ℤ) ^ k) - (L + c * H) = H * (p : ℤ) := by
    rw [h2k]
    ring
  have ha : L + H * (2 : ℤ) ^ k = (L + c * H) + H * (p : ℤ) := by
    rw [← hdiff]
    ring
  change (L + H * (2 : ℤ) ^ k) % (p : ℤ) = (L + c * H) % (p : ℤ)
  rw [ha]
  exact Int.add_mul_emod_self_right _ _ _

/-- **G6 canonical-representative wraparound.** For prime `p`, a nonzero
`x`, and a primitive cube root `β` (`β^2 + β + 1 ≡ 0 (mod p)`), the sum of
the three canonical representatives of the G6 orbit of `x` is either `p` or
`2p`. -/
theorem g6_orbit_sum {p : ℕ} (hp : p.Prime) {β x : ℕ}
    (hβ : (β * β + β + 1) % p = 0)
    (hβne : β % p ≠ 1)
    (hx : x % p ≠ 0) :
    (x % p) + (β * x) % p + (β * β * x) % p = p ∨
    (x % p) + (β * x) % p + (β * β * x) % p = 2 * p := by
  have h₁ : 0 < p := Nat.Prime.pos hp

  have h₂ : ((x % p) + (β * x) % p + (β * β * x) % p) % p = 0 := by
    have h₃ : ((x % p) + (β * x) % p + (β * β * x) % p) % p =
        (x + β * x + β * β * x) % p := by
      calc
        ((x % p) + (β * x) % p + (β * β * x) % p) % p
          = (((x % p) + (β * x) % p) % p + (β * β * x) % p) % p := by
            rw [← Nat.add_mod]
            <;> simp [Nat.mod_mod]
        _ = ((x + β * x) % p + (β * β * x) % p) % p := by
          simp [Nat.add_mod]
        _ = (x + β * x + β * β * x) % p := by
          simp [Nat.add_mod]

    have h₄ : (x + β * x + β * β * x) % p = 0 := by
      have h₅ : (x * (β * β + β + 1)) % p = 0 := by
        calc
          (x * (β * β + β + 1)) % p = (x % p * ((β * β + β + 1) % p)) % p := by
            simp [Nat.mul_mod]
          _ = (x % p * 0) % p := by rw [hβ]
          _ = 0 := by simp
      have h₆ : x + β * x + β * β * x = x * (1 + β + β * β) := by ring_nf
      have h₇ : x * (1 + β + β * β) = x * (β * β + β + 1) := by ring_nf
      calc
        (x + β * x + β * β * x) % p = (x * (1 + β + β * β)) % p := by rw [h₆]
        _ = (x * (β * β + β + 1)) % p := by rw [h₇]
        _ = 0 := h₅

    calc
      ((x % p) + (β * x) % p + (β * β * x) % p) % p =
          (x + β * x + β * β * x) % p := h₃
      _ = 0 := h₄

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

  have h₉ : p ∣ (x % p) + (β * x) % p + (β * β * x) % p := by
    have h₁₀ : ((x % p) + (β * x) % p + (β * β * x) % p) % p = 0 := h₂
    exact Nat.dvd_of_mod_eq_zero h₁₀

  have h₁₀ : (x % p) + (β * x) % p + (β * β * x) % p = p ∨
      (x % p) + (β * x) % p + (β * β * x) % p = 2 * p := by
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
    have h₁₇ : n = 1 ∨ n = 2 := by omega
    cases h₁₇ with
    | inl h₁₇ =>
      have h₁₈ : (x % p) + (β * x) % p + (β * β * x) % p = p := by
        calc
          (x % p) + (β * x) % p + (β * β * x) % p = p * n := h₁₂
          _ = p * 1 := by rw [h₁₇]
          _ = p := by ring_nf
      exact Or.inl h₁₈
    | inr h₁₇ =>
      have h₁₈ : (x % p) + (β * x) % p + (β * β * x) % p = 2 * p := by
        calc
          (x % p) + (β * x) % p + (β * β * x) % p = p * n := h₁₂
          _ = p * 2 := by rw [h₁₇]
          _ = 2 * p := by ring_nf
      exact Or.inr h₁₈

  exact h₁₀

end ECDLP.T10308
