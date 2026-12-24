import Mathlib

/-!
# T-8032 (Tonelli-Shanks.2): Lean 4 Formalization of Tonelli–Shanks Loop Invariants,
# Strict 2-Order Descent, `p ≡ 5 (mod 8)` Shortcut, and Exact 2-Adicity of
# Pallas, Vesta, BLS12-381 `r`, and Curve25519

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, or syntax extensions) proving:

1. `tonelli_shanks_init_invariant`: for odd `Q` (`Q = 2 * k + 1`), setting
   `r₀ = a ^ (k + 1)` and `t₀ = a ^ Q` satisfies `r₀ ^ 2 = a * t₀` in any `CommMonoid`.
2. `tonelli_shanks_step_invariant`: in any `CommRing R`, given the Tonelli–Shanks
   state `(r, c, t, M)` with `r ^ 2 = a * t`, `c ^ (2 ^ (M - 1)) = -1`,
   `t ^ (2 ^ (i - 1)) = -1` (where `0 < i < M`), setting `b = c ^ (2 ^ (M - i - 1))`,
   `r' = r * b`, `c' = b ^ 2`, `t' = t * b ^ 2` preserves:
   - `(r') ^ 2 = a * t'` (exact square-root loop invariant),
   - `(c') ^ (2 ^ (i - 1)) = -1` (primitive `2^i`-th root invariant),
   - `(t') ^ (2 ^ (i - 1)) = 1` (strict 2-order descent from `2^i` to dividing `2^(i - 1)`).
3. `tonelli_shanks_termination_sqrt`: when `t = 1` and `r ^ 2 = a * t`, `r ^ 2 = a`.
4. `tonelli_shanks_nqr_criterion`: for odd prime `p` (`p = 2 * h + 1`), if
   `a ^ h = -1` in `ZMod p`, then `¬ IsSquare a`.
5. `p5mod8_sqrt_shortcut`: for prime `p = 8 * k + 5`, `IsSquare a` (`a : ZMod p`),
   and `i₄ : ZMod p` with `i₄ ^ 2 = -1`, letting `r₀ = a ^ (k + 1)` gives either
   `r₀ ^ 2 = a` or `(r₀ * i₄) ^ 2 = a` (the exact Curve25519 single-exponentiation shortcut).
6. `named_primes_2adicity`: exact `v₂(p - 1) = 32` for Pallas `p`, Vesta `p`, and
   BLS12-381 scalar field `r`, and `p % 8 = 5`, `v₂(p - 1) = 2` for Curve25519 `2^255 - 19`.
-/

namespace TonelliShanks

section LoopInvariants

/-- **Tonelli–Shanks initialization invariant**: for odd `Q = 2 * k + 1`,
`r₀ = a ^ (k + 1)` and `t₀ = a ^ Q` satisfy `r₀ ^ 2 = a * t₀`. -/
theorem tonelli_shanks_init_invariant {R : Type*} [CommMonoid R] (a : R) (k : ℕ) :
    (a ^ (k + 1)) ^ 2 = a * a ^ (2 * k + 1) := by
  calc
    (a ^ (k + 1)) ^ 2 = a ^ ((k + 1) * 2) := by rw [← pow_mul]
    _ = a ^ ((2 * k + 1) + 1) := by ring_nf
    _ = a ^ (2 * k + 1) * a := by rw [pow_succ]
    _ = a * a ^ (2 * k + 1) := mul_comm _ _

/-- **Tonelli–Shanks step invariant and strict 2-order descent**:
updating `b = c ^ (2 ^ (M - i - 1))`, `r' = r * b`, `c' = b ^ 2`, `t' = t * b ^ 2`
preserves `(r')^2 = a * t'`, updates `c'` to satisfy `(c')^(2^(i-1)) = -1`,
and strictly drops the 2-order of `t'` so `(t')^(2^(i-1)) = 1`. -/
theorem tonelli_shanks_step_invariant {R : Type*} [CommRing R]
    (a r c t : R) (M i : ℕ) (hi0 : 0 < i) (hiM : i < M)
    (hinv : r ^ 2 = a * t)
    (hc : c ^ (2 ^ (M - 1)) = -1)
    (ht : t ^ (2 ^ (i - 1)) = -1) :
    let b := c ^ (2 ^ (M - i - 1))
    let r' := r * b
    let c' := b ^ 2
    let t' := t * b ^ 2
    r' ^ 2 = a * t' ∧
    c' ^ (2 ^ (i - 1)) = -1 ∧
    t' ^ (2 ^ (i - 1)) = 1 := by
  intro b r' c' t'
  have hinv' : r' ^ 2 = a * t' := by
    dsimp only [r', t']
    calc
      (r * b) ^ 2 = r ^ 2 * b ^ 2 := by ring
      _ = (a * t) * b ^ 2 := by rw [hinv]
      _ = a * (t * b ^ 2) := by ring
  have hexp : 2 ^ (M - i - 1) * (2 * 2 ^ (i - 1)) = 2 ^ (M - 1) := by
    have h1 : 2 * 2 ^ (i - 1) = 2 ^ i := by
      rw [mul_comm, ← pow_succ, Nat.sub_add_cancel hi0]
    rw [h1, ← pow_add]
    congr 1
    omega
  have hc' : c' ^ (2 ^ (i - 1)) = -1 := by
    dsimp only [c', b]
    calc
      ((c ^ (2 ^ (M - i - 1))) ^ 2) ^ (2 ^ (i - 1))
          = (c ^ (2 ^ (M - i - 1))) ^ (2 * 2 ^ (i - 1)) := by rw [← pow_mul]
      _ = c ^ (2 ^ (M - i - 1) * (2 * 2 ^ (i - 1))) := by rw [← pow_mul]
      _ = c ^ (2 ^ (M - 1)) := by rw [hexp]
      _ = -1 := hc
  have ht' : t' ^ (2 ^ (i - 1)) = 1 := by
    dsimp only [t']
    rw [mul_pow, ht]
    change (-1) * (c' ^ (2 ^ (i - 1))) = 1
    rw [hc']
    ring
  exact ⟨hinv', hc', ht'⟩

/-- **Tonelli–Shanks termination soundness**: once `t = 1`, the invariant
`r ^ 2 = a * t` immediately yields `r ^ 2 = a`. -/
theorem tonelli_shanks_termination_sqrt {R : Type*} [Monoid R] (a r t : R)
    (hinv : r ^ 2 = a * t) (ht : t = 1) :
    r ^ 2 = a := by
  rw [ht, mul_one] at hinv
  exact hinv

/-- **Euler NQR rejection soundness**: over any odd prime field `ZMod p`
(`p = 2 * h + 1`), if `a ^ h = -1` then `a` has no square root in `ZMod p`. -/
theorem tonelli_shanks_nqr_criterion {p h : ℕ} [Fact p.Prime]
    (hp : p = 2 * h + 1) (a : ZMod p) (hnqr : a ^ h = -1) :
    ¬ IsSquare a := by
  rintro ⟨r, hr⟩
  have hr_ne : r ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hr
    have ha0 : a = 0 := hr
    have hh_pos : 0 < h := by
      have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
      omega
    rw [ha0, zero_pow hh_pos.ne'] at hnqr
    exact one_ne_zero (by linear_combination hnqr : (1 : ZMod p) = 0)
  have hflt : r ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hr_ne
  have ha_pow : a ^ h = 1 := by
    have hsq : a = r ^ 2 := by rw [hr, sq]
    rw [hsq, ← pow_mul, show 2 * h = p - 1 by omega]
    exact hflt
  have h2z : (2 : ZMod p) = 0 := by linear_combination hnqr - ha_pow
  have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h2z)
  have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
  have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  omega

end LoopInvariants

section P5Mod8Shortcut

/-- **Curve25519 `p ≡ 5 (mod 8)` single-exponentiation square-root shortcut**:
for prime `p = 8 * k + 5`, any square `a : ZMod p`, and any square root `i₄` of `-1`
(`i₄ ^ 2 = -1`, e.g. `2 ^ (2 * k + 1)`), setting `r₀ = a ^ (k + 1)` yields either
`r₀ ^ 2 = a` or `(r₀ * i₄) ^ 2 = a`. -/
theorem p5mod8_sqrt_shortcut {p k : ℕ} [Fact p.Prime]
    (hp : p = 8 * k + 5) (a i₄ : ZMod p) (hi : i₄ ^ 2 = -1) (hs : IsSquare a) :
    (a ^ (k + 1)) ^ 2 = a ∨ (a ^ (k + 1) * i₄) ^ 2 = a := by
  by_cases ha : a = 0
  · left
    rw [ha, zero_pow (Nat.succ_ne_zero k), zero_pow (by decide : 2 ≠ 0)]
  · rcases hs with ⟨r, hr⟩
    have hr_ne : r ≠ 0 := by
      intro h0; rw [h0, mul_zero] at hr; exact ha hr
    have hflt : r ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hr_ne
    have ha_half : a ^ (4 * k + 2) = 1 := by
      have hsq : a = r ^ 2 := by rw [hr, sq]
      rw [hsq, ← pow_mul, show 2 * (4 * k + 2) = p - 1 by omega]
      exact hflt
    have hsq_eq : (a ^ (2 * k + 1)) ^ 2 = 1 := by
      rw [← pow_mul, show (2 * k + 1) * 2 = 4 * k + 2 by omega]
      exact ha_half
    have hfac : (a ^ (2 * k + 1) - 1) * (a ^ (2 * k + 1) + 1) = 0 := by
      linear_combination hsq_eq
    have hr0_sq : (a ^ (k + 1)) ^ 2 = a ^ (2 * k + 1) * a := by
      calc
        (a ^ (k + 1)) ^ 2 = a ^ ((k + 1) * 2) := by rw [← pow_mul]
        _ = a ^ ((2 * k + 1) + 1) := by ring_nf
        _ = a ^ (2 * k + 1) * a := by rw [pow_succ]
    rcases mul_eq_zero.mp hfac with h1 | h2
    · left
      have hpos : a ^ (2 * k + 1) = 1 := sub_eq_zero.mp h1
      rw [hr0_sq, hpos, one_mul]
    · right
      have hneg : a ^ (2 * k + 1) = -1 := by linear_combination h2
      calc
        (a ^ (k + 1) * i₄) ^ 2 = (a ^ (k + 1)) ^ 2 * i₄ ^ 2 := by ring
        _ = (a ^ (2 * k + 1) * a) * (-1) := by rw [hr0_sq, hi]
        _ = ((-1) * a) * (-1) := by rw [hneg]
        _ = a := by ring

end P5Mod8Shortcut

section NamedPrimes2Adicity

/-- **Exact 2-adicity of the 4 inline cryptographic primes in T-8032**:
- Pallas `p`: `2^32 ∣ (p - 1)` with odd quotient (`s = v₂(p - 1) = 32`);
- Vesta `p`: `2^32 ∣ (p - 1)` with odd quotient (`s = v₂(p - 1) = 32`);
- BLS12-381 scalar field `r`: `2^32 ∣ (r - 1)` with odd quotient (`s = v₂(r - 1) = 32`);
- Curve25519 `p = 2^255 - 19`: `p % 8 = 5`, `2^2 ∣ (p - 1)` with odd quotient (`s = 2`). -/
theorem named_primes_2adicity :
    let p_pallas : ℕ := 28948022309329048855892746252171976963363056481941560715954676764349967630337
    let p_vesta  : ℕ := 28948022309329048855892746252171976963363056481941647379679742748393362948097
    let r_bls    : ℕ := 52435875175126190479447740508185965837690552500527637822603658699938581184513
    let p_25519  : ℕ := 2 ^ 255 - 19
    ((p_pallas - 1) % 2 ^ 32 = 0 ∧ ((p_pallas - 1) / 2 ^ 32) % 2 = 1) ∧
    ((p_vesta  - 1) % 2 ^ 32 = 0 ∧ ((p_vesta  - 1) / 2 ^ 32) % 2 = 1) ∧
    ((r_bls    - 1) % 2 ^ 32 = 0 ∧ ((r_bls    - 1) / 2 ^ 32) % 2 = 1) ∧
    (p_25519 % 8 = 5 ∧ (p_25519 - 1) % 2 ^ 2 = 0 ∧ ((p_25519 - 1) / 2 ^ 2) % 2 = 1) := by
  norm_num

end NamedPrimes2Adicity

end TonelliShanks
