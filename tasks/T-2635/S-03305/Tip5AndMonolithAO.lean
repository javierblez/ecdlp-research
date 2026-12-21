import Mathlib

/-!
# Tip5 (ePrint 2023/107) & Monolith (ePrint 2023/1025) Lookup-Based Arithmetization-Oriented
# Hash Permutations over Goldilocks `p = 2^64 - 2^32 + 1` in Lean 4 + Mathlib

Self-contained machine-checked formalization of the algebraic foundations of the two flagship
lookup-based ZK-friendly hash permutations:

1. **Tip5 (Szepieniec et al., 2023) over the Goldilocks Field `p = 2^64 - 2^32 + 1`**:
   - Exact Goldilocks multiplicative-order factorization (`goldilocks_order_and_d7_exact`):
     `p - 1 = 2^32 * 3 * 5 * 17 * 257 * 65537` and `7 * 10540996611094048183 = 1 + 4 * (p - 1)`.
   - Exact power-map S-box bijection (`tip5_power_sbox_bijective`): `(x^α)^d = x` and `(x^d)^α = x`
     for every `x` whenever `α * d = 1 + k * m` and `x^m = 1` on nonzero `x`.
   - Exact Montgomery-domain S-box conjugacy bijection (`tip5_montgomery_bijection`).
   - Exact base-`B` Split-and-Lookup injectivity (`tip5_split_lookup_injective`): decomposing a
     field element into `n` base-`B` limbs, applying an injective byte S-box `S`, and recombining
     is strictly injective.

2. **Monolith (Grassi et al., 2024) Bars–Bricks–Concrete Permutation**:
   - Exact `t`-width **Bricks** Feistel-quadratic bijection (`monolith_bricks_bijection`):
     `bricks(x)_0 = x_0`, `bricks(x)_{i+1} = x_{i+1} + x_i^2` is a two-sided polynomial bijection
     over ANY commutative ring `R`, with explicit recursive inverse `bricksInv`.
   - Exact 3-bit **Bars** nonlinear `χ_3` involution (`monolith_chi3_involutive`):
     `chi3 (chi3 x) = x` on `(ZMod 2)^3`.
   - Exact 5-bit **Bars** / Keccak nonlinear `χ_5` Daemen algebraic inverse
     (`monolith_chi5_daemen_inverse`): explicit degree-3 polynomial inverse over `(ZMod 2)^5`.
   - Full **Monolith Round Permutation Bijectivity** (`monolith_round_bijective`): composing
     bijective Bars, bijective Bricks, invertible Concrete MDS matrix `M`, and round-constant
     addition is an exact two-sided bijection.

No `sorry`, no custom axioms, no `native_decide`, no macros, no `#commands`.
-/

namespace Tip5MonolithAO

open Matrix

/-! ### Section 1: Tip5 & Goldilocks `p = 2^64 - 2^32 + 1` S-Boxes -/

/-- **Goldilocks Field Order & Tip5 `x^7` Inverse Exponent Exactness**:
    for the Goldilocks prime `p = 2^64 - 2^32 + 1`:
    1. `p - 1 = 2^32 * (3 * 5 * 17 * 257 * 65537)` (enabling 2-adic NTTs up to size `2^32`), and
    2. `7 * 10540996611094048183 = 1 + 4 * (p - 1)`, certifying `d = 10540996611094048183` as
       the exact multiplicative inverse of `α = 7` modulo `p - 1`. -/
theorem goldilocks_order_and_d7_exact :
    (2 ^ 64 - 2 ^ 32 : ℕ) = 2 ^ 32 * (3 * 5 * 17 * 257 * 65537) ∧
    7 * 10540996611094048183 = 1 + 4 * (2 ^ 64 - 2 ^ 32) := by
  constructor <;> norm_num

/-- **Tip5 Power S-Box (`x ↦ x^α`) Exact Bijectivity**:
    over any field `F` where nonzero elements satisfy `x^m = 1` (e.g. Fermat's Little Theorem
    with `m = p - 1`), any pair `α, d ≥ 1` with `α * d = 1 + k * m` gives a two-sided bijection
    `x ↦ x^α` with exact inverse `y ↦ y^d`. -/
theorem tip5_power_sbox_bijective {F : Type*} [Field F] (α d k m : ℕ)
    (hα : α ≠ 0) (hd : d ≠ 0)
    (hinv : α * d = 1 + k * m)
    (hfermat : ∀ x : F, x ≠ 0 → x ^ m = 1) (x : F) :
    (x ^ α) ^ d = x ∧ (x ^ d) ^ α = x := by
  by_cases hx : x = 0
  · subst hx
    exact ⟨by rw [zero_pow hα, zero_pow hd], by rw [zero_pow hd, zero_pow hα]⟩
  · constructor
    · rw [← pow_mul, hinv, pow_add, pow_one, mul_comm k m, pow_mul, hfermat x hx, one_pow, mul_one]
    · rw [← pow_mul, mul_comm d α, hinv, pow_add, pow_one, mul_comm k m, pow_mul,
          hfermat x hx, one_pow, mul_one]

/-- **Tip5 Montgomery-Domain S-Box Conjugacy Bijection**:
    for any nonzero Montgomery radix `R : F` (`R ≠ 0`) and two-sided bijection `f, f_inv : F → F`,
    the Montgomery-domain lookup map `x ↦ R⁻¹ * f (R * x)` is an exact two-sided bijection with
    inverse `y ↦ R⁻¹ * f_inv (R * y)`. -/
theorem tip5_montgomery_bijection {F : Type*} [Field F] (R : F) (hR : R ≠ 0)
    (f f_inv : F → F)
    (hleft : ∀ x, f_inv (f x) = x) (hright : ∀ y, f (f_inv y) = y) :
    (∀ x, R⁻¹ * f_inv (R * (R⁻¹ * f (R * x))) = x) ∧
    (∀ y, R⁻¹ * f (R * (R⁻¹ * f_inv (R * y))) = y) := by
  constructor
  · intro x
    rw [← mul_assoc R R⁻¹, mul_inv_cancel₀ hR, one_mul, hleft, ← mul_assoc,
        inv_mul_cancel₀ hR, one_mul]
  · intro y
    rw [← mul_assoc R R⁻¹, mul_inv_cancel₀ hR, one_mul, hright, ← mul_assoc,
        inv_mul_cancel₀ hR, one_mul]

private lemma base_repr_injective (B : ℕ) (hB : 0 < B) :
    ∀ (n : ℕ) (a b : ℕ → ℕ),
      (∀ i < n, a i < B) → (∀ i < n, b i < B) →
      (∑ i ∈ Finset.range n, a i * B ^ i) = (∑ i ∈ Finset.range n, b i * B ^ i) →
      ∀ i < n, a i = b i
  | 0, _, _, _, _, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | n + 1, a, b, ha, hb, hsum, i, hi => by
    have hpull : ∀ f : ℕ → ℕ,
        (∑ j ∈ Finset.range (n + 1), f j * B ^ j) =
        B * (∑ j ∈ Finset.range n, f (j + 1) * B ^ j) + f 0 := by
      intro f
      rw [Finset.sum_range_succ', pow_zero, mul_one, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [pow_succ']
      ring
    rw [hpull a, hpull b] at hsum
    have h0 : a 0 = b 0 := by
      have hmod := congrArg (· % B) hsum
      rw [Nat.mul_add_mod, Nat.mul_add_mod,
          Nat.mod_eq_of_lt (ha 0 (Nat.zero_lt_succ n)),
          Nat.mod_eq_of_lt (hb 0 (Nat.zero_lt_succ n))] at hmod
      exact hmod
    have htail_mul : B * (∑ j ∈ Finset.range n, a (j + 1) * B ^ j) =
        B * (∑ j ∈ Finset.range n, b (j + 1) * B ^ j) := by
      omega
    have htail : (∑ j ∈ Finset.range n, a (j + 1) * B ^ j) =
        (∑ j ∈ Finset.range n, b (j + 1) * B ^ j) :=
      Nat.mul_left_cancel hB htail_mul
    cases i with
    | zero => exact h0
    | succ j =>
      exact base_repr_injective B hB n (fun k => a (k + 1)) (fun k => b (k + 1))
        (fun k hk => ha (k + 1) (Nat.succ_lt_succ hk))
        (fun k hk => hb (k + 1) (Nat.succ_lt_succ hk))
        htail j (Nat.lt_of_succ_lt_succ hi)

/-- **Tip5 Split-and-Lookup Limb Recombination Injectivity**:
    if a byte/limb S-box `S : ℕ → ℕ` maps `[0, B)` injectively into `[0, B)` (e.g. `B = 256`
    on `n = 8` limbs for Goldilocks), then applying `S` to each limb and recombining in base `B`
    is strictly injective on `n`-limb decompositions. -/
theorem tip5_split_lookup_injective (B n : ℕ) (hB : 0 < B) (S : ℕ → ℕ)
    (hS_range : ∀ x < B, S x < B)
    (hS_inj : ∀ x < B, ∀ y < B, S x = S y → x = y)
    (a b : ℕ → ℕ) (ha : ∀ i < n, a i < B) (hb : ∀ i < n, b i < B)
    (hsum : (∑ i ∈ Finset.range n, S (a i) * B ^ i) =
            (∑ i ∈ Finset.range n, S (b i) * B ^ i)) :
    ∀ i < n, a i = b i := by
  have hS_eq := base_repr_injective B hB n (fun i => S (a i)) (fun i => S (b i))
    (fun i hi => hS_range (a i) (ha i hi))
    (fun i hi => hS_range (b i) (hb i hi))
    hsum
  intro i hi
  exact hS_inj (a i) (ha i hi) (b i) (hb i hi) (hS_eq i hi)

/-! ### Section 2: Monolith (2024) Bars–Bricks–Concrete Permutation -/

/-- Monolith **Bricks** nonlinear quadratic Feistel layer over any commutative ring `R`. -/
def bricks {R : Type*} [CommRing R] (x : ℕ → R) : ℕ → R
  | 0 => x 0
  | i + 1 => x (i + 1) + (x i) ^ 2

/-- Explicit recursive inverse of Monolith **Bricks** over any commutative ring `R`. -/
def bricksInv {R : Type*} [CommRing R] (y : ℕ → R) : ℕ → R
  | 0 => y 0
  | i + 1 => y (i + 1) - (bricksInv y i) ^ 2

/-- **Monolith Bricks Exact Two-Sided Bijection**:
    over ANY commutative ring `R` and for EVERY coordinate `i : ℕ`,
    `bricksInv (bricks x) i = x i` and `bricks (bricksInv y) i = y i`. -/
theorem monolith_bricks_bijection {R : Type*} [CommRing R] (x y : ℕ → R) :
    (∀ i, bricksInv (bricks x) i = x i) ∧ (∀ i, bricks (bricksInv y) i = y i) := by
  constructor
  · intro i
    induction i with
    | zero => rfl
    | succ i ih =>
      simp only [bricksInv, bricks, ih]
      ring
  · intro i
    cases i with
    | zero => rfl
    | succ i =>
      simp only [bricks, bricksInv]
      ring

/-- 3-bit Keccak / Monolith Bars nonlinear `χ_3` S-box over `GF(2) = ZMod 2`. -/
def chi3 (x : ZMod 2 × ZMod 2 × ZMod 2) : ZMod 2 × ZMod 2 × ZMod 2 :=
  (x.1 + (1 + x.2.1) * x.2.2,
   x.2.1 + (1 + x.2.2) * x.1,
   x.2.2 + (1 + x.1) * x.2.1)

/-- **Monolith Bars 3-Bit `χ_3` Exact Involution**: `chi3 (chi3 x) = x` on `(ZMod 2)^3`. -/
theorem monolith_chi3_involutive (x : ZMod 2 × ZMod 2 × ZMod 2) :
    chi3 (chi3 x) = x := by
  rcases x with ⟨a, b, c⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

/-- 5-bit Keccak / Monolith Bars nonlinear `χ_5` S-box over `GF(2) = ZMod 2`. -/
def chi5 (x : ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2) :
    ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 :=
  let (a, b, c, d, e) := x
  (a + (1 + b) * c,
   b + (1 + c) * d,
   c + (1 + d) * e,
   d + (1 + e) * a,
   e + (1 + a) * b)

/-- Explicit Daemen (1995) degree-3 algebraic inverse of 5-bit `χ_5` over `ZMod 2`. -/
def chi5Inv (y : ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2) :
    ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 :=
  let (a, b, c, d, e) := y
  (a + (1 + b) * (c + (1 + d) * e),
   b + (1 + c) * (d + (1 + e) * a),
   c + (1 + d) * (e + (1 + a) * b),
   d + (1 + e) * (a + (1 + b) * c),
   e + (1 + a) * (b + (1 + c) * d))

/-- **Monolith Bars / Keccak 5-Bit `χ_5` Exact Two-Sided Algebraic Inverse**:
    `chi5Inv (chi5 x) = x` and `chi5 (chi5Inv y) = y` for every 5-bit block in `(ZMod 2)^5`. -/
theorem monolith_chi5_daemen_inverse
    (x y : ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2) :
    chi5Inv (chi5 x) = x ∧ chi5 (chi5Inv y) = y := by
  constructor
  · rcases x with ⟨a, b, c, d, e⟩
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> fin_cases e <;> decide
  · rcases y with ⟨a, b, c, d, e⟩
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> fin_cases e <;> decide

private lemma mulVec_mul_eq {R : Type*} [CommRing R] {t : ℕ}
    (A B : Matrix (Fin t) (Fin t) R) (v : Fin t → R) :
    (A * B) *ᵥ v = A *ᵥ (B *ᵥ v) := by
  funext i
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

/-- **Full Monolith Round Permutation Bijectivity**:
    for any state width `t`, bijective Bars (`bars`, `barsInv`), bijective Bricks
    (`brk`, `brkInv`), invertible Concrete MDS matrix (`M_inv * M = 1`, `M * M_inv = 1`),
    and round-constant vector `rc`, the Monolith round `R(x) = M *ᵥ brk (bars x) + rc` is
    an exact two-sided bijection with inverse `R⁻¹(y) = barsInv (brkInv (M_inv *ᵥ (y - rc)))`. -/
theorem monolith_round_bijective {R : Type*} [CommRing R] {t : ℕ}
    (bars barsInv brk brkInv : (Fin t → R) → (Fin t → R))
    (hbarsL : ∀ v, barsInv (bars v) = v) (hbarsR : ∀ v, bars (barsInv v) = v)
    (hbrkL : ∀ v, brkInv (brk v) = v) (hbrkR : ∀ v, brk (brkInv v) = v)
    (M M_inv : Matrix (Fin t) (Fin t) R)
    (hML : M_inv * M = 1) (hMR : M * M_inv = 1)
    (rc : Fin t → R) :
    (∀ x, barsInv (brkInv (M_inv *ᵥ ((M *ᵥ brk (bars x) + rc) - rc))) = x) ∧
    (∀ y, M *ᵥ brk (bars (barsInv (brkInv (M_inv *ᵥ (y - rc))))) + rc = y) := by
  constructor
  · intro x
    rw [add_sub_cancel_right, ← mulVec_mul_eq, hML, Matrix.one_mulVec, hbrkL, hbarsL]
  · intro y
    rw [hbarsR, hbrkR, ← mulVec_mul_eq, hMR, Matrix.one_mulVec, sub_add_cancel]

end Tip5MonolithAO
