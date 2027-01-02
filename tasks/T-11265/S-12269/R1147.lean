import Mathlib

/-!
# R1147 Step 3: Energy-Spectral Uncertainty Collapse (`ECDLP.R1147.H3`)

Scope: finite cyclic group `ZMod r` for any `r > 1` (primality is not
needed), a subset `S` of size `s`, and the discrete Fourier transform
`hat(m) = sum_{a in S} zeta ^ (m * a)` for the primitive `r`-th root of unity
`omega r = exp(2 * pi * I / r)`.

This standalone file generalizes the Parseval ingredients of Step 2 to any
`r > 0` and proves:

1. `fourth_moment`: `r * E(S) = sum_{m=0}^{r-1} |hat(m)|^4`, where `E(S)` is
   the additive energy of `S` (number of ordered quadruples in `S^4` with
   `a+b=c+d` in `ZMod r`).
2. `second_moment`: `sum_{m=1}^{r-1} |hat(m)|^2 = s * (r - s)`, with the
   trivial mode `m = 0` handled separately (`|hat(0)|^2 = s^2`).
3. `H3` (root alias `main`): the integer-cleared energy-spectral lower bound
   `r * (r - 1) * E(S) >= (r - 1) * s^4 + s^2 * (r - s)^2`, obtained by
   applying Cauchy-Schwarz to the fourth powers of the `r - 1` nontrivial
   Fourier modes.

These are proved algebraic inequalities for arbitrary finite subsets of
`ZMod r`; no ECDLP security, hardness, or complexity claim is made.
-/

open Finset
open scoped BigOperators

set_option maxHeartbeats 800000

namespace ECDLP.R1147

/-- Explicit primitive `r`-th root of unity `exp(2 * pi * I / r)` in `C`. -/
noncomputable def omega (r : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (r : ℂ))

/-- The explicit exponential `omega r` is a primitive `r`-th root of unity
whenever `r > 0`. -/
lemma omega_isPrimitiveRoot {r : ℕ} (hr : 0 < r) :
    IsPrimitiveRoot (omega r) r := by
  unfold omega
  exact Complex.isPrimitiveRoot_exp r (Nat.ne_of_gt hr)

/-- Indicator Fourier transform of a subset `S ⊆ ZMod r` at frequency
`m : ZMod r`, evaluated at a primitive root `zeta`. Since `a` ranges over the
subset `S`, this is exactly `sum_{a : ZMod r} 1_S(a) * zeta^(m*a)`. -/
noncomputable def hat (r : ℕ) [NeZero r] (S : Finset (ZMod r)) (ζ : ℂ)
    (m : ZMod r) : ℂ :=
  ∑ a ∈ S, ζ ^ (m.val * a.val)

/-- Additive energy of `S ⊆ ZMod r`: the number of ordered quadruples
`(a,b,c,d) ∈ S^4` whose sums agree in `ZMod r`, equivalently whose integer
representative sums agree modulo `r`. -/
def additiveEnergy (r : ℕ) (S : Finset (ZMod r)) : ℕ :=
  ∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S, ∑ d ∈ S,
    if (a.val + b.val) % r = (c.val + d.val) % r then 1 else 0

/-! ### Elementary root-of-unity and geometric-sum lemmas -/

/-- Exact finite geometric sum identity:
`(x - 1) * sum_{j<r} x^j = x^r - 1`. -/
lemma geom_mul (r : ℕ) (x : ℂ) :
    (x - 1) * (∑ j ∈ Finset.range r, x ^ j) = x ^ r - 1 := by
  induction r with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
      ring

/-- A root of unity `x` with `x^r = 1` and `x ≠ 1` has vanishing geometric
sum over a complete residue system `j = 0, ..., r - 1`. -/
lemma geom_sum_eq_zero {r : ℕ} {x : ℂ} (hx : x ^ r = 1) (hx1 : x ≠ 1) :
    (∑ j ∈ Finset.range r, x ^ j) = 0 := by
  have hmul : (x - 1) * (∑ j ∈ Finset.range r, x ^ j) = 0 := by
    rw [geom_mul, hx, sub_self]
  exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hx1)

/-- Norm-square of a power is the power of the norm-square. -/
lemma normSq_natCast (n : ℕ) : Complex.normSq (n : ℂ) = (n : ℝ) ^ 2 := by
  have hn : ((n : ℝ) : ℂ) = (n : ℂ) := by push_cast; rfl
  rw [← hn, Complex.normSq_ofReal]
  ring

lemma normSq_pow_aux {r : ℕ} (ζ : ℂ) :
    Complex.normSq (ζ ^ r) = (Complex.normSq ζ) ^ r := by
  induction r with
  | zero => simp
  | succ n ih =>
      rw [pow_succ, Complex.normSq_mul, ih, pow_succ]

/-- Any complex `r`-th root of unity (`r > 0`) has norm-square `1`. -/
lemma normSq_root {r : ℕ} (hr : 0 < r) {ζ : ℂ} (hζ : ζ ^ r = 1) :
    Complex.normSq ζ = 1 := by
  have hpow : (Complex.normSq ζ) ^ r = 1 := by
    rw [← normSq_pow_aux ζ, hζ]
    simp
  have hnonneg : 0 ≤ Complex.normSq ζ := Complex.normSq_nonneg ζ
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := pow_lt_pow_left₀ hlt hnonneg (Nat.ne_of_gt hr)
    rw [hpow, one_pow] at this
    exact (lt_irrefl (1 : ℝ)) this
  · have := pow_lt_pow_left₀ hgt zero_le_one (Nat.ne_of_gt hr)
    rw [hpow, one_pow] at this
    exact (lt_irrefl (1 : ℝ)) this

/-- A primitive `r`-th root of unity satisfies `star ζ = ζ⁻¹` (complex
conjugation agrees with inversion). -/
lemma star_eq_inv_root {r : ℕ} (hr : 0 < r) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ r) :
    star ζ = ζ⁻¹ := by
  have hns : Complex.normSq ζ = 1 := normSq_root hr hζ.pow_eq_one
  have hmul : ζ * star ζ = 1 := by
    have h := Complex.mul_conj ζ
    simpa [Complex.star_def, hns] using h
  have hz : ζ ≠ 0 := hζ.ne_zero (Nat.ne_of_gt hr)
  calc
    star ζ = 1 * star ζ := by rw [one_mul]
    _ = (ζ⁻¹ * ζ) * star ζ := by rw [inv_mul_cancel₀ hz]
    _ = ζ⁻¹ * (ζ * star ζ) := by ring
    _ = ζ⁻¹ := by rw [hmul, mul_one]

/-- For `0 ≤ j < r`, the canonical representative of `j : ZMod r` is `j`. -/
lemma val_cast_lt (r j : ℕ) (hj : j < r) : ((j : ZMod r).val) = j := by
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt hj]

/-- The canonical representative map is injective on `ZMod r`. -/
lemma val_inj_zmod (r : ℕ) [NeZero r] {a b : ZMod r} (h : a.val = b.val) : a = b := by
  have h' := congrArg (fun n : ℕ => (n : ZMod r)) h
  rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val] at h'
  exact h'

/-- Powers of a primitive `r`-th root only depend on the exponent modulo `r`. -/
lemma zeta_pow_mod {r : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ r) (n : ℕ) :
    ζ ^ n = ζ ^ (n % r) := by
  conv_lhs => rw [← Nat.div_add_mod n r]
  rw [pow_add, pow_mul, hζ.pow_eq_one, one_pow, one_mul]

/-- Multiplying the exponent of a primitive root by `A` reduces `A` modulo `r`. -/
lemma zeta_mul_mod {r : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ r) (j A : ℕ) :
    ζ ^ (j * A) = ζ ^ (j * (A % r)) := by
  rw [zeta_pow_mod hζ (j * A), zeta_pow_mod hζ (j * (A % r))]
  congr 1
  simp [Nat.mul_mod]

/-- Orthogonality of distinct characters with in-range exponents `a, b < r`:
`sum_{j<r} zeta^(j a) * (zeta^(j b))^{-1}` vanishes for `a ≠ b`. -/
lemma sum_pow_mul_inv_eq_zero_of_ne {r : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ r)
    (hr : 0 < r) {a b : ℕ} (hab : a ≠ b) (ha : a < r) (hb : b < r) :
    (∑ j ∈ Finset.range r, ζ ^ (j * a) * (ζ ^ (j * b))⁻¹) = 0 := by
  by_cases hlt : b < a
  · have hd0 : a - b ≠ 0 := by omega
    have hdr : a - b < r := by omega
    have hterm : ∀ j, ζ ^ (j * a) * (ζ ^ (j * b))⁻¹ = (ζ ^ (a - b)) ^ j := by
      intro j
      have hsum : b + (a - b) = a := by omega
      have hja : j * a = j * b + j * (a - b) := by
        calc
          j * a = j * (b + (a - b)) := by rw [hsum]
          _ = j * b + j * (a - b) := Nat.mul_add j b (a - b)
      have hpow : ζ ^ (j * a) = ζ ^ (j * b) * ζ ^ (j * (a - b)) := by
        rw [hja, pow_add]
      rw [hpow]
      have hz : ζ ^ (j * b) ≠ 0 := pow_ne_zero _ (hζ.ne_zero (Nat.ne_of_gt hr))
      rw [mul_assoc, mul_comm (ζ ^ (j * (a - b))) (ζ ^ (j * b))⁻¹,
        ← mul_assoc, mul_inv_cancel₀ hz, one_mul]
      rw [Nat.mul_comm j (a - b), pow_mul]
    simp_rw [hterm]
    apply geom_sum_eq_zero
    · rw [← pow_mul, Nat.mul_comm (a - b) r, pow_mul, hζ.pow_eq_one, one_pow]
    · intro hx
      have hdiv : r ∣ (a - b) := (hζ.pow_eq_one_iff_dvd (a - b)).mp hx
      rcases hdiv with ⟨k, hk⟩
      have hkpos : 0 < k := by
        by_contra hk0
        have hkz : k = 0 := Nat.eq_zero_of_not_pos hk0
        rw [hkz, mul_zero] at hk
        exact hd0 hk
      have : r ≤ r * k := Nat.le_mul_of_pos_right r hkpos
      omega
  · have hgt : a < b := lt_of_le_of_ne (le_of_not_gt hlt) hab
    have hd0 : b - a ≠ 0 := by omega
    have hdr : b - a < r := by omega
    have hterm : ∀ j, ζ ^ (j * a) * (ζ ^ (j * b))⁻¹ = ((ζ ^ (b - a))⁻¹) ^ j := by
      intro j
      have hsum : a + (b - a) = b := by omega
      have hjb : j * b = j * a + j * (b - a) := by
        calc
          j * b = j * (a + (b - a)) := by rw [hsum]
          _ = j * a + j * (b - a) := Nat.mul_add j a (b - a)
      have hpow : ζ ^ (j * b) = ζ ^ (j * a) * ζ ^ (j * (b - a)) := by
        rw [hjb, pow_add]
      rw [hpow]
      have hz : ζ ^ (j * a) ≠ 0 := pow_ne_zero _ (hζ.ne_zero (Nat.ne_of_gt hr))
      have hw : ζ ^ (j * (b - a)) ≠ 0 := pow_ne_zero _ (hζ.ne_zero (Nat.ne_of_gt hr))
      rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ hz, one_mul]
      rw [Nat.mul_comm j (b - a), pow_mul, inv_pow]
    simp_rw [hterm]
    apply geom_sum_eq_zero
    · have hroot : (ζ ^ (b - a)) ^ r = 1 := by
        rw [← pow_mul, Nat.mul_comm (b - a) r, pow_mul, hζ.pow_eq_one, one_pow]
      rw [inv_pow, hroot, inv_one]
    · intro hx
      have hz : ζ ^ (b - a) ≠ 0 := pow_ne_zero _ (hζ.ne_zero (Nat.ne_of_gt hr))
      have hx1 : ζ ^ (b - a) = 1 := by
        have h := congrArg (fun z : ℂ => z * ζ ^ (b - a)) hx
        rw [inv_mul_cancel₀ hz, one_mul] at h
        exact h.symm
      have hdiv : r ∣ (b - a) := (hζ.pow_eq_one_iff_dvd (b - a)).mp hx1
      rcases hdiv with ⟨k, hk⟩
      have hkpos : 0 < k := by
        by_contra hk0
        have hkz : k = 0 := Nat.eq_zero_of_not_pos hk0
        rw [hkz, mul_zero] at hk
        exact hd0 hk
      have : r ≤ r * k := Nat.le_mul_of_pos_right r hkpos
      omega

/-- Character orthogonality in the form used by both Parseval identities:
`sum_{j<r} zeta^(j A) * (zeta^(j B))^{-1} = r` if `A ≡ B (mod r)`, and `0`
otherwise. -/
lemma sum_pow_mul_inv_mod {r : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ r) (hr : 0 < r)
    (A B : ℕ) :
    (∑ j ∈ Finset.range r, ζ ^ (j * A) * (ζ ^ (j * B))⁻¹) =
      if A % r = B % r then (r : ℂ) else 0 := by
  by_cases h : A % r = B % r
  · have hterm : ∀ j ∈ Finset.range r,
        ζ ^ (j * A) * (ζ ^ (j * B))⁻¹ = (1 : ℂ) := by
      intro j hj
      simp only [zeta_mul_mod hζ j A, zeta_mul_mod hζ j B, h]
      have hz : ζ ^ (j * (B % r)) ≠ 0 := pow_ne_zero _ (hζ.ne_zero (Nat.ne_of_gt hr))
      exact mul_inv_cancel₀ hz
    rw [Finset.sum_congr rfl hterm]
    simp [h]
  · have hterm : ∀ j ∈ Finset.range r,
        ζ ^ (j * A) * (ζ ^ (j * B))⁻¹ =
          ζ ^ (j * (A % r)) * (ζ ^ (j * (B % r)))⁻¹ := by
      intro j hj
      rw [zeta_mul_mod hζ j A, zeta_mul_mod hζ j B]
    rw [Finset.sum_congr rfl hterm]
    rw [show (if A % r = B % r then (r : ℂ) else 0) = 0 by simp [h]]
    exact sum_pow_mul_inv_eq_zero_of_ne hζ hr h (Nat.mod_lt A hr) (Nat.mod_lt B hr)

/-! ### Norm-square expansion of the Fourier coefficients -/

/-- Complex expansion of the squared modulus of `hat m`:
`|hat(m)|^2 = sum_{a,b in S} zeta^(m a) * (zeta^(m b))^{-1}`. -/
lemma normSq_hat_cast {r : ℕ} [NeZero r] (S : Finset (ZMod r)) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ r) (hr : 0 < r) (m : ZMod r) :
    (Complex.normSq (hat r S ζ m) : ℂ) =
      ∑ a ∈ S, ∑ b ∈ S,
        ζ ^ (m.val * a.val) * (ζ ^ (m.val * b.val))⁻¹ := by
  have hmul : (Complex.normSq (hat r S ζ m) : ℂ) =
      hat r S ζ m * star (hat r S ζ m) := by
    rw [Complex.star_def]
    exact (Complex.mul_conj (hat r S ζ m)).symm
  rw [hmul, hat, star_sum]
  simp_rw [star_pow, star_eq_inv_root hr hζ, inv_pow]
  rw [Finset.sum_mul_sum]

/-- Specialized expansion for frequency `m = j : ZMod r` with `0 ≤ j < r`. -/
lemma normSq_hat_cast_nat {r : ℕ} [NeZero r] (S : Finset (ZMod r)) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ r) (hr : 0 < r) (j : ℕ) (hj : j < r) :
    (Complex.normSq (hat r S ζ ((j : ℕ) : ZMod r)) : ℂ) =
      ∑ a ∈ S, ∑ b ∈ S, ζ ^ (j * a.val) * (ζ ^ (j * b.val))⁻¹ := by
  rw [normSq_hat_cast S hζ hr]
  simp [val_cast_lt r j hj]

/-- Complex expansion of the fourth power of the modulus:
`|hat(m)|^4 = sum_{a,b,c,d in S} zeta^(m(a+b)) * (zeta^(m(c+d)))^{-1}`. -/
lemma normSq_hat_sq_cast {r : ℕ} [NeZero r] (S : Finset (ZMod r)) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ r) (hr : 0 < r) (m : ZMod r) :
    ((Complex.normSq (hat r S ζ m)) ^ 2 : ℂ) =
      ∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S, ∑ d ∈ S,
        ζ ^ (m.val * (a.val + b.val)) *
          (ζ ^ (m.val * (c.val + d.val)))⁻¹ := by
  have hnorm : (Complex.normSq (hat r S ζ m) : ℂ) =
      hat r S ζ m * star (hat r S ζ m) := by
    rw [Complex.star_def]
    exact (Complex.mul_conj (hat r S ζ m)).symm
  have hcast : ((Complex.normSq (hat r S ζ m)) ^ 2 : ℂ) =
      (hat r S ζ m * star (hat r S ζ m)) ^ 2 := by
    rw [← hnorm]
  have hhat_sq : (hat r S ζ m) ^ 2 =
      ∑ a ∈ S, ∑ b ∈ S, ζ ^ (m.val * (a.val + b.val)) := by
    rw [pow_two, hat, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro a ha
    apply Finset.sum_congr rfl
    intro b hb
    rw [← pow_add, ← Nat.mul_add]
  have hstar_sq : (star (hat r S ζ m)) ^ 2 =
      ∑ c ∈ S, ∑ d ∈ S, (ζ ^ (m.val * (c.val + d.val)))⁻¹ := by
    have hstar : star (hat r S ζ m) =
        ∑ c ∈ S, (ζ ^ (m.val * c.val))⁻¹ := by
      rw [hat, star_sum]
      apply Finset.sum_congr rfl
      intro c hc
      rw [star_pow, star_eq_inv_root hr hζ, inv_pow]
    rw [hstar, pow_two, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro c hc
    apply Finset.sum_congr rfl
    intro d hd
    rw [← mul_inv, ← pow_add, ← Nat.mul_add]
  rw [hcast, mul_pow, hhat_sq, hstar_sq]
  -- Expand the product of the two double sums into a quadruple sum.
  have hmul_expand :
      (∑ a ∈ S, ∑ b ∈ S, ζ ^ (m.val * (a.val + b.val))) *
        (∑ c ∈ S, ∑ d ∈ S, (ζ ^ (m.val * (c.val + d.val)))⁻¹) =
      ∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S, ∑ d ∈ S,
        ζ ^ (m.val * (a.val + b.val)) *
          (ζ ^ (m.val * (c.val + d.val)))⁻¹ := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a ha
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro b hb
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro c hc
    rw [Finset.mul_sum]
  exact hmul_expand

/-- Specialized fourth-power expansion for `m = j : ZMod r` with `0 ≤ j < r`. -/
lemma normSq_hat_sq_cast_nat {r : ℕ} [NeZero r] (S : Finset (ZMod r)) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ r) (hr : 0 < r) (j : ℕ) (hj : j < r) :
    ((Complex.normSq (hat r S ζ ((j : ℕ) : ZMod r))) ^ 2 : ℂ) =
      ∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S, ∑ d ∈ S,
        ζ ^ (j * (a.val + b.val)) *
          (ζ ^ (j * (c.val + d.val)))⁻¹ := by
  rw [normSq_hat_sq_cast S hζ hr]
  simp [val_cast_lt r j hj]

/-! ### Second and fourth moment Parseval identities -/

/-- Full second-moment Parseval identity (including the trivial mode `m = 0`):
`sum_{j=0}^{r-1} |hat(j)|^2 = r * s`. -/
lemma second_moment_full {r : ℕ} [NeZero r] (S : Finset (ZMod r)) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ r) (hr : 0 < r) :
    (∑ j ∈ Finset.range r,
      Complex.normSq (hat r S ζ ((j : ℕ) : ZMod r))) =
      (r : ℝ) * (S.card : ℝ) := by
  apply Complex.ofReal_injective
  push_cast
  have hterm : ∀ j ∈ Finset.range r,
      ((Complex.normSq (hat r S ζ ((j : ℕ) : ZMod r))) : ℂ) =
        ∑ a ∈ S, ∑ b ∈ S, ζ ^ (j * a.val) * (ζ ^ (j * b.val))⁻¹ := by
    intro j hj
    exact normSq_hat_cast_nat S hζ hr j (Finset.mem_range.mp hj)
  rw [Finset.sum_congr rfl hterm]
  calc
    (∑ j ∈ Finset.range r, ∑ a ∈ S, ∑ b ∈ S,
        ζ ^ (j * a.val) * (ζ ^ (j * b.val))⁻¹)
        = ∑ a ∈ S, ∑ j ∈ Finset.range r, ∑ b ∈ S,
            ζ ^ (j * a.val) * (ζ ^ (j * b.val))⁻¹ := by
          rw [Finset.sum_comm]
    _ = ∑ a ∈ S, ∑ b ∈ S, ∑ j ∈ Finset.range r,
          ζ ^ (j * a.val) * (ζ ^ (j * b.val))⁻¹ := by
          apply Finset.sum_congr rfl
          intro a ha
          rw [Finset.sum_comm]
    _ = ∑ a ∈ S, ∑ b ∈ S,
          if a.val % r = b.val % r then (r : ℂ) else 0 := by
          apply Finset.sum_congr rfl
          intro a ha
          apply Finset.sum_congr rfl
          intro b hb
          rw [sum_pow_mul_inv_mod hζ hr a.val b.val]
    _ = ∑ a ∈ S, ∑ b ∈ S, if a = b then (r : ℂ) else 0 := by
          apply Finset.sum_congr rfl
          intro a ha
          apply Finset.sum_congr rfl
          intro b hb
          have ha_lt : a.val < r := ZMod.val_lt a
          have hb_lt : b.val < r := ZMod.val_lt b
          rw [Nat.mod_eq_of_lt ha_lt, Nat.mod_eq_of_lt hb_lt]
          by_cases hab : a = b
          · subst hab; simp
          · have hval : a.val ≠ b.val := fun h => hab (val_inj_zmod r h)
            simp [hab, hval]
    _ = (r : ℂ) * (S.card : ℂ) := by
          calc
            (∑ a ∈ S, ∑ b ∈ S, if a = b then (r : ℂ) else 0)
                = ∑ a ∈ S, (r : ℂ) := by
                  apply Finset.sum_congr rfl
                  intro a ha
                  simp [Finset.sum_ite_eq, ha]
            _ = (S.card : ℂ) * (r : ℂ) := by simp [Finset.sum_const]
            _ = (r : ℂ) * (S.card : ℂ) := by ring

/-- Second-moment Parseval identity with the trivial mode `m = 0` removed:
`|hat(0)|^2 = s^2` and `sum_{m=1}^{r-1} |hat(m)|^2 = s * (r - s)`. -/
theorem second_moment {r : ℕ} [NeZero r] (hr : 0 < r) (S : Finset (ZMod r)) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ r) :
    (∑ j ∈ Finset.range (r - 1),
      Complex.normSq (hat r S ζ (((j + 1 : ℕ) : ZMod r)))) =
      (S.card : ℝ) * ((r : ℝ) - (S.card : ℝ)) := by
  let f : ℕ → ℝ := fun j =>
    Complex.normSq (hat r S ζ ((j : ℕ) : ZMod r))
  have hfull := second_moment_full S hζ hr
  have hr_eq : r = (r - 1) + 1 := by omega
  have hsplit : (∑ j ∈ Finset.range r, f j) =
      (∑ j ∈ Finset.range (r - 1), f (j + 1)) + f 0 := by
    conv_lhs => rw [hr_eq]
    exact Finset.sum_range_succ' f (r - 1)
  have hzero : hat r S ζ (0 : ZMod r) = (S.card : ℂ) := by
    simp [hat]
  have hf0 : f 0 = (S.card : ℝ) ^ 2 := by
    have h0cast : (((0 : ℕ) : ZMod r)) = (0 : ZMod r) := by simp
    dsimp [f]
    rw [h0cast, hzero]
    exact normSq_natCast (S.card)
  rw [hsplit, hf0] at hfull
  have htarget : (∑ j ∈ Finset.range (r - 1), f (j + 1)) =
      (r : ℝ) * (S.card : ℝ) - (S.card : ℝ) ^ 2 := by
    linarith
  rw [htarget]
  ring

/-- Fourth-moment Parseval identity:
`sum_{m=0}^{r-1} |hat(m)|^4 = r * E(S)`, where `E(S)` is additive energy. -/
theorem fourth_moment {r : ℕ} [NeZero r] (hr : 0 < r) (S : Finset (ZMod r)) {ζ : ℂ}
    (hζ : IsPrimitiveRoot ζ r) :
    (∑ j ∈ Finset.range r,
      (Complex.normSq (hat r S ζ ((j : ℕ) : ZMod r))) ^ 2) =
      (r : ℝ) * (additiveEnergy r S : ℝ) := by
  apply Complex.ofReal_injective
  push_cast
  have hterm : ∀ j ∈ Finset.range r,
      ((Complex.normSq (hat r S ζ ((j : ℕ) : ZMod r))) ^ 2 : ℂ) =
        ∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S, ∑ d ∈ S,
          ζ ^ (j * (a.val + b.val)) *
            (ζ ^ (j * (c.val + d.val)))⁻¹ := by
    intro j hj
    exact normSq_hat_sq_cast_nat S hζ hr j (Finset.mem_range.mp hj)
  rw [Finset.sum_congr rfl hterm]
  calc
    (∑ j ∈ Finset.range r, ∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S, ∑ d ∈ S,
        ζ ^ (j * (a.val + b.val)) * (ζ ^ (j * (c.val + d.val)))⁻¹)
        = ∑ a ∈ S, ∑ j ∈ Finset.range r, ∑ b ∈ S, ∑ c ∈ S, ∑ d ∈ S,
            ζ ^ (j * (a.val + b.val)) *
              (ζ ^ (j * (c.val + d.val)))⁻¹ := by
          rw [Finset.sum_comm]
    _ = ∑ a ∈ S, ∑ b ∈ S, ∑ j ∈ Finset.range r, ∑ c ∈ S, ∑ d ∈ S,
            ζ ^ (j * (a.val + b.val)) *
              (ζ ^ (j * (c.val + d.val)))⁻¹ := by
          apply Finset.sum_congr rfl
          intro a ha
          rw [Finset.sum_comm]
    _ = ∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S, ∑ j ∈ Finset.range r, ∑ d ∈ S,
            ζ ^ (j * (a.val + b.val)) *
              (ζ ^ (j * (c.val + d.val)))⁻¹ := by
          apply Finset.sum_congr rfl
          intro a ha
          apply Finset.sum_congr rfl
          intro b hb
          rw [Finset.sum_comm]
    _ = ∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S, ∑ d ∈ S, ∑ j ∈ Finset.range r,
            ζ ^ (j * (a.val + b.val)) *
              (ζ ^ (j * (c.val + d.val)))⁻¹ := by
          apply Finset.sum_congr rfl
          intro a ha
          apply Finset.sum_congr rfl
          intro b hb
          apply Finset.sum_congr rfl
          intro c hc
          rw [Finset.sum_comm]
    _ = ∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S, ∑ d ∈ S,
          if (a.val + b.val) % r = (c.val + d.val) % r then (r : ℂ) else 0 := by
          apply Finset.sum_congr rfl
          intro a ha
          apply Finset.sum_congr rfl
          intro b hb
          apply Finset.sum_congr rfl
          intro c hc
          apply Finset.sum_congr rfl
          intro d hd
          rw [sum_pow_mul_inv_mod hζ hr (a.val + b.val) (c.val + d.val)]
    _ = (r : ℂ) * (additiveEnergy r S : ℂ) := by
          have henergy : (additiveEnergy r S : ℂ) =
              ∑ a ∈ S, ∑ b ∈ S, ∑ c ∈ S, ∑ d ∈ S,
                if (a.val + b.val) % r = (c.val + d.val) % r
                  then (1 : ℂ) else 0 := by
            unfold additiveEnergy
            push_cast
            rfl
          rw [henergy]
          simp_rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro a ha
          apply Finset.sum_congr rfl
          intro b hb
          apply Finset.sum_congr rfl
          intro c hc
          apply Finset.sum_congr rfl
          intro d hd
          split_ifs <;> simp

/-! ### Energy-spectral uncertainty collapse -/

/-- Refined integer-cleared energy-spectral uncertainty lower bound
(`ECDLP.R1147.H3`): for any subset `S ⊆ Z/rZ` with `r > 1`,
`r * (r - 1) * E(S) ≥ (r - 1) * s^4 + s^2 * (r - s)^2`.
The proof combines the fourth-moment Parseval identity, the second-moment
Parseval identity on the `r - 1` nontrivial Fourier modes, and
Cauchy-Schwarz on their fourth powers. -/
theorem H3 {r : ℕ} (hr : 1 < r) (S : Finset (ZMod r)) :
    r * (r - 1) * additiveEnergy r S ≥
      (r - 1) * S.card ^ 4 + S.card ^ 2 * (r - S.card) ^ 2 := by
  haveI : NeZero r := ⟨by omega⟩
  have hrpos : 0 < r := by omega
  have hcard : S.card ≤ r := by
    have hinj : Function.Injective (ZMod.val : ZMod r → ℕ) :=
      fun a b h => val_inj_zmod r h
    have hsub : S.image ZMod.val ⊆ Finset.range r := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
      exact Finset.mem_range.mpr (ZMod.val_lt a)
    calc
      S.card = (S.image ZMod.val).card :=
        (Finset.card_image_of_injective S hinj).symm
      _ ≤ (Finset.range r).card := Finset.card_le_card hsub
      _ = r := Finset.card_range r
  let ζ : ℂ := omega r
  have hζ : IsPrimitiveRoot ζ r := omega_isPrimitiveRoot hrpos
  let f : ℕ → ℝ := fun j =>
    Complex.normSq (hat r S ζ (((j + 1 : ℕ) : ZMod r)))
  have hsum2 : (∑ j ∈ Finset.range (r - 1), f j) =
      (S.card : ℝ) * ((r : ℝ) - (S.card : ℝ)) := by
    simpa [f, ζ] using second_moment hrpos S hζ
  have hfull := fourth_moment hrpos S hζ
  have hr_eq : r = (r - 1) + 1 := by omega
  let g : ℕ → ℝ := fun j =>
    (Complex.normSq (hat r S ζ ((j : ℕ) : ZMod r))) ^ 2
  have hsplit : (∑ j ∈ Finset.range r, g j) =
      (∑ j ∈ Finset.range (r - 1), g (j + 1)) + g 0 := by
    conv_lhs => rw [hr_eq]
    exact Finset.sum_range_succ' g (r - 1)
  have hg0 : g 0 = (S.card : ℝ) ^ 4 := by
    have h0cast : (((0 : ℕ) : ZMod r)) = (0 : ZMod r) := by simp
    have hzero : hat r S ζ (0 : ZMod r) = (S.card : ℂ) := by
      simp [hat]
    dsimp [g]
    rw [h0cast, hzero, normSq_natCast]
    ring
  have hsum4 : (∑ j ∈ Finset.range (r - 1), (f j) ^ 2) =
      (r : ℝ) * (additiveEnergy r S : ℝ) - (S.card : ℝ) ^ 4 := by
    have hsum4' : (∑ j ∈ Finset.range (r - 1), g (j + 1)) =
        (r : ℝ) * (additiveEnergy r S : ℝ) - (S.card : ℝ) ^ 4 := by
      have h := hfull
      rw [hsplit, hg0] at h
      linarith
    simpa [f, g] using hsum4'
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq
      (s := Finset.range (r - 1)) (f := fun j => f j) (g := fun _ : ℕ => (1 : ℝ))
  have hcard_range : ((Finset.range (r - 1)).card : ℝ) = (r : ℝ) - 1 := by
    rw [Finset.card_range]
    rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
  have hcast_rm1 : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
  have hcs' : (∑ j ∈ Finset.range (r - 1), f j) ^ 2 ≤
      (∑ j ∈ Finset.range (r - 1), (f j) ^ 2) * ((r : ℝ) - 1) := by
    simpa [hcard_range, hcast_rm1] using hcs
  have hkey : ((S.card : ℝ) * ((r : ℝ) - (S.card : ℝ))) ^ 2 ≤
      ((r : ℝ) * (additiveEnergy r S : ℝ) - (S.card : ℝ) ^ 4) *
        ((r : ℝ) - 1) := by
    rw [← hsum2, ← hsum4]
    exact hcs'
  have hreal : (r : ℝ) * ((r : ℝ) - 1) * (additiveEnergy r S : ℝ) ≥
      ((r : ℝ) - 1) * (S.card : ℝ) ^ 4 +
        (S.card : ℝ) ^ 2 * ((r : ℝ) - (S.card : ℝ)) ^ 2 := by
    nlinarith [hkey]
  have hnatreal : ((r * (r - 1) * additiveEnergy r S : ℕ) : ℝ) ≥
      (((r - 1) * S.card ^ 4 + S.card ^ 2 * (r - S.card) ^ 2 : ℕ) : ℝ) := by
    have hsub_s : ((r - S.card : ℕ) : ℝ) = (r : ℝ) - (S.card : ℝ) := by
      exact Nat.cast_sub hcard
    have hsub_r : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ r), Nat.cast_one]
    push_cast
    rw [hsub_s, hsub_r]
    simpa [mul_assoc, mul_comm, mul_left_comm] using hreal
  exact_mod_cast hnatreal

/-- Root alias for `ECDLP.R1147.H3`. -/
theorem main {r : ℕ} (hr : 1 < r) (S : Finset (ZMod r)) :
    r * (r - 1) * additiveEnergy r S ≥
      (r - 1) * S.card ^ 4 + S.card ^ 2 * (r - S.card) ^ 2 :=
  H3 hr S

end ECDLP.R1147
