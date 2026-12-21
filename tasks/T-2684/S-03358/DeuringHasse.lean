import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic

/-!
# Deuring (1941) Supersingularity Criterion & Hasse Invariant `H_p(λ)`

Standalone Lean 4 + Mathlib formalization for T-2684 (D-02), building on
S-03334 (classical modular polynomials `Φ₂` and `Φ₃` at `j = 0` and `j = 1728`).

Formalizes over `ZMod p` for odd primes `p` (and `p ≥ 5` for the short-Weierstrass
Deuring criteria):
1. Explicit Legendre-form Hasse invariant polynomial:
   `H_p(λ) = ∑_{i=0}^{(p-1)/2} C((p-1)/2, i)^2 * λ^i`,
   exact coefficient formula, exact degree `(p - 1) / 2`, monicity, coefficient
   symmetry `coeff H_p (m - i) = coeff H_p i`, and exact reflection symmetry
   `λ^((p-1)/2) * H_p(λ⁻¹) = H_p(λ)` for all nonzero `λ ∈ ZMod p`.
2. Exact Legendre `j = 1728` supersingularity at `λ = -1`:
   `H_p(-1) = 0` in `ZMod p` for every prime `p ≡ 3 (mod 4)`.
3. Exact short-Weierstrass `j = 0` (`y^2 = x^3 + b`, `b ≠ 0`) Deuring criterion:
   for prime `p ≥ 5`, `coeff ((X^3 + C b)^((p-1)/2)) (p - 1) = 0 ↔ p % 3 = 2`,
   together with the explicit closed form when `p % 3 = 1`.
4. Exact short-Weierstrass `j = 1728` (`y^2 = x^3 + a*X`, `a ≠ 0`) Deuring criterion:
   for prime `p ≥ 5`, `coeff ((X^3 + C a * X)^((p-1)/2)) (p - 1) = 0 ↔ p % 4 = 3`,
   together with the explicit closed form when `p % 4 = 1`.

Strictly uses only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
No `o(√r)` or wall-clock claims are made.
-/

namespace DeuringHasse

open Polynomial Finset

/-! ## Helper: binomial non-vanishing modulo a prime `p` for `k ≤ m < p` -/

private lemma prime_not_dvd_factorial {p m : ℕ} (hp : p.Prime) (hmp : m < p) :
    ¬ (p ∣ m.factorial) := by
  induction m with
  | zero =>
    intro h
    exact absurd (Nat.le_of_dvd (by norm_num) h) (not_le_of_gt hp.one_lt)
  | succ m ih =>
    intro hdvd
    rw [Nat.factorial_succ] at hdvd
    rcases hp.dvd_mul.mp hdvd with h1 | h2
    · exact absurd (Nat.le_of_dvd (by omega) h1) (not_le_of_gt hmp)
    · exact ih (by omega) h2

lemma choose_natCast_ne_zero_of_lt {p m k : ℕ} [Fact p.Prime] (hkm : k ≤ m) (hmp : m < p) :
    ((m.choose k : ℕ) : ZMod p) ≠ 0 := by
  have hp : p.Prime := Fact.out
  intro hzero
  have hdvd : p ∣ m.choose k := (ZMod.natCast_eq_zero_iff (m.choose k) p).mp hzero
  have hfac_eq : m.choose k * k.factorial * (m - k).factorial = m.factorial := by
    have := Nat.choose_mul_factorial_mul_factorial hkm
    simpa [mul_assoc] using this
  have hdvd_fac : p ∣ m.factorial := by
    rw [← hfac_eq]
    exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hdvd _) _
  exact prime_not_dvd_factorial hp hmp hdvd_fac

lemma two_ne_zero_zmod_odd {p : ℕ} [Fact p.Prime] (hodd : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  have hp : p.Prime := Fact.out
  intro h2
  have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2
  rcases Nat.prime_two.eq_one_or_self_of_dvd p hdvd with h1 | h2'
  · exact absurd h1 hp.ne_one
  · exact hodd h2'

/-! ## Part 1: Legendre-form Hasse invariant `H_p(λ)` -/

/-- Explicit Legendre-form Hasse invariant polynomial
    `H_p(λ) = ∑_{i=0}^{(p-1)/2} C((p-1)/2, i)^2 * λ^i` over `ZMod p`. -/
noncomputable def hassePoly (p : ℕ) : Polynomial (ZMod p) :=
  ∑ i ∈ range ((p - 1) / 2 + 1),
    C (((((p - 1) / 2).choose i : ℕ) : ZMod p) ^ 2) * X ^ i

/-- Exact coefficient formula for `hassePoly p`. -/
theorem hassePoly_coeff (p i : ℕ) :
    (hassePoly p).coeff i =
      if i ≤ (p - 1) / 2 then ((((p - 1) / 2).choose i : ℕ) : ZMod p) ^ 2 else 0 := by
  unfold hassePoly
  rw [← lcoeff_apply, map_sum]
  simp_rw [lcoeff_apply, coeff_C_mul, coeff_X_pow]
  by_cases hi : i ≤ (p - 1) / 2
  · rw [ite_eq_left hi]
    have hmem : i ∈ range ((p - 1) / 2 + 1) := mem_range.mpr (by omega)
    rw [sum_eq_single i]
    · simp
    · intro j _ hji
      simp [Ne.symm hji]
    · intro hnot; exact absurd hmem hnot
  · rw [ite_eq_right hi]
    refine sum_eq_zero ?_
    intro j hj
    have hlt : j < (p - 1) / 2 + 1 := mem_range.mp hj
    have hne : i ≠ j := by omega
    simp [hne]

/-- Leading coefficient at index `m = (p - 1) / 2` equals `1`. -/
theorem hassePoly_coeff_top (p : ℕ) :
    (hassePoly p).coeff ((p - 1) / 2) = 1 := by
  rw [hassePoly_coeff, ite_eq_left le_rfl, Nat.choose_self]
  simp

/-- Exact degree of `hassePoly p`: `natDegree (hassePoly p) = (p - 1) / 2` for any prime `p`. -/
theorem hassePoly_natDegree (p : ℕ) [Fact p.Prime] :
    (hassePoly p).natDegree = (p - 1) / 2 := by
  have hp : p.Prime := Fact.out
  have : Nontrivial (ZMod p) := ZMod.nontrivial_iff.mpr hp.ne_one
  refine le_antisymm ?_ ?_
  · refine natDegree_le_iff_coeff_eq_zero.mpr ?_
    intro n hn
    rw [hassePoly_coeff, ite_eq_right (not_le_of_gt hn)]
  · refine le_natDegree_of_ne_zero ?_
    rw [hassePoly_coeff_top]
    exact one_ne_zero

/-- `hassePoly p` is monic for every prime `p`. -/
theorem hassePoly_monic (p : ℕ) [Fact p.Prime] :
    (hassePoly p).Monic := by
  rw [Monic, leadingCoeff, hassePoly_natDegree p, hassePoly_coeff_top p]

/-- Exact coefficient symmetry: `coeff H_p (m - i) = coeff H_p i` for `i ≤ m = (p - 1) / 2`. -/
theorem hassePoly_coeff_symm (p i : ℕ) (hi : i ≤ (p - 1) / 2) :
    (hassePoly p).coeff ((p - 1) / 2 - i) = (hassePoly p).coeff i := by
  rw [hassePoly_coeff, hassePoly_coeff, ite_eq_left (Nat.sub_le _ _), ite_eq_left hi,
      Nat.choose_symm hi]

/-- Evaluation formula for `hassePoly p` at `lam : ZMod p`. -/
theorem hassePoly_eval (p : ℕ) (lam : ZMod p) :
    (hassePoly p).eval lam =
      ∑ i ∈ range ((p - 1) / 2 + 1),
        ((((p - 1) / 2).choose i : ℕ) : ZMod p) ^ 2 * lam ^ i := by
  unfold hassePoly
  rw [← coe_evalRingHom, map_sum]
  refine sum_congr rfl ?_
  intro i _
  simp [coe_evalRingHom, eval_mul, eval_pow, eval_X]

/-- Exact functional / reflection symmetry:
    `lam ^ ((p - 1) / 2) * H_p(lam⁻¹) = H_p(lam)` for every nonzero `lam ∈ ZMod p`. -/
theorem hassePoly_reflection (p : ℕ) [Fact p.Prime] (lam : ZMod p) (hlam : lam ≠ 0) :
    lam ^ ((p - 1) / 2) * (hassePoly p).eval lam⁻¹ = (hassePoly p).eval lam := by
  set m := (p - 1) / 2
  rw [hassePoly_eval, hassePoly_eval, mul_sum]
  have hterm :
      ∑ i ∈ range (m + 1), lam ^ m * ((m.choose i : ZMod p) ^ 2 * lam⁻¹ ^ i) =
      ∑ i ∈ range (m + 1), (m.choose i : ZMod p) ^ 2 * lam ^ (m - i) := by
    refine sum_congr rfl ?_
    intro i hi
    have him : i ≤ m := by
      have := mem_range.mp hi; omega
    have hpow : lam ^ m * lam⁻¹ ^ i = lam ^ (m - i) := by
      have hsplit : lam ^ m = lam ^ (m - i) * lam ^ i := by
        rw [← pow_add, Nat.sub_add_cancel him]
      rw [hsplit, mul_assoc, ← mul_pow, mul_inv_cancel₀ hlam, one_pow, mul_one]
    calc
      lam ^ m * ((m.choose i : ZMod p) ^ 2 * lam⁻¹ ^ i)
        = (m.choose i : ZMod p) ^ 2 * (lam ^ m * lam⁻¹ ^ i) := by ring
      _ = (m.choose i : ZMod p) ^ 2 * lam ^ (m - i) := by rw [hpow]
  rw [hterm]
  have href := Finset.sum_range_reflect (fun i => (m.choose i : ZMod p) ^ 2 * lam ^ i) (m + 1)
  calc
    ∑ i ∈ range (m + 1), (m.choose i : ZMod p) ^ 2 * lam ^ (m - i)
      = ∑ i ∈ range (m + 1), (m.choose (m - i) : ZMod p) ^ 2 * lam ^ (m - i) := by
        refine sum_congr rfl ?_
        intro i hi
        have him : i ≤ m := by have := mem_range.mp hi; omega
        rw [Nat.choose_symm him]
    _ = ∑ i ∈ range (m + 1), (m.choose i : ZMod p) ^ 2 * lam ^ i := by
        simpa [Nat.add_sub_cancel] using href

/-! ## Part 2: Legendre `j = 1728` supersingularity at `λ = -1` for `p ≡ 3 (mod 4)` -/

/-- For every prime `p ≡ 3 (mod 4)`, `H_p(-1) = 0` in `ZMod p`. -/
theorem hassePoly_eval_neg_one_eq_zero (p : ℕ) [Fact p.Prime] (hp3 : p % 4 = 3) :
    (hassePoly p).eval (-1) = 0 := by
  have hodd : p ≠ 2 := by omega
  have hneg_ne : (-1 : ZMod p) ≠ 0 := by
    have : Nontrivial (ZMod p) := ZMod.nontrivial_iff.mpr (Fact.out : p.Prime).ne_one
    exact neg_ne_zero.mpr one_ne_zero
  have href := hassePoly_reflection p (-1) hneg_ne
  rw [inv_neg, inv_one] at href
  have hm_odd : Odd ((p - 1) / 2) := by
    refine ⟨p / 4, ?_⟩
    omega
  rw [hm_odd.neg_one_pow] at href
  have h2zero : (2 : ZMod p) * (hassePoly p).eval (-1) = 0 := by
    linear_combination -href
  exact (mul_eq_zero.mp h2zero).resolve_left (two_ne_zero_zmod_odd hodd)

/-! ## Part 3: Short-Weierstrass `j = 0` (`y^2 = x^3 + b`) Deuring criterion -/

/-- Exact coefficient of `X ^ (p - 1)` in `(X ^ 3 + C b) ^ ((p - 1) / 2)` over `ZMod p`. -/
theorem coeff_j0_formula (p : ℕ) (b : ZMod p) :
    ((X ^ 3 + C b : Polynomial (ZMod p)) ^ ((p - 1) / 2)).coeff (p - 1) =
      if 3 ∣ p - 1 then
        ((((p - 1) / 2).choose ((p - 1) / 3) : ℕ) : ZMod p) *
          b ^ ((p - 1) / 2 - (p - 1) / 3)
      else 0 := by
  set m := (p - 1) / 2
  rw [add_pow, ← lcoeff_apply, map_sum]
  simp_rw [lcoeff_apply]
  have hsimp : ∀ k : ℕ,
      (((X ^ 3 : Polynomial (ZMod p)) ^ k * (C b) ^ (m - k) * ((m.choose k : ℕ) : Polynomial (ZMod p)))).coeff (p - 1) =
      if 3 * k = p - 1 then ((m.choose k : ℕ) : ZMod p) * b ^ (m - k) else 0 := by
    intro k
    have hpow : (X ^ 3 : Polynomial (ZMod p)) ^ k * (C b) ^ (m - k) *
          ((m.choose k : ℕ) : Polynomial (ZMod p)) =
        C (((m.choose k : ℕ) : ZMod p) * b ^ (m - k)) * X ^ (3 * k) := by
      rw [← pow_mul, ← C_pow, ← C_eq_natCast, map_mul]
      ring
    rw [hpow, coeff_C_mul, coeff_X_pow]
    by_cases h : p - 1 = 3 * k
    · rw [ite_eq_left h, ite_eq_left h.symm, mul_one]
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h), mul_zero]
  simp_rw [hsimp]
  by_cases hdvd : 3 ∣ p - 1
  · rw [ite_eq_left hdvd]
    set k0 := (p - 1) / 3
    have hk0_mul : 3 * k0 = p - 1 := Nat.mul_div_cancel' hdvd
    have hk0_le : k0 ≤ m := by omega
    have hk0_mem : k0 ∈ range (m + 1) := mem_range.mpr (by omega)
    rw [sum_eq_single k0]
    · rw [ite_eq_left hk0_mul]
    · intro k _ hk_ne
      have hne : 3 * k ≠ p - 1 := by omega
      rw [ite_eq_right hne]
    · intro hnot; exact absurd hk0_mem hnot
  · rw [ite_eq_right hdvd]
    refine sum_eq_zero ?_
    intro k _
    have hne : 3 * k ≠ p - 1 := by
      intro heq
      exact hdvd ⟨k, heq.symm⟩
    rw [ite_eq_right hne]

/-- Deuring's `j = 0` criterion for every prime `p ≥ 5` and `b ≠ 0` in `ZMod p`:
    the Hasse invariant `coeff ((X^3 + C b)^((p-1)/2)) (p - 1)` vanishes iff `p ≡ 2 (mod 3)`. -/
theorem deuring_j0_iff (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) (b : ZMod p) (hb : b ≠ 0) :
    ((X ^ 3 + C b : Polynomial (ZMod p)) ^ ((p - 1) / 2)).coeff (p - 1) = 0 ↔
      p % 3 = 2 := by
  have hp : p.Prime := Fact.out
  have hmod_cases : p % 3 = 1 ∨ p % 3 = 2 := by
    have hne0 : p % 3 ≠ 0 := by
      intro h0
      have hdvd : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
      rcases hp.eq_one_or_self_of_dvd 3 hdvd with h1 | h3 <;> omega
    omega
  rw [coeff_j0_formula p b]
  rcases hmod_cases with h1 | h2
  · have hdvd : 3 ∣ p - 1 := by omega
    rw [ite_eq_left hdvd]
    constructor
    · intro hzero
      exfalso
      have hch_ne : ((((p - 1) / 2).choose ((p - 1) / 3) : ℕ) : ZMod p) ≠ 0 :=
        choose_natCast_ne_zero_of_lt (by omega) (by omega)
      have hb_ne : b ^ ((p - 1) / 2 - (p - 1) / 3) ≠ 0 := pow_ne_zero _ hb
      exact mul_ne_zero hch_ne hb_ne hzero
    · intro h2'; omega
  · have hndvd : ¬ (3 ∣ p - 1) := by omega
    rw [ite_eq_right hndvd]
    exact ⟨fun _ => h2, fun _ => rfl⟩

/-! ## Part 4: Short-Weierstrass `j = 1728` (`y^2 = x^3 + a*X`) Deuring criterion -/

/-- Exact coefficient of `X ^ (p - 1)` in `(X ^ 3 + C a * X) ^ ((p - 1) / 2)` over `ZMod p`. -/
theorem coeff_j1728_formula (p : ℕ) (hodd : p % 2 = 1) (a : ZMod p) :
    ((X ^ 3 + C a * X : Polynomial (ZMod p)) ^ ((p - 1) / 2)).coeff (p - 1) =
      if 4 ∣ p - 1 then
        ((((p - 1) / 2).choose ((p - 1) / 4) : ℕ) : ZMod p) *
          a ^ ((p - 1) / 2 - (p - 1) / 4)
      else 0 := by
  set m := (p - 1) / 2
  have h2m : 2 * m = p - 1 := by omega
  rw [add_pow, ← lcoeff_apply, map_sum]
  simp_rw [lcoeff_apply]
  have hsimp : ∀ k ∈ range (m + 1),
      (((X ^ 3 : Polynomial (ZMod p)) ^ k * (C a * X) ^ (m - k) * ((m.choose k : ℕ) : Polynomial (ZMod p)))).coeff (p - 1) =
      if 2 * k = m then ((m.choose k : ℕ) : ZMod p) * a ^ (m - k) else 0 := by
    intro k hk
    have hkm : k ≤ m := by have := mem_range.mp hk; omega
    have hpow : (X ^ 3 : Polynomial (ZMod p)) ^ k * (C a * X) ^ (m - k) *
          ((m.choose k : ℕ) : Polynomial (ZMod p)) =
        C (((m.choose k : ℕ) : ZMod p) * a ^ (m - k)) * X ^ (m + 2 * k) := by
      have hexp : 3 * k + (m - k) = m + 2 * k := by omega
      calc
        (X ^ 3 : Polynomial (ZMod p)) ^ k * (C a * X) ^ (m - k) *
            ((m.choose k : ℕ) : Polynomial (ZMod p))
          = C (((m.choose k : ℕ) : ZMod p) * a ^ (m - k)) * (X ^ (3 * k) * X ^ (m - k)) := by
            rw [mul_pow, ← pow_mul, ← C_pow, ← C_eq_natCast, map_mul]
            ring
        _ = C (((m.choose k : ℕ) : ZMod p) * a ^ (m - k)) * X ^ (m + 2 * k) := by
            rw [← pow_add, hexp]
    rw [hpow, coeff_C_mul, coeff_X_pow]
    by_cases h : 2 * k = m
    · rw [ite_eq_left (by omega), ite_eq_left h, mul_one]
    · rw [ite_eq_right (by omega), ite_eq_right h, mul_zero]
  rw [sum_congr rfl hsimp]
  by_cases hdvd : 4 ∣ p - 1
  · rw [ite_eq_left hdvd]
    set k0 := (p - 1) / 4
    have hk0_eq : 2 * k0 = m := by omega
    have hk0_mem : k0 ∈ range (m + 1) := mem_range.mpr (by omega)
    rw [sum_eq_single k0]
    · rw [ite_eq_left hk0_eq]
    · intro k _ hk_ne
      have hne : 2 * k ≠ m := by omega
      rw [ite_eq_right hne]
    · intro hnot; exact absurd hk0_mem hnot
  · rw [ite_eq_right hdvd]
    refine sum_eq_zero ?_
    intro k _
    have hne : 2 * k ≠ m := by omega
    rw [ite_eq_right hne]

/-- Deuring's `j = 1728` criterion for every prime `p ≥ 5` and `a ≠ 0` in `ZMod p`:
    the Hasse invariant `coeff ((X^3 + C a * X)^((p-1)/2)) (p - 1)` vanishes iff `p ≡ 3 (mod 4)`. -/
theorem deuring_j1728_iff (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p) (a : ZMod p) (ha : a ≠ 0) :
    ((X ^ 3 + C a * X : Polynomial (ZMod p)) ^ ((p - 1) / 2)).coeff (p - 1) = 0 ↔
      p % 4 = 3 := by
  have hp : p.Prime := Fact.out
  have hodd : p % 2 = 1 := by
    have hne0 : p % 2 ≠ 0 := by
      intro h0
      have hdvd : 2 ∣ p := Nat.dvd_of_mod_eq_zero h0
      rcases hp.eq_one_or_self_of_dvd 2 hdvd with h1 | h2 <;> omega
    omega
  rw [coeff_j1728_formula p hodd a]
  by_cases h1 : p % 4 = 1
  · have hdvd : 4 ∣ p - 1 := by omega
    rw [ite_eq_left hdvd]
    constructor
    · intro hzero
      exfalso
      have hch_ne : ((((p - 1) / 2).choose ((p - 1) / 4) : ℕ) : ZMod p) ≠ 0 :=
        choose_natCast_ne_zero_of_lt (by omega) (by omega)
      have ha_ne : a ^ ((p - 1) / 2 - (p - 1) / 4) ≠ 0 := pow_ne_zero _ ha
      exact mul_ne_zero hch_ne ha_ne hzero
    · intro h3; omega
  · have h3 : p % 4 = 3 := by omega
    have hndvd : ¬ (4 ∣ p - 1) := by omega
    rw [ite_eq_right hndvd]
    exact ⟨fun _ => h3, fun _ => rfl⟩

end DeuringHasse
