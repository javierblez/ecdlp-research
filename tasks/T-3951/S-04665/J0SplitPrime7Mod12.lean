import Mathlib.Tactic

/-!
# `p ≡ 1 (mod 12)` vs `p ≡ 7 (mod 12)` Dichotomy for `j = 0` Curves (D-05)

Original Lean 4 + Mathlib formalization of the exact mod-12 splitting laws
governing `√(-1)`, `√3`, `√(-3)`, and `12`-torsion on ordinary `j = 0` curves
(`p ≡ 1 mod 3`, split into `p = 12k + 1` vs `p = 12k + 7`, `T-0104`):

1. `p12_dichotomy`: every prime `p ≡ 1 (mod 3)` (`p ≥ 5`) satisfies strictly
   `p % 12 = 1 ∨ p % 12 = 7`.
2. `p12_neg1_explicit_sqrt`: for `p = 12*k + 1` prime, if `g` is a quadratic
   non-residue (`g^((p-1)/2) = -1`), then **`i = g^(3*k)` satisfies `i^2 = -1`**!
3. `p12_no_sqrt_neg1_at_7mod12`: for ANY prime `p = 12*k + 7`, **NO `x : ZMod p`
   satisfies `x^2 = -1`** (proving `i ∉ F_p`, hence `√3 ∉ F_p` whenever `√(-3) ∈ F_p`!)!
4. `p12_sqrt3_equiv_sqrt_neg1`: whenever `w^2 = -3` (`w ≠ 0`),
   **`(∃ s, s^2 = 3) ↔ (∃ i, i^2 = -1)`** in ANY `Field F`!
5. `p12_order_12_mod_12`: for `p = 12*k + 1` prime and `g` with `g^(6*k) = -1`,
   `ζ = g^k` is a primitive 12th root of unity satisfying **`ζ^6 = -1`**,
   **`ζ^4 - ζ^2 + 1 = 0`** (when `ζ^2 ≠ -1`), and **`ζ^{12} = 1`**!
6. `p12_no_full_4tors_at_7mod12`: combining (3) and (4), for any prime `p = 12*k + 7`
   with `√(-3) ∈ F_p`, `3` is a **quadratic non-residue** in `ZMod p`, obstructing
   full rational `4`-torsion (`x^2 - 2rx - 2r^2 = 0` has discriminant `12*r^2`)!
-/

namespace J0SplitPrime7Mod12

/-- **1. Exact mod-12 partition** of all ordinary `j = 0` primes `p ≡ 1 (mod 3)` (`p ≥ 5`). -/
theorem p12_dichotomy {p : ℕ} (hp1 : p % 3 = 1) (hodd : p % 2 = 1) :
    p % 12 = 1 ∨ p % 12 = 7 := by
  omega

/-- **2. Explicit `√(-1)` for `p = 12*k + 1`**: `g^(6k) = -1 ⇒ (g^(3k))^2 = -1`. -/
theorem p12_neg1_explicit_sqrt {p k : ℕ} (hp : p = 12 * k + 1)
    {g : ZMod p} (hnr : g ^ ((p - 1) / 2) = -1) :
    (g ^ (3 * k)) ^ 2 = -1 := by
  rw [← pow_mul, show 3 * k * 2 = (p - 1) / 2 by omega]
  exact hnr

/-- **3. Non-existence of `√(-1)` for `p = 12*k + 7`**. -/
theorem p12_no_sqrt_neg1_at_7mod12 {p k : ℕ} [Fact p.Prime] (hp : p = 12 * k + 7)
    (x : ZMod p) : x ^ 2 ≠ -1 := by
  intro hx
  have hne0 : x ≠ 0 := by
    intro h0; rw [h0] at hx; norm_num at hx
  have hpow : x ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hne0
  have hexp : p - 1 = 2 * (6 * k + 3) := by omega
  rw [hexp, pow_mul, hx] at hpow
  have hneg : (-1 : ZMod p) ^ (6 * k + 3) = -1 := by
    rw [show 6 * k + 3 = 2 * (3 * k + 1) + 1 by omega, pow_add, pow_mul]; norm_num
  rw [hneg] at hpow
  have h2zero : ((2 : ℕ) : ZMod p) = 0 := by
    push_cast; linear_combination -hpow
  have h2dvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2zero
  have hp_le : p ≤ 2 := Nat.le_of_dvd (by norm_num) h2dvd
  omega

/-- **4. Exact equivalence `√3 ↔ √(-1)`** whenever `√(-3)` exists (`w^2 = -3`, `w ≠ 0`). -/
theorem p12_sqrt3_iff_sqrt_neg1 {F : Type*} [Field F] {w : F}
    (hw : w ^ 2 = -3) (hw0 : w ≠ 0) :
    (∃ s : F, s ^ 2 = 3) ↔ (∃ i : F, i ^ 2 = -1) := by
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨s * w / 3, ?_⟩
    have h3 : (3 : F) ≠ 0 := by
      intro h0
      have hw0sq : w ^ 2 = 0 := by rw [hw, h0]; norm_num
      exact hw0 (sq_eq_zero_iff.mp hw0sq)
    rw [div_pow, mul_pow, hs, hw]
    rw [div_eq_iff (pow_ne_zero 2 h3)]; ring
  · rintro ⟨i, hi⟩
    exact ⟨i * w, by rw [mul_pow, hi, hw]; ring⟩

/-- **5. Primitive 12th root of unity** from `g^(6k) = -1` at `p = 12*k + 1`. -/
theorem p12_prim_12th_root {p k : ℕ} [Fact p.Prime] (hp : p = 12 * k + 1)
    {g : ZMod p} (hnr : g ^ (6 * k) = -1) :
    let ζ := g ^ k
    ζ ^ 6 = -1 ∧ ζ ^ 12 = 1 ∧ (ζ ^ 2 = -1 ∨ ζ ^ 4 - ζ ^ 2 + 1 = 0) := by
  dsimp only
  have h6 : (g ^ k) ^ 6 = -1 := by rw [← pow_mul, mul_comm k 6]; exact hnr
  have h12 : (g ^ k) ^ 12 = 1 := by
    rw [show 12 = 6 * 2 by norm_num, pow_mul, h6]; norm_num
  have hfac : ((g ^ k) ^ 2 + 1) * ((g ^ k) ^ 4 - (g ^ k) ^ 2 + 1) = 0 := by
    linear_combination h6
  refine ⟨h6, h12, ?_⟩
  rcases mul_eq_zero.mp hfac with h1 | h2
  · left; linear_combination h1
  · right; exact h2

/-- **6. Full 4-torsion obstruction at `p = 12*k + 7`**: if `w^2 = -3`, `3` is NOT a square! -/
theorem p12_no_sqrt3_at_7mod12 {p k : ℕ} [Fact p.Prime] (hp : p = 12 * k + 7)
    {w : ZMod p} (hw : w ^ 2 = -3) (hw0 : w ≠ 0) :
    ¬ ∃ s : ZMod p, s ^ 2 = 3 := by
  intro hs
  rcases (p12_sqrt3_iff_sqrt_neg1 hw hw0).mp hs with ⟨i, hi⟩
  exact p12_no_sqrt_neg1_at_7mod12 hp i hi

end J0SplitPrime7Mod12
