import Mathlib.Tactic

/-!
# Tate Pairing Final Exponentiation, Cyclotomic Embedding, and Denominator Elimination (D-02)

Original Lean 4 + Mathlib formalization of the exact group-theoretic and
arithmetic identities governing the final exponentiation `f ↦ f^((q^k - 1)/r)`
and denominator elimination in Tate and Ate pairings:

1. `final_exp_kills_rth_powers`: in any finite `CommGroup G` with `r ∣ Fintype.card G`,
   setting `e = Fintype.card G / r`, every `r`-th power satisfies `(x ^ r) ^ e = 1`.
2. `final_exp_maps_into_mu_r`: for every `x : G`, `(x ^ e) ^ r = 1` (image lies in `μ_r`).
3. `final_exp_coset_invariance`: `(x * y ^ r) ^ e = x ^ e`, proving independence of
   the coset representative in `G / G^r`.
4. `final_exp_order_on_mu_r`: for any `z` with `z ^ r = 1`, if `Nat.Coprime e r`
   (i.e. `r^2 ∤ Fintype.card G`), then `z ^ e = 1 ↔ z = 1` (injectivity on `μ_r`).
5. `embedding_degree_minimal`: for `q : ℕ` coprime to `r` (`r > 1`), let
   `k = orderOf (q : ZMod r)`. Then `r ∣ q ^ k - 1`, and for all `0 < d < k`,
   `¬ (r ∣ q ^ d - 1)`.
6. `even_k_denominator_elimination`: for even embedding degree `k = 2 * m`,
   `q ^ (2 * m) - 1 = (q ^ m - 1) * (q ^ m + 1)`, and any element `x` fixed by the
   half-Frobenius (`x ^ (q ^ m) = x`, `x ≠ 0` in a field) satisfies `x ^ (q ^ m - 1) = 1`,
   hence `x ^ ((q ^ (2 * m) - 1) / r) = 1` whenever `r ∣ q ^ m + 1`!
-/

namespace TatePairingFinalExp

/-- **1. Final exponentiation kills all `r`-th powers** in a finite commutative group. -/
theorem final_exp_kills_rth_powers {G : Type*} [CommGroup G] [Fintype G]
    {r : ℕ} (hr : r ∣ Fintype.card G) (x : G) :
    (x ^ r) ^ (Fintype.card G / r) = 1 := by
  rw [← pow_mul, Nat.mul_div_cancel' hr, pow_card_eq_one]

/-- **2. Final exponentiation maps into the `r`-th roots of unity `μ_r`**. -/
theorem final_exp_maps_into_mu_r {G : Type*} [CommGroup G] [Fintype G]
    {r : ℕ} (hr : r ∣ Fintype.card G) (x : G) :
    (x ^ (Fintype.card G / r)) ^ r = 1 := by
  rw [← pow_mul, Nat.div_mul_cancel hr, pow_card_eq_one]

/-- **3. Coset invariance**: multiplying by any `r`-th power leaves `x ^ e` unchanged. -/
theorem final_exp_coset_invariance {G : Type*} [CommGroup G] [Fintype G]
    {r : ℕ} (hr : r ∣ Fintype.card G) (x y : G) :
    (x * y ^ r) ^ (Fintype.card G / r) = x ^ (Fintype.card G / r) := by
  rw [mul_pow, final_exp_kills_rth_powers hr y, mul_one]

/-- **4. Injectivity on `μ_r` when `gcd(e, r) = 1` (`r^2 ∤ |G|`)**. -/
theorem final_exp_injective_on_mu_r {G : Type*} [CommGroup G]
    {r e : ℕ} (hcop : Nat.Coprime e r) {z : G} (hzr : z ^ r = 1) :
    z ^ e = 1 ↔ z = 1 := by
  constructor
  · intro hze
    have hord_e : orderOf z ∣ e := orderOf_dvd_iff_pow_eq_one.mpr hze
    have hord_r : orderOf z ∣ r := orderOf_dvd_iff_pow_eq_one.mpr hzr
    have h1 : orderOf z ∣ Nat.gcd e r := Nat.dvd_gcd hord_e hord_r
    rw [hcop.gcd_eq_one] at h1
    exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one h1)
  · intro hz; simp [hz]

/-- **5. Embedding degree `k = orderOf (q : ZMod r)` is minimal with `r ∣ q^k - 1`**. -/
theorem embedding_degree_minimal {q r : ℕ} (hr : 1 < r) (hq : q ≥ 1) :
    let k := orderOf (q : ZMod r)
    (r ∣ q ^ k - 1) ∧ ∀ d : ℕ, 0 < d → d < k → ¬ (r ∣ q ^ d - 1) := by
  intro k
  have hpow : ∀ n : ℕ, (r ∣ q ^ n - 1) ↔ ((q : ZMod r) ^ n = 1) := by
    intro n
    have h1le : 1 ≤ q ^ n := Nat.one_le_pow n q hq
    constructor
    · intro hdvd
      have hz : ((q ^ n - 1 : ℕ) : ZMod r) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
      rw [Nat.cast_sub h1le, Nat.cast_pow, Nat.cast_one] at hz
      exact sub_eq_zero.mp hz
    · intro heq
      have hz : ((q ^ n - 1 : ℕ) : ZMod r) = 0 := by
        rw [Nat.cast_sub h1le, Nat.cast_pow, Nat.cast_one, heq, sub_self]
      exact (ZMod.natCast_eq_zero_iff _ _).mp hz
  refine ⟨(hpow k).mpr (pow_orderOf_eq_one _), ?_⟩
  intro d hd0 hdk hdvd
  have hzd : (q : ZMod r) ^ d = 1 := (hpow d).mp hdvd
  have hkd : k ∣ d := orderOf_dvd_iff_pow_eq_one.mpr hzd
  exact Nat.not_lt.mpr (Nat.le_of_dvd hd0 hkd) hdk

/-- **6. Even-embedding-degree denominator elimination**:
when `r ∣ q^m + 1`, every nonzero element `x` fixed by `x ↦ x^(q^m)` is killed by
the final exponent `(q^(2*m) - 1) / r`. -/
theorem even_k_denominator_elimination {F : Type*} [Field F]
    {q m r : ℕ} (hq : 1 ≤ q) (hr : r ∣ q ^ m + 1)
    {x : F} (hx0 : x ≠ 0) (hfix : x ^ (q ^ m) = x) :
    x ^ ((q ^ (2 * m) - 1) / r) = 1 := by
  have hqm_pos : 1 ≤ q ^ m := Nat.one_le_pow m q hq
  have hfact : q ^ (2 * m) - 1 = (q ^ m - 1) * (q ^ m + 1) := by
    have hsq : q ^ (2 * m) = (q ^ m) ^ 2 := by rw [← pow_mul, mul_comm 2 m]
    rw [hsq]
    zify [hqm_pos, Nat.one_le_pow 2 (q ^ m) hqm_pos]
    ring
  have hdiv : (q ^ (2 * m) - 1) / r = (q ^ m - 1) * ((q ^ m + 1) / r) := by
    rw [hfact, Nat.mul_div_assoc _ hr]
  have hx1 : x ^ (q ^ m - 1) = 1 := by
    have : x ^ (q ^ m - 1) * x = 1 * x := by
      rw [one_mul, ← pow_succ, Nat.sub_add_cancel hqm_pos, hfix]
    exact mul_right_cancel₀ hx0 this
  rw [hdiv, pow_mul, hx1, one_pow]

end TatePairingFinalExp
