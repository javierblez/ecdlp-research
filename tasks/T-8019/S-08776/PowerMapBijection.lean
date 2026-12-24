import Mathlib

/-!
# T-8019 companion: coprime power-map bijection in prime fields `ZMod p`

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, or custom syntax).  For prime `p`, positive
`k` with `Nat.Coprime k (p - 1)`:

1. `powMap_injective`: `x ↦ x^k` is injective on `ZMod p`;
2. `powMap_surjective` and `powMap_bijective`: `x ↦ x^k` is bijective;
3. `exists_unique_pow_root`: every `a : ZMod p` has a unique `k`-th root;
4. `pow_zero_fixed`: `0^k = 0`;
5. `sum_pow_reindex`: for every additive commutative monoid `M` and
   `f : ZMod p → M`, `∑ x, f (x^k) = ∑ y, f y`.
-/

namespace PowerMapBijection

section PrimeField

variable {p : ℕ} [Fact p.Prime]

/-- **Injectivity of the coprime power map**: if `0 < k` and
`Nat.Coprime k (p - 1)`, then `x ↦ x^k` is injective on `ZMod p`. -/
theorem powMap_injective (k : ℕ) (hk0 : 0 < k)
    (hcop : Nat.Coprime k (p - 1)) :
    Function.Injective (fun x : ZMod p => x ^ k) := by
  intro x y hxy
  dsimp only at hxy
  by_cases hx : x = 0
  · subst x
    rw [zero_pow hk0.ne'] at hxy
    exact ((pow_eq_zero_iff hk0.ne').mp hxy.symm).symm
  · by_cases hy : y = 0
    · subst y
      rw [zero_pow hk0.ne'] at hxy
      have hxpow : x ^ k = 0 := hxy
      exact (hx ((pow_eq_zero_iff hk0.ne').mp hxpow)).elim
    · have ht_ne : x * y⁻¹ ≠ 0 := mul_ne_zero hx (inv_ne_zero hy)
      have htpow : (x * y⁻¹) ^ k = 1 := by
        rw [mul_pow, inv_pow, hxy]
        exact mul_inv_cancel₀ (pow_ne_zero k hy)
      have hdk : orderOf (x * y⁻¹) ∣ k :=
        orderOf_dvd_of_pow_eq_one htpow
      have hdp1 : orderOf (x * y⁻¹) ∣ p - 1 :=
        orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one ht_ne)
      have hord1 : orderOf (x * y⁻¹) = 1 :=
        Nat.eq_one_of_dvd_coprimes hcop hdk hdp1
      have ht1 : x * y⁻¹ = 1 := orderOf_eq_one_iff.mp hord1
      calc
        x = x * 1 := by rw [mul_one]
        _ = x * (y⁻¹ * y) := by rw [inv_mul_cancel₀ hy]
        _ = (x * y⁻¹) * y := by rw [mul_assoc]
        _ = 1 * y := by rw [ht1]
        _ = y := by rw [one_mul]

/-- **Surjectivity of the coprime power map**: every `a : ZMod p` has a
`k`-th root when `0 < k` and `Nat.Coprime k (p - 1)`. -/
theorem powMap_surjective (k : ℕ) (hk0 : 0 < k)
    (hcop : Nat.Coprime k (p - 1)) :
    Function.Surjective (fun x : ZMod p => x ^ k) := by
  intro a
  by_cases ha : a = 0
  · refine ⟨0, ?_⟩
    dsimp only
    rw [ha, zero_pow hk0.ne']
  · have hord_dvd : orderOf a ∣ p - 1 :=
      orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one ha)
    have hcop_ord : Nat.Coprime k (orderOf a) :=
      Nat.Coprime.coprime_dvd_right hord_dvd hcop
    obtain ⟨m, hm⟩ :=
      exists_pow_eq_self_of_coprime (x := a) (n := k) hcop_ord
    refine ⟨a ^ m, ?_⟩
    calc
      (a ^ m) ^ k = a ^ (m * k) := by rw [pow_mul]
      _ = a ^ (k * m) := by rw [Nat.mul_comm]
      _ = (a ^ k) ^ m := by rw [pow_mul]
      _ = a := hm

/-- **Bijectivity of the coprime power map** on `ZMod p`. -/
theorem powMap_bijective (k : ℕ) (hk0 : 0 < k)
    (hcop : Nat.Coprime k (p - 1)) :
    Function.Bijective (fun x : ZMod p => x ^ k) :=
  ⟨powMap_injective k hk0 hcop, powMap_surjective k hk0 hcop⟩

/-- **Existence and uniqueness of `k`-th roots** in `ZMod p`. -/
theorem exists_unique_pow_root (k : ℕ) (hk0 : 0 < k)
    (hcop : Nat.Coprime k (p - 1)) (a : ZMod p) :
    ∃! x : ZMod p, x ^ k = a := by
  have hbj := powMap_bijective (p := p) k hk0 hcop
  obtain ⟨x, hx⟩ := hbj.surjective a
  have hx2 : x ^ k = a := hx
  refine ⟨x, hx2, ?_⟩
  intro y hy
  apply hbj.injective
  change y ^ k = x ^ k
  rw [hy, hx2]

/-- **Zero fixed point**: `0^k = 0` for every positive `k`. -/
theorem pow_zero_fixed (k : ℕ) (hk0 : 0 < k) :
    (0 : ZMod p) ^ k = 0 :=
  zero_pow hk0.ne'

section SumReindex

variable {M : Type*} [AddCommMonoid M]

/-- **Sum reindexing under the coprime power map**: for any additive
commutative monoid values `f`, `∑ x, f (x^k) = ∑ y, f y`. -/
theorem sum_pow_reindex (k : ℕ) (hk0 : 0 < k)
    (hcop : Nat.Coprime k (p - 1)) (f : ZMod p → M) :
    (∑ x : ZMod p, f (x ^ k)) = ∑ y : ZMod p, f y := by
  let e : ZMod p ≃ ZMod p :=
    Equiv.ofBijective (fun x : ZMod p => x ^ k)
      (powMap_bijective (p := p) k hk0 hcop)
  exact Fintype.sum_equiv e (fun x => f (x ^ k)) f (fun x => by simp [e])

end SumReindex

end PrimeField

end PowerMapBijection
