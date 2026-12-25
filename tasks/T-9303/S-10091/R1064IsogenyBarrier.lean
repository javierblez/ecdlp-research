import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic

namespace ECDLP.R1064.IsogenyBarrier

section AdditivePrimeSubgroupTransfer

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H]

/-- Prime-order preservation under any additive homomorphism `f : G →+ H`:
if `P` has prime additive order `r` and `f P ≠ 0`, then `addOrderOf (f P) = r`. -/
theorem addOrderOf_map_eq_prime
    (f : G →+ H) {P : G} {r : ℕ}
    (hr : Nat.Prime r)
    (hord : addOrderOf P = r)
    (hfP : f P ≠ 0) :
    addOrderOf (f P) = r := by
  have hr_zero : r • f P = 0 := by
    rw [← map_nsmul, ← hord, addOrderOf_nsmul_eq_zero, map_zero]
  have hdvd : addOrderOf (f P) ∣ r :=
    addOrderOf_dvd_of_nsmul_eq_zero hr_zero
  rcases (Nat.dvd_prime hr).mp hdvd with h1 | hEq
  · exfalso
    have h0 : addOrderOf (f P) • f P = 0 := addOrderOf_nsmul_eq_zero (f P)
    rw [h1, one_nsmul] at h0
    exact hfP h0
  · exact hEq

/-- Trivial kernel on the cyclic subgroup `⟨P⟩ = AddSubgroup.zmultiples P`:
any `Q ∈ ⟨P⟩` with `f Q = 0` must be `0`. -/
theorem ker_trivial_on_prime_subgroup
    (f : G →+ H) {P : G} {r : ℕ}
    (hr : Nat.Prime r)
    (hord : addOrderOf P = r)
    (hfP : f P ≠ 0)
    {Q : G} (hQ : Q ∈ AddSubgroup.zmultiples P) (hfQ : f Q = 0) :
    Q = 0 := by
  rcases AddSubgroup.mem_zmultiples_iff.mp hQ with ⟨k, rfl⟩
  have hmap_ord : addOrderOf (f P) = r := addOrderOf_map_eq_prime f hr hord hfP
  have hzk : k • f P = 0 := by
    rw [← map_zsmul]
    exact hfQ
  have hdvd : (r : ℤ) ∣ k := by
    rw [← hmap_ord]
    exact addOrderOf_dvd_iff_zsmul_eq_zero.mpr hzk
  rw [← hord] at hdvd
  exact addOrderOf_dvd_iff_zsmul_eq_zero.mp hdvd

/-- Injectivity of `f` restricted to the prime-order subgroup `⟨P⟩` (`Set.InjOn`). -/
theorem injOn_prime_subgroup
    (f : G →+ H) {P : G} {r : ℕ}
    (hr : Nat.Prime r)
    (hord : addOrderOf P = r)
    (hfP : f P ≠ 0) :
    Set.InjOn f (AddSubgroup.zmultiples P : Set G) := by
  intro Q1 hQ1 Q2 hQ2 hfeq
  have hdiff_mem : Q1 - Q2 ∈ AddSubgroup.zmultiples P :=
    (AddSubgroup.zmultiples P).sub_mem hQ1 hQ2
  have hdiff_zero : f (Q1 - Q2) = 0 := by
    rw [map_sub, hfeq, sub_self]
  have h0 : Q1 - Q2 = 0 :=
    ker_trivial_on_prime_subgroup f hr hord hfP hdiff_mem hdiff_zero
  exact sub_eq_zero.mp h0

/-- Subgroup-type injectivity of `f.restrict (AddSubgroup.zmultiples P)`. -/
theorem restrict_injective_on_prime_subgroup
    (f : G →+ H) {P : G} {r : ℕ}
    (hr : Nat.Prime r)
    (hord : addOrderOf P = r)
    (hfP : f P ≠ 0) :
    Function.Injective (fun x : AddSubgroup.zmultiples P => f x.1) := by
  intro x y hxy
  exact Subtype.ext (injOn_prime_subgroup f hr hord hfP x.2 y.2 hxy)

/-- Lossless discrete-logarithm transfer equivalence (`ℕ` scalars) on `⟨P⟩`:
for any `Q ∈ ⟨P⟩` and `n : ℕ`, `Q = n • P ↔ f Q = n • f P`. -/
theorem dlog_transfer_iff_nat
    (f : G →+ H) {P : G} {r : ℕ}
    (hr : Nat.Prime r)
    (hord : addOrderOf P = r)
    (hfP : f P ≠ 0)
    {Q : G} (hQ : Q ∈ AddSubgroup.zmultiples P) (n : ℕ) :
    Q = n • P ↔ f Q = n • f P := by
  constructor
  · intro h
    rw [h, map_nsmul]
  · intro hf
    have hn_mem : n • P ∈ AddSubgroup.zmultiples P :=
      AddSubgroup.nsmul_mem _ (AddSubgroup.mem_zmultiples P) n
    have hfeq : f Q = f (n • P) := by
      rw [map_nsmul]
      exact hf
    exact injOn_prime_subgroup f hr hord hfP hQ hn_mem hfeq

/-- Lossless discrete-logarithm transfer equivalence (`ℤ` scalars) on `⟨P⟩`:
for any `Q ∈ ⟨P⟩` and `n : ℤ`, `Q = n • P ↔ f Q = n • f P`. -/
theorem dlog_transfer_iff_int
    (f : G →+ H) {P : G} {r : ℕ}
    (hr : Nat.Prime r)
    (hord : addOrderOf P = r)
    (hfP : f P ≠ 0)
    {Q : G} (hQ : Q ∈ AddSubgroup.zmultiples P) (n : ℤ) :
    Q = n • P ↔ f Q = n • f P := by
  constructor
  · intro h
    rw [h, map_zsmul]
  · intro hf
    have hn_mem : n • P ∈ AddSubgroup.zmultiples P :=
      AddSubgroup.zsmul_mem _ (AddSubgroup.mem_zmultiples P) n
    have hfeq : f Q = f (n • P) := by
      rw [map_zsmul]
      exact hf
    exact injOn_prime_subgroup f hr hord hfP hQ hn_mem hfeq

/-- Unique canonical discrete log mod `r` is preserved identically under `f`. -/
theorem dlog_transfer_unique_canonical
    (f : G →+ H) {P : G} {r m n : ℕ}
    (hr : Nat.Prime r)
    (hord : addOrderOf P = r)
    (hfP : f P ≠ 0)
    (hm : m < r) (hn : n < r)
    {Q : G} (hQ : Q = m • P) (hfQ : f Q = n • f P) :
    m = n := by
  have hQmem : Q ∈ AddSubgroup.zmultiples P := by
    rw [hQ]
    exact AddSubgroup.nsmul_mem _ (AddSubgroup.mem_zmultiples P) m
  have hQn : Q = n • P := (dlog_transfer_iff_nat f hr hord hfP hQmem n).mpr hfQ
  have heq : m • P = n • P := hQ.symm.trans hQn
  have hmod : m % r = n % r := by
    rw [← hord]
    exact nsmul_eq_nsmul_iff_modEq.mp heq
  rwa [Nat.mod_eq_of_lt hm, Nat.mod_eq_of_lt hn] at hmod

/-- Dual-isogeny degree criterion: if `f : G →+ H` admits a dual homomorphism `g : H →+ G`
with `g (f x) = d • x` and `¬ (r ∣ d)` (degree coprime to prime order `r`), then `f P ≠ 0`
automatically, so the lossless prime-subgroup transfer applies unconditionally. -/
theorem dual_isogeny_coprime_degree_nonzero
    (f : G →+ H) (g : H →+ G) {P : G} {r d : ℕ}
    (hord : addOrderOf P = r)
    (hdual : ∀ x : G, g (f x) = d • x)
    (hcop : ¬ r ∣ d) :
    f P ≠ 0 := by
  intro hf0
  have hd0 : d • P = 0 := by
    rw [← hdual P, hf0, map_zero]
  have hdvd : r ∣ d := by
    rw [← hord]
    exact addOrderOf_dvd_of_nsmul_eq_zero hd0
  exact hcop hdvd

/-- Bundled lossless prime-subgroup transfer theorem for `T-9303` (`ECDLP.R1064.IsogenyBarrier`):
simultaneously delivers `addOrderOf (f P) = r`, injectivity on `⟨P⟩`, and both `ℕ`/`ℤ`
discrete-log transfer equivalences. -/
theorem lossless_prime_subgroup_transfer
    (f : G →+ H) {P : G} {r : ℕ}
    (hr : Nat.Prime r)
    (hord : addOrderOf P = r)
    (hfP : f P ≠ 0) :
    addOrderOf (f P) = r ∧
    Set.InjOn f (AddSubgroup.zmultiples P : Set G) ∧
    (∀ Q ∈ AddSubgroup.zmultiples P, ∀ n : ℕ, Q = n • P ↔ f Q = n • f P) ∧
    (∀ Q ∈ AddSubgroup.zmultiples P, ∀ n : ℤ, Q = n • P ↔ f Q = n • f P) :=
  ⟨addOrderOf_map_eq_prime f hr hord hfP,
   injOn_prime_subgroup f hr hord hfP,
   fun _ hQ n => dlog_transfer_iff_nat f hr hord hfP hQ n,
   fun _ hQ n => dlog_transfer_iff_int f hr hord hfP hQ n⟩

end AdditivePrimeSubgroupTransfer

section MultiplicativeCompanion

variable {G H : Type*} [Group G] [Group H]

/-- Multiplicative companion (`orderOf (f P) = r` and `Q = P ^ n ↔ f Q = (f P) ^ n`
on `Subgroup.zpowers P`). -/
theorem mul_lossless_prime_subgroup_transfer
    (f : G →* H) {P : G} {r : ℕ}
    (hr : Nat.Prime r)
    (hord : orderOf P = r)
    (hfP : f P ≠ 1) :
    orderOf (f P) = r ∧
    Set.InjOn f (Subgroup.zpowers P : Set G) ∧
    (∀ Q ∈ Subgroup.zpowers P, ∀ n : ℕ, Q = P ^ n ↔ f Q = (f P) ^ n) := by
  have hmap_ord : orderOf (f P) = r := by
    have hr1 : (f P) ^ r = 1 := by
      rw [← map_pow, ← hord, pow_orderOf_eq_one, map_one]
    have hdvd : orderOf (f P) ∣ r := orderOf_dvd_of_pow_eq_one hr1
    rcases (Nat.dvd_prime hr).mp hdvd with h1 | hEq
    · exfalso
      exact hfP (orderOf_eq_one_iff.mp h1)
    · exact hEq
  have hinj : Set.InjOn f (Subgroup.zpowers P : Set G) := by
    intro Q1 hQ1 Q2 hQ2 hfeq
    have hdiv_mem : Q1 * Q2⁻¹ ∈ Subgroup.zpowers P :=
      (Subgroup.zpowers P).mul_mem hQ1 ((Subgroup.zpowers P).inv_mem hQ2)
    rcases Subgroup.mem_zpowers_iff.mp hdiv_mem with ⟨k, hk⟩
    have hfk : (f P) ^ k = 1 := by
      rw [← map_zpow, hk, map_mul, map_inv, hfeq, mul_inv_cancel]
    have hdvd : (r : ℤ) ∣ k := by
      rw [← hmap_ord]
      exact orderOf_dvd_iff_zpow_eq_one.mpr hfk
    rw [← hord] at hdvd
    have h1 : Q1 * Q2⁻¹ = 1 := by
      rw [← hk]
      exact orderOf_dvd_iff_zpow_eq_one.mp hdvd
    exact eq_of_mul_inv_eq_one h1
  refine ⟨hmap_ord, hinj, ?_⟩
  intro Q hQ n
  constructor
  · intro h
    rw [h, map_pow]
  · intro hf
    have hn_mem : P ^ n ∈ Subgroup.zpowers P :=
      Subgroup.pow_mem _ (Subgroup.mem_zpowers P) n
    exact hinj hQ hn_mem (by rw [map_pow]; exact hf)

end MultiplicativeCompanion

end ECDLP.R1064.IsogenyBarrier
