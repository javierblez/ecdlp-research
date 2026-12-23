import Mathlib

open Polynomial

namespace PKMRootCount

section Chain

/-- Iterated power map along a list of exponents. -/
def iterPow {R : Type*} [Monoid R] : List ℕ → R → R
  | [], x => x
  | q :: qs, x => iterPow qs (x ^ q)

theorem iterPow_eq_pow_prod {R : Type*} [CommMonoid R] (qs : List ℕ) (x : R) :
    iterPow qs x = x ^ qs.prod := by
  induction qs generalizing x with
  | nil => simp [iterPow]
  | cons q qs ih =>
      simp only [iterPow, List.prod_cons, ih, pow_mul]

theorem iterPow_eq_one_iff {R : Type*} [CommMonoid R] (qs : List ℕ) (x : R) :
    iterPow qs x = 1 ↔ x ^ qs.prod = 1 := by
  rw [iterPow_eq_pow_prod]

theorem chain_step {R : Type*} [CommMonoid R] (q T : ℕ) (x : R) :
    x ^ (q * T) = 1 ↔ (x ^ q) ^ T = 1 := by
  rw [pow_mul]

end Chain

section PrimeField

variable {p : ℕ} [Fact p.Prime]

/-- The polynomial `X^S - 1`. -/
noncomputable def powMinusOne (p : ℕ) (S : ℕ) : (ZMod p)[X] :=
  X ^ S - C 1

lemma natDegree_powMinusOne (S : ℕ) :
    (powMinusOne p S).natDegree = S := by
  rw [powMinusOne]
  exact natDegree_X_pow_sub_C (1 : ZMod p)

/-- At most `S` field elements satisfy `x^S = 1`. -/
theorem card_pow_eq_one_le (S : ℕ) (hS : 0 < S) :
    Fintype.card {x : ZMod p // x ^ S = 1} ≤ S := by
  classical
  let f : (ZMod p)[X] := powMinusOne p S
  have hfdeg : f.natDegree = S := natDegree_powMinusOne S
  have hfne : f ≠ 0 := by
    intro h
    rw [h, Polynomial.natDegree_zero] at hfdeg
    omega
  have hcard : Fintype.card {x : ZMod p // x ^ S = 1} = f.roots.toFinset.card := by
    rw [← Fintype.card_coe (f.roots.toFinset)]
    apply Fintype.card_congr
    refine Equiv.subtypeEquivRight (fun x => ?_)
    have hroot : x ∈ f.roots.toFinset ↔ f.eval x = 0 := by
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hfne, Polynomial.IsRoot]
    rw [hroot]
    have hfx : f.eval x = x ^ S - 1 := by simp [f, powMinusOne]
    rw [hfx, sub_eq_zero]
  rw [hcard]
  calc f.roots.toFinset.card ≤ f.roots.card := Multiset.toFinset_card_le _
    _ ≤ f.natDegree := Polynomial.card_roots' _
    _ = S := hfdeg

/-- Exact root count in the prime field: `x^S = 1` has `gcd(S, p-1)`
solutions. -/
theorem natCard_pow_eq_one_eq_gcd (S : ℕ) (hS : 0 < S) :
    Nat.card {x : ZMod p // x ^ S = 1} = Nat.gcd S (p - 1) := by
  classical
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have : IsCyclic (ZMod p)ˣ := ZMod.isCyclic_units_prime (Fact.out : p.Prime)
  have hcard_units : Nat.card (ZMod p)ˣ = p - 1 := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient,
      Nat.totient_prime (Fact.out : p.Prime)]
  have hker : Nat.card (powMonoidHom S : (ZMod p)ˣ →* (ZMod p)ˣ).ker =
      Nat.gcd S (p - 1) := by
    rw [IsCyclic.card_powMonoidHom_ker (ZMod p)ˣ S, hcard_units]
    exact Nat.gcd_comm _ _
  rw [← hker]
  apply Nat.card_congr
  let e : {x : ZMod p // x ^ S = 1} ≃
      ↥(powMonoidHom S : (ZMod p)ˣ →* (ZMod p)ˣ).ker :=
    { toFun := fun x =>
        let hxne : x.1 ≠ 0 := by
          intro h0
          have h0pow : x.1 ^ S = 0 := by rw [h0, zero_pow hS.ne']
          rw [x.2] at h0pow
          exact one_ne_zero h0pow
        let u : (ZMod p)ˣ := Units.mk0 x.1 hxne
        ⟨u, by
          rw [MonoidHom.mem_ker, powMonoidHom_apply]
          apply Units.ext
          rw [Units.val_pow_eq_pow_val]
          exact x.2⟩
      invFun := fun u =>
        ⟨(u.1 : ZMod p), by
          have hu : (powMonoidHom S : (ZMod p)ˣ →* (ZMod p)ˣ) u.1 = 1 := u.2
          rw [powMonoidHom_apply] at hu
          have := congrArg Units.val hu
          simpa [Units.val_pow_eq_pow_val] using this⟩
      left_inv := fun x => rfl
      right_inv := fun u => by
        apply Subtype.ext
        apply Units.ext
        rfl }
  exact e

theorem card_pow_eq_one_eq_gcd (S : ℕ) (hS : 0 < S) :
    Fintype.card {x : ZMod p // x ^ S = 1} = Nat.gcd S (p - 1) := by
  rw [← Nat.card_eq_fintype_card]
  exact natCard_pow_eq_one_eq_gcd S hS

theorem card_pow_eq_one_of_dvd (S : ℕ) (hS : 0 < S) (hdvd : S ∣ p - 1) :
    Fintype.card {x : ZMod p // x ^ S = 1} = S := by
  rw [card_pow_eq_one_eq_gcd S hS, Nat.gcd_eq_left hdvd]

/-- The terminal equation of an iterated-power PKM chain with product `S` has
exactly `gcd(S, p-1)` solutions. -/
theorem natCard_chain_solutions_eq_gcd (qs : List ℕ) (hprod : 0 < qs.prod) :
    Nat.card {x : ZMod p // iterPow qs x = 1} = Nat.gcd qs.prod (p - 1) := by
  classical
  have hcard : Nat.card {x : ZMod p // iterPow qs x = 1} =
      Nat.card {x : ZMod p // x ^ qs.prod = 1} := by
    apply Nat.card_congr
    refine Equiv.subtypeEquivRight (fun x => ?_)
    rw [iterPow_eq_one_iff]
  rw [hcard]
  exact natCard_pow_eq_one_eq_gcd qs.prod hprod

/-- Root bound for an iterated-power PKM chain. -/
theorem card_chain_solutions_le (qs : List ℕ) (hprod : 0 < qs.prod) :
    Fintype.card {x : ZMod p // iterPow qs x = 1} ≤ qs.prod := by
  classical
  have hcard : Fintype.card {x : ZMod p // iterPow qs x = 1} =
      Fintype.card {x : ZMod p // x ^ qs.prod = 1} := by
    apply Fintype.card_congr
    refine Equiv.subtypeEquivRight (fun x => ?_)
    rw [iterPow_eq_one_iff]
  rw [hcard]
  exact card_pow_eq_one_le qs.prod hprod

end PrimeField

end PKMRootCount
