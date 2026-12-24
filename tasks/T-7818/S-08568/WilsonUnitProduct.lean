import Mathlib

/-!
# T-7818: Wilson's Theorem, Factorial Range Product, and Unit-Product Criterion in `ZMod p`

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, or syntax extensions) for any prime `p`:
1. `wilson_factorial_eq_neg_one`: `((p - 1).factorial : ZMod p) = -1`.
2. `prod_Ico_nat_eq_factorial` & `prod_Ico_zmod_eq_neg_one`:
   `∏ x ∈ Finset.Ico 1 p, x = (p - 1).factorial` and
   `∏ x ∈ Finset.Ico 1 p, (x : ZMod p) = -1`.
3. `prod_units_val_eq_neg_one`, `prod_units_eq_neg_one`, and `prod_nonzero_eq_neg_one`:
   the product of all units `u : (ZMod p)ˣ` (both coerced to `ZMod p` and inside `(ZMod p)ˣ`)
   and the product of all nonzero elements of `ZMod p` equal `-1`.
4. `wilson_dvd` & `wilson_prime_iff`: `p ∣ (p - 1).factorial + 1` and the full primality
   criterion for `n ≠ 1`.
-/

namespace WilsonUnitProduct

/-- Part (1): Wilson's theorem in `ZMod p`: `(p - 1)! = -1`. -/
theorem wilson_factorial_eq_neg_one (p : ℕ) [Fact p.Prime] :
    ((p - 1).factorial : ZMod p) = -1 :=
  ZMod.wilsons_lemma p

/-- Exact natural-number identity: the product over `Finset.Ico 1 p` equals `(p - 1)!`
for any `p ≥ 1`. -/
theorem prod_Ico_nat_eq_factorial {p : ℕ} (hp : 1 ≤ p) :
    (∏ x ∈ Finset.Ico 1 p, x) = (p - 1).factorial := by
  have hsub : p - 1 + 1 = p := Nat.sub_add_cancel hp
  rw [← hsub]
  exact Finset.prod_Ico_id_eq_factorial (p - 1)

/-- Part (2): The product of integers `x ∈ [1, p)` coerced to `ZMod p` equals `-1`. -/
theorem prod_Ico_zmod_eq_neg_one (p : ℕ) [hp : Fact p.Prime] :
    (∏ x ∈ Finset.Ico 1 p, (x : ZMod p)) = -1 := by
  have hcast : (∏ x ∈ Finset.Ico 1 p, (x : ZMod p)) = ((∏ x ∈ Finset.Ico 1 p, x : ℕ) : ZMod p) := by
    rw [Nat.cast_prod]
  rw [hcast, prod_Ico_nat_eq_factorial hp.out.one_le]
  exact ZMod.wilsons_lemma p

/-- Auxiliary non-vanishing: every integer `x ∈ [1, p)` is nonzero in `ZMod p`. -/
theorem natCast_ne_zero_of_mem_Ico {p x : ℕ} (hx : x ∈ Finset.Ico 1 p) :
    (x : ZMod p) ≠ 0 := by
  rcases Finset.mem_Ico.mp hx with ⟨hx1, hxp⟩
  intro h0
  have hdvd : p ∣ x := (ZMod.natCast_eq_zero_iff x p).mp h0
  have hle : p ≤ x := Nat.le_of_dvd (by omega) hdvd
  omega

/-- Product of all units `u : (ZMod p)ˣ` coerced to `ZMod p` equals the `Ico 1 p` product. -/
theorem prod_units_val_eq_prod_Ico (p : ℕ) [hp : Fact p.Prime] :
    (∏ u : (ZMod p)ˣ, (u : ZMod p)) = ∏ x ∈ Finset.Ico 1 p, (x : ZMod p) := by
  symm
  refine Finset.prod_bij
    (fun (x : ℕ) (hx : x ∈ Finset.Ico 1 p) =>
      Units.mk0 (x : ZMod p) (natCast_ne_zero_of_mem_Ico hx))
    ?_ ?_ ?_ ?_
  · intro x _
    exact Finset.mem_univ _
  · intro x hx y hy hxy
    have hval : (x : ZMod p) = (y : ZMod p) := by
      simpa using congrArg (fun u : (ZMod p)ˣ => (u : ZMod p)) hxy
    have hxlt : x < p := (Finset.mem_Ico.mp hx).2
    have hylt : y < p := (Finset.mem_Ico.mp hy).2
    have hv := congrArg ZMod.val hval
    rwa [ZMod.val_natCast_of_lt hxlt, ZMod.val_natCast_of_lt hylt] at hv
  · intro u _
    have hu0 : (u : ZMod p) ≠ 0 := u.ne_zero
    have hval0 : (u : ZMod p).val ≠ 0 := by
      intro h0
      exact hu0 ((ZMod.val_eq_zero (u : ZMod p)).mp h0)
    have hmem : (u : ZMod p).val ∈ Finset.Ico 1 p := by
      rw [Finset.mem_Ico]
      exact ⟨Nat.pos_of_ne_zero hval0, ZMod.val_lt (u : ZMod p)⟩
    refine ⟨(u : ZMod p).val, hmem, ?_⟩
    apply Units.ext
    simp
  · intro x hx
    rfl

/-- Part (3): The product of all units `u : (ZMod p)ˣ` coerced to `ZMod p` equals `-1`. -/
theorem prod_units_val_eq_neg_one (p : ℕ) [Fact p.Prime] :
    (∏ u : (ZMod p)ˣ, (u : ZMod p)) = -1 := by
  rw [prod_units_val_eq_prod_Ico p]
  exact prod_Ico_zmod_eq_neg_one p

/-- Unit-group form of Wilson's theorem: `∏ u : (ZMod p)ˣ, u = -1` inside `(ZMod p)ˣ`. -/
theorem prod_units_eq_neg_one (p : ℕ) [Fact p.Prime] :
    (∏ u : (ZMod p)ˣ, u) = (-1 : (ZMod p)ˣ) := by
  apply Units.ext
  change (Units.coeHom (ZMod p)) (∏ u : (ZMod p)ˣ, u) = ((-1 : (ZMod p)ˣ) : ZMod p)
  rw [map_prod, Units.val_neg, Units.val_one]
  exact prod_units_val_eq_neg_one p

/-- Equivalent nonzero-element product over `Finset.univ.erase (0 : ZMod p)`. -/
theorem prod_nonzero_eq_neg_one (p : ℕ) [Fact p.Prime] :
    (∏ x ∈ (Finset.univ : Finset (ZMod p)).erase 0, x) = -1 := by
  have hbij : (∏ u : (ZMod p)ˣ, (u : ZMod p)) =
      ∏ x ∈ (Finset.univ : Finset (ZMod p)).erase 0, x := by
    refine Finset.prod_bij (fun (u : (ZMod p)ˣ) _ => (u : ZMod p)) ?_ ?_ ?_ ?_
    · intro u _
      exact Finset.mem_erase.mpr ⟨u.ne_zero, Finset.mem_univ _⟩
    · intro u _ v _ huv
      exact Units.ext huv
    · intro x hx
      have hx0 : x ≠ 0 := (Finset.mem_erase.mp hx).1
      exact ⟨Units.mk0 x hx0, Finset.mem_univ _, rfl⟩
    · intro u _
      rfl
  rw [← hbij]
  exact prod_units_val_eq_neg_one p

/-- Divisibility corollary of Wilson's theorem: `p ∣ (p - 1)! + 1`. -/
theorem wilson_dvd (p : ℕ) [Fact p.Prime] : p ∣ (p - 1).factorial + 1 := by
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  rw [wilson_factorial_eq_neg_one p]
  ring

/-- Full Wilson primality criterion for `n ≠ 1`: `n` is prime iff `((n - 1)! : ZMod n) = -1`. -/
theorem wilson_prime_iff {n : ℕ} (hn1 : n ≠ 1) :
    n.Prime ↔ ((n - 1).factorial : ZMod n) = -1 :=
  Nat.prime_iff_fac_equiv_neg_one hn1

end WilsonUnitProduct
