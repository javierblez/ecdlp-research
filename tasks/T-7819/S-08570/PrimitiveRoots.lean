import Mathlib

/-!
# T-7819: Primitive Roots, Generator Order, and Power Periodicity in Prime Fields `ZMod p`

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, or syntax extensions) for any prime `p`:
1. `exists_nat_generator`: existence of `g : (ZMod p)ˣ` such that every `x : (ZMod p)ˣ`
   is a natural power `g ^ n`.
2. `orderOf_eq_sub_one_of_nat_generator`: any natural-power generator `g` of `(ZMod p)ˣ`
   satisfies `orderOf g = p - 1`.
3. `pow_eq_one_iff_dvd`: for any natural-power generator `g`, `g ^ k = 1 ↔ (p - 1) ∣ k`.
4. `pow_inj_lt`: for any natural-power generator `g`, `g ^ m = g ^ n` with
   `m < p - 1` and `n < p - 1` implies `m = n`.
5. `exists_nat_generator_lt`, `pow_eq_pow_iff_modEq`, `pow_add_mul_sub_one`,
   `finEquivUnits`, and `pow_nat_generator_iff_coprime`.
-/

namespace PrimitiveRoots

/-- Cardinality of `(ZMod p)ˣ` is `p - 1` for prime `p`. -/
theorem card_units_eq_sub_one (p : ℕ) [Fact p.Prime] :
    Fintype.card (ZMod p)ˣ = p - 1 := by
  rw [Fintype.card_units, ZMod.card p]

/-- Every integer power in a finite group equals a natural power. -/
theorem zpow_eq_nat_pow_of_pos {G : Type*} [Group G] (g : G) (hpos : 0 < orderOf g) (k : ℤ) :
    ∃ n : ℕ, n < orderOf g ∧ g ^ n = g ^ k := by
  have hordZ : (0 : ℤ) < (orderOf g : ℤ) := Int.natCast_pos.mpr hpos
  have hmod_nonneg : 0 ≤ k % (orderOf g : ℤ) := Int.emod_nonneg k (ne_of_gt hordZ)
  have hmod_lt : k % (orderOf g : ℤ) < (orderOf g : ℤ) := Int.emod_lt_of_pos k hordZ
  refine ⟨(k % (orderOf g : ℤ)).toNat, ?_, ?_⟩
  · omega
  · have hcast : ((k % (orderOf g : ℤ)).toNat : ℤ) = k % (orderOf g : ℤ) :=
      Int.toNat_of_nonneg hmod_nonneg
    have hdiv : k = (orderOf g : ℤ) * (k / (orderOf g : ℤ)) + k % (orderOf g : ℤ) :=
      (Int.mul_ediv_add_emod k (orderOf g : ℤ)).symm
    have hgord : g ^ (orderOf g : ℤ) = 1 := by
      rw [zpow_natCast, pow_orderOf_eq_one]
    calc
      g ^ (k % (orderOf g : ℤ)).toNat
          = g ^ (((k % (orderOf g : ℤ)).toNat : ℤ)) := (zpow_natCast g _).symm
      _ = g ^ (k % (orderOf g : ℤ)) := by rw [hcast]
      _ = 1 * g ^ (k % (orderOf g : ℤ)) := (one_mul _).symm
      _ = (g ^ (orderOf g : ℤ)) ^ (k / (orderOf g : ℤ)) * g ^ (k % (orderOf g : ℤ)) := by
            rw [hgord, one_zpow]
      _ = g ^ ((orderOf g : ℤ) * (k / (orderOf g : ℤ))) * g ^ (k % (orderOf g : ℤ)) := by
            rw [zpow_mul]
      _ = g ^ ((orderOf g : ℤ) * (k / (orderOf g : ℤ)) + k % (orderOf g : ℤ)) := by
            rw [zpow_add]
      _ = g ^ k := by rw [← hdiv]

/-- Part (1): For every prime `p`, there exists `g : (ZMod p)ˣ` such that every unit
`x : (ZMod p)ˣ` is a natural power `g ^ n` of `g`. -/
theorem exists_nat_generator (p : ℕ) [Fact p.Prime] :
    ∃ g : (ZMod p)ˣ, ∀ x : (ZMod p)ˣ, ∃ n : ℕ, g ^ n = x := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  refine ⟨g, fun x => ?_⟩
  obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hg x)
  obtain ⟨n, _, hn⟩ := zpow_eq_nat_pow_of_pos g (orderOf_pos g) k
  exact ⟨n, hn.trans hk⟩

/-- Part (2): Any natural-power generator `g` of `(ZMod p)ˣ` has exact order `p - 1`. -/
theorem orderOf_eq_sub_one_of_nat_generator {p : ℕ} [hp : Fact p.Prime] {g : (ZMod p)ˣ}
    (hg : ∀ x : (ZMod p)ˣ, ∃ n : ℕ, g ^ n = x) :
    orderOf g = p - 1 := by
  have hdvd : orderOf g ∣ p - 1 := by
    rw [← card_units_eq_sub_one p]
    exact orderOf_dvd_card
  have hp1 : 0 < p - 1 := Nat.sub_pos_of_lt hp.out.one_lt
  have hle : orderOf g ≤ p - 1 := Nat.le_of_dvd hp1 hdvd
  have hsurj : Function.Surjective (fun i : Fin (orderOf g) => g ^ (i : ℕ)) := by
    intro x
    obtain ⟨n, rfl⟩ := hg x
    refine ⟨⟨n % orderOf g, Nat.mod_lt n (orderOf_pos g)⟩, ?_⟩
    exact pow_mod_orderOf g n
  have hge : p - 1 ≤ orderOf g := by
    have hcard := Fintype.card_le_of_surjective _ hsurj
    simpa [card_units_eq_sub_one p] using hcard
  exact le_antisymm hle hge

/-- Part (3): For any natural-power generator `g` of `(ZMod p)ˣ`, `g ^ k = 1 ↔ (p - 1) ∣ k`. -/
theorem pow_eq_one_iff_dvd {p : ℕ} [Fact p.Prime] {g : (ZMod p)ˣ}
    (hg : ∀ x : (ZMod p)ˣ, ∃ n : ℕ, g ^ n = x) (k : ℕ) :
    g ^ k = 1 ↔ (p - 1) ∣ k := by
  rw [← orderOf_eq_sub_one_of_nat_generator hg]
  exact orderOf_dvd_iff_pow_eq_one.symm

/-- Auxiliary cancellation: if `g ^ m = g ^ n` with `m ≤ n`, then `g ^ (n - m) = 1`. -/
theorem pow_sub_eq_one_of_pow_eq {G : Type*} [Group G] {g : G} {m n : ℕ}
    (hmn : m ≤ n) (heq : g ^ m = g ^ n) :
    g ^ (n - m) = 1 := by
  have hmul : g ^ m * g ^ (n - m) = g ^ m * 1 := by
    rw [← pow_add, Nat.add_sub_of_le hmn, mul_one]
    exact heq.symm
  exact mul_left_cancel hmul

/-- Part (4): For any natural-power generator `g` of `(ZMod p)ˣ`, the power map
`n ↦ g ^ n` is injective on `[0, p - 1)`: `g ^ m = g ^ n` with `m, n < p - 1` implies `m = n`. -/
theorem pow_inj_lt {p : ℕ} [Fact p.Prime] {g : (ZMod p)ˣ}
    (hg : ∀ x : (ZMod p)ˣ, ∃ n : ℕ, g ^ n = x) {m n : ℕ}
    (hm : m < p - 1) (hn : n < p - 1) (heq : g ^ m = g ^ n) :
    m = n := by
  rcases le_total m n with hmn | hnm
  · have h1 : g ^ (n - m) = 1 := pow_sub_eq_one_of_pow_eq hmn heq
    have hdvd : (p - 1) ∣ (n - m) := (pow_eq_one_iff_dvd hg (n - m)).mp h1
    have hlt : n - m < p - 1 := by omega
    have h0 : n - m = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
    omega
  · have h1 : g ^ (m - n) = 1 := pow_sub_eq_one_of_pow_eq hnm heq.symm
    have hdvd : (p - 1) ∣ (m - n) := (pow_eq_one_iff_dvd hg (m - n)).mp h1
    have hlt : m - n < p - 1 := by omega
    have h0 : m - n = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
    omega

/-- Bounded-exponent primitive-root representation: every unit has a unique exponent
in `[0, p - 1)`. -/
theorem exists_unique_exponent_lt {p : ℕ} [hp : Fact p.Prime] {g : (ZMod p)ˣ}
    (hg : ∀ x : (ZMod p)ˣ, ∃ n : ℕ, g ^ n = x) (x : (ZMod p)ˣ) :
    ∃! n : ℕ, n < p - 1 ∧ g ^ n = x := by
  obtain ⟨k, rfl⟩ := hg x
  have hord : orderOf g = p - 1 := orderOf_eq_sub_one_of_nat_generator hg
  have hp1 : 0 < p - 1 := Nat.sub_pos_of_lt hp.out.one_lt
  refine ⟨k % (p - 1), ⟨Nat.mod_lt k hp1, ?_⟩, ?_⟩
  · rw [← hord]
    exact pow_mod_orderOf g k
  · rintro m ⟨hm, hmeq⟩
    have hmod_eq : g ^ (k % (p - 1)) = g ^ k := by
      rw [← hord]
      exact pow_mod_orderOf g k
    exact pow_inj_lt hg hm (Nat.mod_lt k hp1) (hmeq.trans hmod_eq.symm)

/-- Power periodicity for any generator `g`: `g ^ (k + m * (p - 1)) = g ^ k`. -/
theorem pow_add_mul_sub_one {p : ℕ} [Fact p.Prime] {g : (ZMod p)ˣ}
    (hg : ∀ x : (ZMod p)ˣ, ∃ n : ℕ, g ^ n = x) (k m : ℕ) :
    g ^ (k + m * (p - 1)) = g ^ k := by
  have hp1 : g ^ (p - 1) = 1 := (pow_eq_one_iff_dvd hg (p - 1)).mpr (dvd_refl _)
  rw [pow_add, mul_comm m (p - 1), pow_mul, hp1, one_pow, mul_one]

/-- Exact modular congruence criterion: `g ^ m = g ^ n ↔ m ≡ n [MOD p - 1]`. -/
theorem gen_pow_eq_pow_iff_modEq {p : ℕ} [Fact p.Prime] {g : (ZMod p)ˣ}
    (hg : ∀ x : (ZMod p)ˣ, ∃ n : ℕ, g ^ n = x) (m n : ℕ) :
    g ^ m = g ^ n ↔ m ≡ n [MOD p - 1] := by
  have hord : orderOf g = p - 1 := orderOf_eq_sub_one_of_nat_generator hg
  rw [← hord]
  exact _root_.pow_eq_pow_iff_modEq

/-- Bijection `Fin (p - 1) ≃ (ZMod p)ˣ` induced by a primitive root `g`. -/
noncomputable def finEquivUnits {p : ℕ} [hp : Fact p.Prime] {g : (ZMod p)ˣ}
    (hg : ∀ x : (ZMod p)ˣ, ∃ n : ℕ, g ^ n = x) :
    Fin (p - 1) ≃ (ZMod p)ˣ :=
  Equiv.ofBijective (fun i : Fin (p - 1) => g ^ (i : ℕ))
    ⟨fun i j hij => Fin.ext (pow_inj_lt hg i.isLt j.isLt hij),
     fun x => by
       obtain ⟨n, ⟨hn, hnx⟩, _⟩ := exists_unique_exponent_lt hg x
       exact ⟨⟨n, hn⟩, hnx⟩⟩

/-- Coprime-power characterization: `g ^ k` is a natural-power generator of `(ZMod p)ˣ`
if and only if `Nat.Coprime k (p - 1)`. -/
theorem pow_nat_generator_iff_coprime {p : ℕ} [hp : Fact p.Prime] {g : (ZMod p)ˣ}
    (hg : ∀ x : (ZMod p)ˣ, ∃ n : ℕ, g ^ n = x) (k : ℕ) :
    (∀ x : (ZMod p)ˣ, ∃ n : ℕ, (g ^ k) ^ n = x) ↔ Nat.Coprime k (p - 1) := by
  have hord : orderOf g = p - 1 := orderOf_eq_sub_one_of_nat_generator hg
  have hp1 : 0 < p - 1 := Nat.sub_pos_of_lt hp.out.one_lt
  constructor
  · intro hgk
    have hordk : orderOf (g ^ k) = p - 1 := orderOf_eq_sub_one_of_nat_generator hgk
    rw [orderOf_pow, hord] at hordk
    have hgcd_pos : 0 < Nat.gcd (p - 1) k := Nat.gcd_pos_of_pos_left k hp1
    have hdiv_mul : (p - 1) / Nat.gcd (p - 1) k * Nat.gcd (p - 1) k = p - 1 :=
      Nat.div_mul_cancel (Nat.gcd_dvd_left (p - 1) k)
    rw [hordk] at hdiv_mul
    have hgcd1 : Nat.gcd (p - 1) k = 1 := by
      have h := mul_left_cancel₀ (ne_of_gt hp1) (hdiv_mul.trans (mul_one (p - 1)).symm)
      exact h
    rw [Nat.coprime_comm]
    exact hgcd1
  · intro hcop x
    have hcard : Nat.card (ZMod p)ˣ = p - 1 := by
      rw [Nat.card_eq_fintype_card, card_units_eq_sub_one p]
    have hcop' : Nat.Coprime (Nat.card (ZMod p)ˣ) k := by
      rw [hcard]
      exact hcop.symm
    obtain ⟨y, hy⟩ := (Nat.Coprime.pow_left_bijective (G := (ZMod p)ˣ) hcop').2 x
    obtain ⟨n, rfl⟩ := hg y
    refine ⟨n, ?_⟩
    rw [← pow_mul, mul_comm k n, pow_mul]
    exact hy

end PrimitiveRoots
