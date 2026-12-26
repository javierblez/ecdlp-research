import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic

namespace ECDLP.R974J0

/-- Affine membership predicate for the j = 0 curve E_b : y^2 = x^3 + b. -/
def OnJ0 {R : Type*} [CommRing R] (b : R) (P : R × R) : Prop :=
  P.2 ^ 2 = P.1 ^ 3 + b

/-- Affine 2-torsion predicate on E_b : P lies on E_b and P = -P (i.e., y = -y). -/
def IsAffineTwoTorsion {R : Type*} [CommRing R] (b : R) (P : R × R) : Prop :=
  OnJ0 b P ∧ P.2 = -P.2

/-- The CM endomorphism phi(x, y) = (w * x, y) on E_b. -/
def phiMap {R : Type*} [CommRing R] (w : R) (P : R × R) : R × R :=
  (w * P.1, P.2)

/-- Finite set of affine F-rational 2-torsion points on E_b (for Fintype F). -/
noncomputable def twoTorsionAffine {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (b : F) : Finset (F × F) :=
  Finset.univ.filter (fun P : F × F => P.2 = 0 ∧ P.1 ^ 3 = -b)

/-- Total projective 2-torsion count #E_b(F)[2] = 1 (point at infinity) + #affine 2-torsion. -/
noncomputable def twoTorsionTotalCard {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (b : F) : ℕ :=
  1 + (twoTorsionAffine b).card

/-! ### Part 1: Universal algebraic characterization of affine 2-torsion and phi-orbits -/

/-- Over any field with char != 2, P = (x, y) is an affine 2-torsion point of E_b
iff y = 0 and x^3 = -b. -/
theorem isAffineTwoTorsion_iff {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    (b : F) (P : F × F) :
    IsAffineTwoTorsion b P ↔ P.2 = 0 ∧ P.1 ^ 3 = -b := by
  unfold IsAffineTwoTorsion OnJ0
  constructor
  · rintro ⟨hcurve, hneg⟩
    have h2y : (2 : F) * P.2 = 0 := by
      linear_combination hneg
    have hy : P.2 = 0 := (mul_eq_zero.mp h2y).resolve_left h2
    refine ⟨hy, ?_⟩
    rw [hy] at hcurve
    linear_combination -hcurve
  · rintro ⟨hy, hx⟩
    refine ⟨?_, ?_⟩
    · rw [hy, hx]
      ring
    · rw [hy]
      ring

/-- On a nonsingular curve (b != 0), every affine 2-torsion point has x != 0. -/
theorem twoTorsion_x_ne_zero {F : Type*} [Field F] {b x : F}
    (hb : b ≠ 0) (hx : x ^ 3 = -b) : x ≠ 0 := by
  intro hx0
  rw [hx0] at hx
  have hb0 : b = 0 := by linear_combination hx
  exact hb hb0

/-- Cube-root-of-unity algebra: w^2 + w + 1 = 0 implies w^3 = 1. -/
theorem cube_eq_one_of_cyclotomic {R : Type*} [CommRing R] {w : R}
    (hw : w ^ 2 + w + 1 = 0) : w ^ 3 = 1 := by
  linear_combination (w - 1) * hw

/-- Universal cubic factorization over any CommRing when w^2 + w + 1 = 0. -/
theorem cubic_factor_cyclotomic {R : Type*} [CommRing R] {w x x0 : R}
    (hw : w ^ 2 + w + 1 = 0) :
    (x - x0) * (x - w * x0) * (x - w ^ 2 * x0) = x ^ 3 - x0 ^ 3 := by
  linear_combination (-x ^ 2 * x0 + x * x0 ^ 2 * w + x0 ^ 3 * (1 - w)) * hw

/-- Exact classification of cube roots of -b over any field containing a cube root of unity w:
if x0^3 = -b, then x^3 = -b iff x in {x0, w * x0, w^2 * x0}. -/
theorem cube_root_iff_orbit {F : Type*} [Field F] {w b x0 x : F}
    (hw : w ^ 2 + w + 1 = 0) (hx0 : x0 ^ 3 = -b) :
    x ^ 3 = -b ↔ x = x0 ∨ x = w * x0 ∨ x = w ^ 2 * x0 := by
  have hfac : (x - x0) * (x - w * x0) * (x - w ^ 2 * x0) = x ^ 3 - x0 ^ 3 :=
    cubic_factor_cyclotomic hw
  constructor
  · intro hx
    have hprod : (x - x0) * (x - w * x0) * (x - w ^ 2 * x0) = 0 := by
      rw [hfac, hx, hx0, sub_self]
    rcases mul_eq_zero.mp hprod with h12 | h3
    · rcases mul_eq_zero.mp h12 with h1 | h2
      · left; exact sub_eq_zero.mp h1
      · right; left; exact sub_eq_zero.mp h2
    · right; right; exact sub_eq_zero.mp h3
  · rintro (rfl | rfl | rfl)
    · exact hx0
    · have hw3 : w ^ 3 = 1 := cube_eq_one_of_cyclotomic hw
      calc
        (w * x0) ^ 3 = w ^ 3 * x0 ^ 3 := by ring
        _ = 1 * (-b) := by rw [hw3, hx0]
        _ = -b := by ring
    · have hw3 : w ^ 3 = 1 := cube_eq_one_of_cyclotomic hw
      calc
        (w ^ 2 * x0) ^ 3 = (w ^ 3) ^ 2 * x0 ^ 3 := by ring
        _ = 1 ^ 2 * (-b) := by rw [hw3, hx0]
        _ = -b := by ring

/-- Pairwise distinctness of the three orbit points x0, w*x0, w^2*x0 for b != 0 and w != 1. -/
theorem orbit_pairwise_ne {F : Type*} [Field F] {w b x0 : F}
    (hw : w ^ 2 + w + 1 = 0) (hw1 : w ≠ 1) (hb : b ≠ 0) (hx0 : x0 ^ 3 = -b) :
    x0 ≠ w * x0 ∧ x0 ≠ w ^ 2 * x0 ∧ w * x0 ≠ w ^ 2 * x0 := by
  have hx0_ne : x0 ≠ 0 := twoTorsion_x_ne_zero hb hx0
  have hw_ne0 : w ≠ 0 := by
    intro h0
    rw [h0] at hw
    norm_num at hw
  have hw2_ne1 : w ^ 2 ≠ 1 := by
    intro h1
    have hw3 : w ^ 3 = 1 := cube_eq_one_of_cyclotomic hw
    have : w = 1 := by linear_combination hw3 - w * h1
    exact hw1 this
  refine ⟨?_, ?_, ?_⟩
  · intro heq
    have hmul : (1 - w) * x0 = 0 := by linear_combination heq
    have h1w : 1 - w = 0 := (mul_eq_zero.mp hmul).resolve_right hx0_ne
    exact hw1 (by linear_combination -h1w)
  · intro heq
    have hmul : (1 - w ^ 2) * x0 = 0 := by linear_combination heq
    have h1w2 : 1 - w ^ 2 = 0 := (mul_eq_zero.mp hmul).resolve_right hx0_ne
    exact hw2_ne1 (by linear_combination -h1w2)
  · intro heq
    have hmul : w * (1 - w) * x0 = 0 := by linear_combination heq
    have h1 : w * (1 - w) = 0 := (mul_eq_zero.mp hmul).resolve_right hx0_ne
    have h1w : 1 - w = 0 := (mul_eq_zero.mp h1).resolve_left hw_ne0
    exact hw1 (by linear_combination -h1w)

/-- The CM endomorphism phi preserves affine 2-torsion and cycles the 3-element orbit. -/
theorem phi_preserves_twoTorsion {R : Type*} [CommRing R] {w b : R}
    (hw : w ^ 2 + w + 1 = 0) {P : R × R} (hP : IsAffineTwoTorsion b P) :
    IsAffineTwoTorsion b (phiMap w P) := by
  rcases hP with ⟨hcurve, hneg⟩
  have hw3 : w ^ 3 = 1 := cube_eq_one_of_cyclotomic hw
  refine ⟨?_, hneg⟩
  unfold OnJ0 at hcurve ⊢
  unfold phiMap
  dsimp only
  calc
    P.2 ^ 2 = P.1 ^ 3 + b := hcurve
    _ = 1 * P.1 ^ 3 + b := by ring
    _ = w ^ 3 * P.1 ^ 3 + b := by rw [hw3]
    _ = (w * P.1) ^ 3 + b := by ring

/-- Exact 3-cycle of phi on an affine 2-torsion point (x0, 0). -/
theorem phi_three_cycle_twoTorsion {R : Type*} [CommRing R] {w x0 : R}
    (hw : w ^ 2 + w + 1 = 0) :
    phiMap w (x0, (0 : R)) = (w * x0, 0) ∧
    phiMap w (w * x0, (0 : R)) = (w ^ 2 * x0, 0) ∧
    phiMap w (w ^ 2 * x0, (0 : R)) = (x0, 0) := by
  have hw3 : w ^ 3 = 1 := cube_eq_one_of_cyclotomic hw
  refine ⟨rfl, ?_, ?_⟩
  · unfold phiMap
    ext <;> simp [sq, mul_assoc]
  · unfold phiMap
    ext
    · calc
        w * (w ^ 2 * x0) = w ^ 3 * x0 := by ring
        _ = 1 * x0 := by rw [hw3]
        _ = x0 := by ring
    · rfl

/-! ### Part 2: Exact Finset cardinality (0 or 3) over any finite field containing mu_3 -/

/-- Over any finite field F, if -b has no cube root in F, then twoTorsionAffine b = ∅ (card = 0). -/
theorem twoTorsionAffine_eq_empty_of_no_root {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {b : F} (hno : ¬ ∃ x0 : F, x0 ^ 3 = -b) :
    twoTorsionAffine b = ∅ := by
  ext P
  simp only [twoTorsionAffine, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.notMem_empty, iff_false]
  rintro ⟨_, hx⟩
  exact hno ⟨P.1, hx⟩

/-- Over any finite field F containing a primitive cube root of unity w (w^2+w+1=0, w!=1),
if x0^3 = -b with b != 0, then twoTorsionAffine b = {(x0,0), (w*x0,0), (w^2*x0,0)} of card 3. -/
theorem twoTorsionAffine_eq_triple_of_root {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {w b x0 : F} (hw : w ^ 2 + w + 1 = 0) (hx0 : x0 ^ 3 = -b) :
    twoTorsionAffine b = {(x0, (0 : F)), (w * x0, (0 : F)), (w ^ 2 * x0, (0 : F))} := by
  ext ⟨x, y⟩
  simp only [twoTorsionAffine, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
  rw [cube_root_iff_orbit hw hx0]
  tauto

theorem twoTorsionAffine_card_three_of_root {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {w b x0 : F} (hw : w ^ 2 + w + 1 = 0) (hw1 : w ≠ 1) (hb : b ≠ 0) (hx0 : x0 ^ 3 = -b) :
    (twoTorsionAffine b).card = 3 := by
  rw [twoTorsionAffine_eq_triple_of_root hw hx0]
  obtain ⟨h12, h13, h23⟩ := orbit_pairwise_ne hw hw1 hb hx0
  have hp12 : (x0, (0 : F)) ≠ (w * x0, (0 : F)) := fun h => h12 (congrArg Prod.fst h)
  have hp13 : (x0, (0 : F)) ≠ (w ^ 2 * x0, (0 : F)) := fun h => h13 (congrArg Prod.fst h)
  have hp23 : (w * x0, (0 : F)) ≠ (w ^ 2 * x0, (0 : F)) := fun h => h23 (congrArg Prod.fst h)
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
  · simp [hp23]
  · simp [hp12, hp13]

/-- Main 0-or-3 dichotomy over any finite field containing a primitive cube root of unity w. -/
theorem twoTorsionAffine_card_zero_or_three {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {w b : F} (hw : w ^ 2 + w + 1 = 0) (hw1 : w ≠ 1) (hb : b ≠ 0) :
    (twoTorsionAffine b).card = 0 ∨ (twoTorsionAffine b).card = 3 := by
  by_cases h : ∃ x0 : F, x0 ^ 3 = -b
  · rcases h with ⟨x0, hx0⟩
    right
    exact twoTorsionAffine_card_three_of_root hw hw1 hb hx0
  · left
    rw [twoTorsionAffine_eq_empty_of_no_root h]
    exact Finset.card_empty

/-! ### Part 3: Complete prime-field classification over ZMod p -/

/-- Helper: every prime p with p % 3 = 1 satisfies p >= 7. -/
theorem prime_ge_seven_of_mod3_eq1 {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1) : 7 ≤ p := by
  have hp2 : 2 ≤ p := hp.two_le
  have hp4 : p ≠ 4 := by
    intro h
    rw [h] at hp
    norm_num at hp
  omega

/-- For any prime p with p % 3 = 1, ZMod p contains a primitive cube root of unity w
satisfying w^2 + w + 1 = 0 and w != 1. -/
theorem exists_primitive_cube_root_zmod {p : ℕ} [Fact p.Prime] (hp3 : p % 3 = 1) :
    ∃ w : ZMod p, w ^ 2 + w + 1 = 0 ∧ w ≠ 1 := by
  have hp : p.Prime := Fact.out
  have hp_ge7 : 7 ≤ p := prime_ge_seven_of_mod3_eq1 hp hp3
  have hcard : Fintype.card (ZMod p)ˣ = p - 1 := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime hp]
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, hcard]
  have hdvd3 : 3 ∣ (p - 1) := by omega
  set q : ℕ := (p - 1) / 3
  have h3q : 3 * q = p - 1 := Nat.mul_div_cancel' hdvd3
  have hq_pos : 0 < q := by omega
  have hq_lt : q < p - 1 := by omega
  set u : (ZMod p)ˣ := g ^ q
  have hu3 : u ^ 3 = 1 := by
    change (g ^ q) ^ 3 = 1
    rw [← pow_mul, mul_comm, h3q, ← hord, pow_orderOf_eq_one]
  have hu_ne1 : u ≠ 1 := by
    intro hu1
    have hd : orderOf g ∣ q := orderOf_dvd_of_pow_eq_one hu1
    rw [hord] at hd
    exact Nat.not_lt.mpr (Nat.le_of_dvd hq_pos hd) hq_lt
  refine ⟨(u : ZMod p), ?_, ?_⟩
  · have hw3 : (u : ZMod p) ^ 3 = 1 := by
      rw [← Units.val_pow_eq_pow_val, hu3]
      rfl
    have hw_ne1 : (u : ZMod p) ≠ 1 := fun h1 => hu_ne1 (Units.ext h1)
    have hfac : ((u : ZMod p) - 1) * ((u : ZMod p) ^ 2 + (u : ZMod p) + 1) = 0 := by
      linear_combination hw3
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hw_ne1)
  · exact fun h1 => hu_ne1 (Units.ext h1)

/-- Euler's cubic criterion in ZMod p (p prime, p % 3 = 1):
for b != 0, -b has a cube root in ZMod p iff b ^ ((p - 1) / 3) = 1. -/
theorem exists_cube_root_neg_iff_euler {p : ℕ} [Fact p.Prime] (hp3 : p % 3 = 1)
    {b : ZMod p} (hb : b ≠ 0) :
    (∃ x : ZMod p, x ^ 3 = -b) ↔ b ^ ((p - 1) / 3) = 1 := by
  have hp : p.Prime := Fact.out
  have hp_ge7 : 7 ≤ p := prime_ge_seven_of_mod3_eq1 hp hp3
  have hp_odd : p % 2 = 1 := by
    rcases hp.eq_two_or_odd with rfl | hodd
    · omega
    · exact hodd
  have hdvd3 : 3 ∣ (p - 1) := by omega
  set q : ℕ := (p - 1) / 3
  have h3q : 3 * q = p - 1 := Nat.mul_div_cancel' hdvd3
  have hq_even : Even q := by
    refine ⟨q / 2, ?_⟩
    omega
  have hneg_pow : (-b) ^ q = b ^ q := by
    rw [neg_eq_neg_one_mul, mul_pow, Even.neg_one_pow hq_even, one_mul]
  constructor
  · rintro ⟨x, hx⟩
    have hx_ne : x ≠ 0 := twoTorsion_x_ne_zero hb hx
    rw [← hneg_pow, ← hx, ← pow_mul, h3q]
    exact ZMod.pow_card_sub_one_eq_one hx_ne
  · intro heuler
    have hnb_ne : -b ≠ 0 := neg_ne_zero.mpr hb
    have hcard : Fintype.card (ZMod p)ˣ = p - 1 := by
      rw [ZMod.card_units_eq_totient, Nat.totient_prime hp]
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
    have hord : orderOf g = p - 1 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, hcard]
    set v : (ZMod p)ˣ := Units.mk0 (-b) hnb_ne
    obtain ⟨k, hk⟩ := hg v
    dsimp only at hk
    have hord_pos : 0 < orderOf g := by omega
    set n : ℕ := (k % (orderOf g : ℤ)).toNat
    have hn_eq : g ^ n = v := by
      have hmod_nonneg : 0 ≤ k % (orderOf g : ℤ) :=
        Int.emod_nonneg k (by exact_mod_cast hord_pos.ne')
      have hcast : (n : ℤ) = k % (orderOf g : ℤ) := Int.toNat_of_nonneg hmod_nonneg
      rw [← zpow_natCast, hcast, zpow_mod_orderOf, hk]
    have hvq : v ^ q = 1 := by
      apply Units.ext
      change (-b) ^ q = (1 : ZMod p)
      rw [hneg_pow, heuler]
    have hgnq : g ^ (n * q) = 1 := by
      rw [pow_mul, hn_eq, hvq]
    have hdvd_nq : orderOf g ∣ n * q := orderOf_dvd_of_pow_eq_one hgnq
    rw [hord, ← h3q] at hdvd_nq
    have hq_pos : 0 < q := by omega
    have h3_dvd_n : 3 ∣ n := by
      have hcomm : q * 3 ∣ q * n := by simpa [mul_comm] using hdvd_nq
      exact (Nat.mul_dvd_mul_iff_left hq_pos).mp hcomm
    obtain ⟨m, hm⟩ := h3_dvd_n
    refine ⟨((g ^ m : (ZMod p)ˣ) : ZMod p), ?_⟩
    have hpow3 : (g ^ m) ^ 3 = v := by
      rw [← pow_mul, mul_comm, ← hm, hn_eq]
    rw [← Units.val_pow_eq_pow_val, hpow3]
    rfl

/-- Exact affine 2-torsion cardinality over ZMod p when p % 3 = 1:
3 if b ^ ((p - 1) / 3) = 1, else 0. -/
theorem twoTorsionAffine_card_mod3_eq1 {p : ℕ} [Fact p.Prime] (hp3 : p % 3 = 1)
    {b : ZMod p} (hb : b ≠ 0) :
    (twoTorsionAffine b).card = if b ^ ((p - 1) / 3) = 1 then 3 else 0 := by
  obtain ⟨w, hw, hw1⟩ := exists_primitive_cube_root_zmod (p := p) hp3
  by_cases he : b ^ ((p - 1) / 3) = 1
  · simp only [he, ↓reduceIte]
    obtain ⟨x0, hx0⟩ := (exists_cube_root_neg_iff_euler hp3 hb).mpr he
    exact twoTorsionAffine_card_three_of_root hw hw1 hb hx0
  · simp only [he, ↓reduceIte]
    have hno : ¬ ∃ x0 : ZMod p, x0 ^ 3 = -b := fun h =>
      he ((exists_cube_root_neg_iff_euler hp3 hb).mp h)
    rw [twoTorsionAffine_eq_empty_of_no_root hno]
    exact Finset.card_empty

/-- Explicit 0-or-3 dichotomy over ZMod p for every prime p = 1 mod 3 and nonzero b. -/
theorem twoTorsionAffine_card_zero_or_three_zmod {p : ℕ} [Fact p.Prime] (hp3 : p % 3 = 1)
    {b : ZMod p} (hb : b ≠ 0) :
    (twoTorsionAffine b).card = 0 ∨ (twoTorsionAffine b).card = 3 := by
  rw [twoTorsionAffine_card_mod3_eq1 hp3 hb]
  split_ifs <;> simp

/-- When p % 3 = 2 (supersingular j=0 case), x -> x^3 is a bijection on ZMod p with
inverse y -> y ^ ((2 * p - 1) / 3), so -b has a unique cube root and affine 2-torsion card = 1. -/
theorem cube_root_unique_mod3_eq2 {p : ℕ} [Fact p.Prime] (hp3 : p % 3 = 2)
    (b x : ZMod p) :
    x ^ 3 = -b ↔ x = (-b) ^ ((2 * p - 1) / 3) := by
  have hp : p.Prime := Fact.out
  have hp2 : 2 ≤ p := hp.two_le
  set e : ℕ := (2 * p - 1) / 3
  have h3e : 3 * e = (p - 1) * 2 + 1 := by omega
  have he_pos : 1 ≤ e := by omega
  have hpow : ∀ z : ZMod p, z ^ (3 * e) = z := by
    intro z
    by_cases hz : z = 0
    · subst hz
      rw [zero_pow (by omega)]
    · rw [h3e, pow_succ, pow_mul, ZMod.pow_card_sub_one_eq_one hz, one_pow, one_mul]
  constructor
  · intro hx
    calc
      x = x ^ (3 * e) := (hpow x).symm
      _ = (x ^ 3) ^ e := by rw [pow_mul]
      _ = (-b) ^ e := by rw [hx]
  · intro hx
    rw [hx, ← pow_mul, mul_comm, hpow (-b)]

theorem twoTorsionAffine_eq_singleton_mod3_eq2 {p : ℕ} [Fact p.Prime] (hp3 : p % 3 = 2)
    (b : ZMod p) :
    twoTorsionAffine b = {((-b) ^ ((2 * p - 1) / 3), (0 : ZMod p))} := by
  ext ⟨x, y⟩
  simp only [twoTorsionAffine, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_singleton, Prod.mk.injEq]
  rw [cube_root_unique_mod3_eq2 hp3 b x]
  tauto

theorem twoTorsionAffine_card_mod3_eq2 {p : ℕ} [Fact p.Prime] (hp3 : p % 3 = 2)
    (b : ZMod p) :
    (twoTorsionAffine b).card = 1 := by
  rw [twoTorsionAffine_eq_singleton_mod3_eq2 hp3 b, Finset.card_singleton]

/-- When p = 3, Frobenius x^3 = x gives a unique root x = -b (singular curve). -/
theorem twoTorsionAffine_card_p_eq_3 (b : ZMod 3) :
    (twoTorsionAffine b).card = 1 := by
  have hset : twoTorsionAffine b = {(-b, (0 : ZMod 3))} := by
    ext ⟨x, y⟩
    simp only [twoTorsionAffine, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton, Prod.mk.injEq]
    have hfr : x ^ 3 = x := ZMod.pow_card x
    rw [hfr]
    tauto
  rw [hset, Finset.card_singleton]

/-- Complete prime-field master theorem: exact affine 2-torsion count on E_b / F_p
for EVERY prime p and EVERY nonzero b in ZMod p. -/
theorem twoTorsionAffine_card_prime {p : ℕ} [Fact p.Prime] {b : ZMod p} (hb : b ≠ 0) :
    (twoTorsionAffine b).card =
      if p % 3 = 1 then (if b ^ ((p - 1) / 3) = 1 then 3 else 0) else 1 := by
  have hp : p.Prime := Fact.out
  have hmod : p % 3 = 0 ∨ p % 3 = 1 ∨ p % 3 = 2 := by omega
  rcases hmod with h0 | h1 | h2
  · have hp3 : p = 3 := by
      have hd : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
      exact ((Nat.dvd_prime hp).mp hd).resolve_left (by norm_num) |>.symm
    subst hp3
    change (twoTorsionAffine b).card = 1
    exact twoTorsionAffine_card_p_eq_3 b
  · simp only [h1, ↓reduceIte]
    exact twoTorsionAffine_card_mod3_eq1 h1 hb
  · have hne1 : p % 3 ≠ 1 := by omega
    simp only [hne1, ↓reduceIte]
    exact twoTorsionAffine_card_mod3_eq2 h2 b

/-- Complete projective 2-torsion group order #E_b(F_p)[2] in {1, 2, 4} for every prime p and b != 0. -/
theorem twoTorsionTotalCard_prime {p : ℕ} [Fact p.Prime] {b : ZMod p} (hb : b ≠ 0) :
    twoTorsionTotalCard b =
      if p % 3 = 1 then (if b ^ ((p - 1) / 3) = 1 then 4 else 1) else 2 := by
  unfold twoTorsionTotalCard
  rw [twoTorsionAffine_card_prime hb]
  split_ifs <;> rfl

end ECDLP.R974J0
