import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic

/-!
# `ECDLP.R1009.H3`: sextic-class partition and free-orbit divisibility

For prime-order j = 0 CM curves E_b / F_p : y^2 = x^3 + b over
pseudo-Mersenne primes p = 2^k - c = 6m + 1 = 1 (mod 6), this file proves
with zero `sorry`, no custom axioms and only standard Lean axioms:

1. In a finite cyclic group of order m * 6, the elements x with
   x^(3m) != 1 and x^(2m) != 1 number exactly 2*m (plus an abstract
   Fin (m*6) residue-counting lemma proving the 2m residue classes mod 6).
2. The sixth-power image has exactly m elements; consequently the
   primitive and nonprimitive sextic classes exhaust the 6m elements as
   6m = 2m + 4m.
3. Instantiating to (ZMod p)^* for p prime with 6 | p - 1 gives
   card {b != 0 : b^((p-1)/2) != 1 and b^((p-1)/3) != 1} = 2m,
   card {b != 0 : b^((p-1)/2) = 1 or b^((p-1)/3) = 1} = 4m,
   card {b != 0 : b is a sixth power} = m, and b^((p-1)/2) != 1 implies
   b^((p-1)/2) = -1 (for b != 0).
4. The shifted CM norm identity 4r = (t - 2)^2 + 3c^2 (from 4p = t^2 + 3c^2
   and r = p + 1 - t) together with 3 not dividing prime r forces
   3 | (r - 1), and oddness forces 6 | (r - 1). This is the free-orbit
   divisibility condition for the order-6 group G_6 = <-1, phi>.
-/

namespace ECDLP.R1009

lemma t3 (q r : ℕ) (h : r < 6) :
    ((q*6 + r) % 2 = 1 ∧ (q*6 + r) % 3 ≠ 0) ↔ (r % 2 = 1 ∧ r % 3 ≠ 0) := by
  constructor <;> intro hh <;> omega

lemma card_fin6_prim :
    Fintype.card {r : Fin 6 // r.val % 2 = 1 ∧ r.val % 3 ≠ 0} = 2 := by
  decide

lemma card_fin_prim (m : ℕ) :
    Fintype.card {i : Fin (m*6) // i.val % 2 = 1 ∧ i.val % 3 ≠ 0} = 2*m := by
  let e : Fin m × Fin 6 ≃ Fin (m*6) := finProdFinEquiv
  have he_val : ∀ (q : Fin m) (r : Fin 6), (e (q, r)).val = q.val * 6 + r.val := by
    intro q r
    simp [e, finProdFinEquiv]
    omega
  let eSub : {i : Fin (m*6) // i.val % 2 = 1 ∧ i.val % 3 ≠ 0} ≃
      {p : Fin m × Fin 6 // p.2.val % 2 = 1 ∧ p.2.val % 3 ≠ 0} :=
  { toFun := fun i => ⟨e.symm i.1, by
      have hval : (e (e.symm i.1)).val = i.1.val := by rw [e.apply_symm_apply]
      have hv2 : (e (e.symm i.1)).val = (e.symm i.1).1.val * 6 + (e.symm i.1).2.val := by
        simpa using he_val (e.symm i.1).1 (e.symm i.1).2
      rw [hv2] at hval
      exact (t3 (e.symm i.1).1.val (e.symm i.1).2.val (e.symm i.1).2.isLt).mp (hval ▸ i.2)⟩,
    invFun := fun p => ⟨e p.1, by
      have hv2 := he_val p.1.1 p.1.2
      have := (t3 p.1.1.val p.1.2.val p.1.2.isLt).mpr p.2
      rw [hv2]
      exact this⟩,
    left_inv := by
      intro i; apply Subtype.ext; simp,
    right_inv := by
      intro p; apply Subtype.ext; simp }
  have hcard1 := Fintype.card_congr eSub
  have hprod : Fintype.card {p : Fin m × Fin 6 // p.2.val % 2 = 1 ∧ p.2.val % 3 ≠ 0} = m * 2 := by
    let eProd : {p : Fin m × Fin 6 // p.2.val % 2 = 1 ∧ p.2.val % 3 ≠ 0} ≃
        Fin m × {r : Fin 6 // r.val % 2 = 1 ∧ r.val % 3 ≠ 0} :=
    { toFun := fun p => (p.1.1, ⟨p.1.2, p.2⟩),
      invFun := fun q => ⟨(q.1, q.2.1), q.2.2⟩,
      left_inv := by intro p; apply Subtype.ext; simp,
      right_inv := by intro q; simp }
    rw [Fintype.card_congr eProd, Fintype.card_prod, card_fin6_prim, Fintype.card_fin]
  rw [hcard1, hprod]
  omega

theorem exists_gen_fin (G : Type*) [CommGroup G] [Fintype G] [IsCyclic G] :
    ∃ (g : G), orderOf g = Fintype.card G ∧
      ∀ x : G, ∃ i < Fintype.card G, x = g ^ i := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
  have hord : orderOf g = Fintype.card G := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card]
  have hpos : 0 < Fintype.card G := Fintype.card_pos_iff.mpr ⟨1⟩
  have hgn : g ^ Fintype.card G = 1 := by
    rw [← hord]; exact pow_orderOf_eq_one g
  have hrep : ∀ x : G, ∃ i < Fintype.card G, x = g ^ i := by
    intro x
    obtain ⟨i, hi⟩ := hg x
    change g ^ i = x at hi
    refine ⟨(i % (Fintype.card G : ℤ)).toNat, ?_, ?_⟩
    · have hr0 : 0 ≤ i % (Fintype.card G : ℤ) := Int.emod_nonneg i (by exact_mod_cast hpos.ne')
      have hrlt : i % (Fintype.card G : ℤ) < (Fintype.card G : ℤ) := Int.emod_lt_of_pos i (by exact_mod_cast hpos)
      have ht : ((i % (Fintype.card G : ℤ)).toNat : ℤ) = i % (Fintype.card G : ℤ) := Int.toNat_of_nonneg hr0
      omega
    · rw [← hi]
      have hdecomp : i = (Fintype.card G : ℤ) * (i / (Fintype.card G : ℤ)) + (i % (Fintype.card G : ℤ)) := by
        exact (Int.mul_ediv_add_emod i (Fintype.card G : ℤ)).symm
      have hmodnonneg : 0 ≤ i % (Fintype.card G : ℤ) := Int.emod_nonneg i (by exact_mod_cast hpos.ne')
      conv_lhs => rw [hdecomp]
      rw [zpow_add, zpow_mul]
      have h1 : g ^ (Fintype.card G : ℤ) = 1 := by
        rw [zpow_natCast]; exact hgn
      rw [h1]
      have h2 : (1 : G) ^ (i / (Fintype.card G : ℤ)) = 1 := by simp
      rw [h2, one_mul, ← zpow_natCast, Int.toNat_of_nonneg hmodnonneg]
  exact ⟨g, hord, hrep⟩

theorem fin_pow_primitive_iff (G : Type*) [CommGroup G] (g : G) (m : ℕ) (hm : 0 < m)
    (hord : orderOf g = m * 6) (i : Fin (m * 6)) :
    ((g ^ i.val) ^ (3 * m) ≠ 1 ∧ (g ^ i.val) ^ (2 * m) ≠ 1) ↔
      (i.val % 2 = 1 ∧ i.val % 3 ≠ 0) := by
  have h3m : 0 < 3 * m := by omega
  have h2m : 0 < 2 * m := by omega
  have h2 : (g ^ i.val) ^ (3 * m) = 1 ↔ i.val % 2 = 0 := by
    let a := i.val
    change (g ^ a) ^ (3 * m) = 1 ↔ a % 2 = 0
    rw [← pow_mul, ← orderOf_dvd_iff_pow_eq_one, hord]
    have h6 : m * 6 = 2 * (3 * m) := by ring
    rw [h6]
    have hdvd : 2 * (3 * m) ∣ a * (3 * m) ↔ 2 ∣ a :=
      Nat.mul_dvd_mul_iff_right h3m
    rw [hdvd, Nat.dvd_iff_mod_eq_zero]
  have h3 : (g ^ i.val) ^ (2 * m) = 1 ↔ i.val % 3 = 0 := by
    let a := i.val
    change (g ^ a) ^ (2 * m) = 1 ↔ a % 3 = 0
    rw [← pow_mul, ← orderOf_dvd_iff_pow_eq_one, hord]
    have h6 : m * 6 = 3 * (2 * m) := by ring
    rw [h6]
    have hdvd : 3 * (2 * m) ∣ a * (2 * m) ↔ 3 ∣ a :=
      Nat.mul_dvd_mul_iff_right h2m
    rw [hdvd, Nat.dvd_iff_mod_eq_zero]
  constructor
  · intro hh
    constructor
    · have hne : i.val % 2 ≠ 0 := fun h => hh.1 (h2.mpr h)
      omega
    · intro hzero
      exact hh.2 (h3.mpr hzero)
  · intro hh
    constructor
    · intro hone
      have h0 := h2.mp hone
      omega
    · intro hone
      have h0 := h3.mp hone
      omega

theorem cyclic_primitive_count (G : Type*) [CommGroup G] [Fintype G] [IsCyclic G] [DecidableEq G]
    (m : ℕ) (hm : 0 < m) (hcard : Fintype.card G = m * 6) :
    Fintype.card {x : G // x ^ (3 * m) ≠ 1 ∧ x ^ (2 * m) ≠ 1} = 2 * m := by
  obtain ⟨g, hord, hrep⟩ := exists_gen_fin G
  rw [hcard] at hord hrep
  let f : Fin (m * 6) → G := fun i => g ^ i.val
  have hf_surj : Function.Surjective f := by
    intro x
    obtain ⟨i, hi, hix⟩ := hrep x
    exact ⟨⟨i, hi⟩, hix.symm⟩
  have hf_inj : Function.Injective f := by
    intro i j hij
    have hmod : (i.val : ℕ) ≡ (j.val : ℕ) [MOD orderOf g] := by
      exact (pow_eq_pow_iff_modEq).mp hij
    rw [hord] at hmod
    exact Fin.ext (hmod.eq_of_lt_of_lt i.isLt j.isLt)
  let e : Fin (m * 6) ≃ G := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩
  have he : ∀ i, e i = g ^ i.val := by intro i; rfl
  let eSub : {i : Fin (m * 6) // (g ^ i.val) ^ (3 * m) ≠ 1 ∧ (g ^ i.val) ^ (2 * m) ≠ 1} ≃
      {x : G // x ^ (3 * m) ≠ 1 ∧ x ^ (2 * m) ≠ 1} :=
  { toFun := fun i => ⟨e i.1, by rw [he i.1]; exact i.2⟩,
    invFun := fun x => ⟨e.symm x.1, by
      change (e (e.symm x.1)) ^ (3 * m) ≠ 1 ∧ (e (e.symm x.1)) ^ (2 * m) ≠ 1
      rw [e.apply_symm_apply]
      exact x.2⟩,
    left_inv := by intro i; apply Subtype.ext; simp [e.symm_apply_apply],
    right_inv := by intro x; apply Subtype.ext; simp [e.apply_symm_apply] }
  have h1 := Fintype.card_congr eSub
  let ePred : {i : Fin (m * 6) // (g ^ i.val) ^ (3 * m) ≠ 1 ∧ (g ^ i.val) ^ (2 * m) ≠ 1} ≃
      {i : Fin (m * 6) // i.val % 2 = 1 ∧ i.val % 3 ≠ 0} :=
  { toFun := fun i => ⟨i.1, (fin_pow_primitive_iff G g m hm hord i.1).mp i.2⟩,
    invFun := fun i => ⟨i.1, (fin_pow_primitive_iff G g m hm hord i.1).mpr i.2⟩,
    left_inv := by intro i; rfl,
    right_inv := by intro i; rfl }
  rw [← h1, Fintype.card_congr ePred, card_fin_prim m]

lemma modEq_six_dvd (m j i : ℕ) (h : (j * 6) ≡ i [MOD m * 6]) : 6 ∣ i := by
  have hdiv : 6 ∣ m * 6 := ⟨m, by ring⟩
  have h6 : (j * 6) ≡ i [MOD 6] := h.of_dvd hdiv
  have h6eq : (j * 6) % 6 = i % 6 := by simpa [Nat.ModEq] using h6
  have hleft : (j * 6) % 6 = 0 := by omega
  have hright : i % 6 = 0 := by omega
  exact Nat.dvd_iff_mod_eq_zero.mpr hright

theorem cyclic_sixth_power_count (G : Type*) [CommGroup G] [Fintype G] [IsCyclic G] [DecidableEq G]
    (m : ℕ) (_hm : 0 < m) (hcard : Fintype.card G = m * 6) :
    Fintype.card {x : G // ∃ y : G, y ^ 6 = x} = m := by
  obtain ⟨g, hord, hrep⟩ := exists_gen_fin G
  rw [hcard] at hord hrep
  let f : Fin (m * 6) → G := fun i => g ^ i.val
  have hf_surj : Function.Surjective f := by
    intro x
    obtain ⟨i, hi, hix⟩ := hrep x
    exact ⟨⟨i, hi⟩, hix.symm⟩
  have hf_inj : Function.Injective f := by
    intro i j hij
    have hmod : (i.val : ℕ) ≡ (j.val : ℕ) [MOD orderOf g] := by
      exact (pow_eq_pow_iff_modEq).mp hij
    rw [hord] at hmod
    exact Fin.ext (hmod.eq_of_lt_of_lt i.isLt j.isLt)
  let e : Fin (m * 6) ≃ G := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩
  have he : ∀ i, e i = g ^ i.val := by intro i; rfl
  let ePow : {x : G // ∃ y : G, y ^ 6 = x} ≃ {i : Fin (m * 6) // 6 ∣ i.val} :=
  { toFun := fun x =>
      let i := e.symm x.1
      ⟨i, by
        obtain ⟨y, hy⟩ := x.2
        let j := e.symm y
        have hje : e j = y := e.apply_symm_apply y
        have hie : e i = x.1 := e.apply_symm_apply x.1
        have hpow : (g ^ j.val) ^ 6 = g ^ i.val := by
          calc (g ^ j.val) ^ 6 = (e j) ^ 6 := by rw [he j]
            _ = y ^ 6 := by rw [hje]
            _ = x.1 := hy
            _ = e i := hie.symm
            _ = g ^ i.val := he i
        rw [← pow_mul] at hpow
        let a := j.val
        let b := i.val
        have hpow2 : g ^ (a * 6) = g ^ b := by simpa [a, b] using hpow
        have hmod0 : (a * 6) ≡ b [MOD orderOf g] := (pow_eq_pow_iff_modEq).mp hpow2
        rw [hord] at hmod0
        exact modEq_six_dvd m a b hmod0⟩,
    invFun := fun i =>
      ⟨e i.1, by
        obtain ⟨q, hq⟩ := i.2
        have hqlt : q < m := by omega
        have hqlt' : q < m * 6 := by omega
        refine ⟨e ⟨q, hqlt'⟩, ?_⟩
        rw [he ⟨q, hqlt'⟩, he i.1]
        have hqeq : q * 6 = i.1.val := by omega
        rw [← pow_mul, hqeq]⟩,
    left_inv := by
      intro x; apply Subtype.ext; simp [e.apply_symm_apply],
    right_inv := by
      intro i; apply Subtype.ext; simp [e.symm_apply_apply] }
  have hcard1 := Fintype.card_congr ePow
  let eDiv : {i : Fin (m * 6) // 6 ∣ i.val} ≃ Fin m :=
  { toFun := fun i => ⟨i.1.val / 6, by
      obtain ⟨q, hq⟩ := i.2
      have hdiv : i.1.val / 6 = q := by
        rw [hq]; omega
      rw [hdiv]; omega⟩,
    invFun := fun q => ⟨⟨q.val * 6, by omega⟩, ⟨q.val, by ring⟩⟩,
    left_inv := by
      intro i
      apply Subtype.ext
      apply Fin.ext
      obtain ⟨q, hq⟩ := i.2
      have hdiv : i.1.val / 6 = q := by omega
      change ((i.1.val / 6) * 6) = i.1.val
      rw [hdiv]
      rw [hq]
      omega,
    right_inv := by intro q; apply Fin.ext; simp }
  rw [hcard1, Fintype.card_congr eDiv, Fintype.card_fin]

theorem cyclic_nonprimitive_count (G : Type*) [CommGroup G] [Fintype G] [IsCyclic G] [DecidableEq G]
    (m : ℕ) (hm : 0 < m) (hcard : Fintype.card G = m * 6) :
    Fintype.card {x : G // x ^ (3 * m) = 1 ∨ x ^ (2 * m) = 1} = 4 * m := by
  classical
  have hprim := cyclic_primitive_count G m hm hcard
  let eComp : {x : G // ¬ (x ^ (3 * m) ≠ 1 ∧ x ^ (2 * m) ≠ 1)} ≃
      {x : G // x ^ (3 * m) = 1 ∨ x ^ (2 * m) = 1} :=
  { toFun := fun x => ⟨x.1, by
      by_contra h
      apply x.2
      constructor
      · intro hp; exact h (Or.inl hp)
      · intro hq; exact h (Or.inr hq)⟩,
    invFun := fun x => ⟨x.1, by
      intro h
      rcases x.2 with hp | hq
      · exact h.1 hp
      · exact h.2 hq⟩,
    left_inv := by intro x; rfl,
    right_inv := by intro x; rfl }
  have hcompl := Fintype.card_subtype_compl (fun x : G => x ^ (3 * m) ≠ 1 ∧ x ^ (2 * m) ≠ 1)
  rw [Fintype.card_congr eComp] at hcompl
  rw [hcompl, hcard, hprim]
  omega

def nzEquiv (p : ℕ) [Fact p.Prime] : (ZMod p)ˣ ≃ {b : ZMod p // b ≠ 0} :=
{ toFun := fun u => ⟨(u : ZMod p), Units.ne_zero u⟩,
  invFun := fun b => Units.mk0 b.1 b.2,
  left_inv := by
    intro u
    apply Units.ext
    rfl,
  right_inv := by
    intro b
    apply Subtype.ext
    rfl }

theorem field_nonzero_card (p : ℕ) [Fact p.Prime] :
    Fintype.card {b : ZMod p // b ≠ 0} = p - 1 := by
  rw [← Fintype.card_congr (nzEquiv p)]
  rw [ZMod.card_units]

lemma units_val_pow_ne_one_iff (p : ℕ) [Fact p.Prime] (u : (ZMod p)ˣ) (e : ℕ) :
    ((u : ZMod p) ^ e ≠ 1) ↔ (u ^ e ≠ 1) := by
  constructor
  · intro h hu
    apply h
    have : ((u ^ e : (ZMod p)ˣ) : ZMod p) = 1 := by rw [hu]; rfl
    simpa [Units.val_pow_eq_pow_val] using this
  · intro h hv
    apply h
    apply Units.ext
    simpa [Units.val_pow_eq_pow_val] using hv

lemma card_units_subtype_eq_nonzero (p : ℕ) [Fact p.Prime]
    (P : ZMod p → Prop) [DecidablePred P] :
    Fintype.card {u : (ZMod p)ˣ // P (u : ZMod p)} =
      Fintype.card {b : ZMod p // b ≠ 0 ∧ P b} := by
  let e : (ZMod p)ˣ ≃ {b : ZMod p // b ≠ 0} := nzEquiv p
  let eSub : {u : (ZMod p)ˣ // P (u : ZMod p)} ≃ {b : ZMod p // b ≠ 0 ∧ P b} :=
  { toFun := fun u => ⟨(u.1 : ZMod p), ⟨Units.ne_zero u.1, u.2⟩⟩,
    invFun := fun b => ⟨e.symm ⟨b.1, b.2.1⟩, by
      have hv : ((e.symm ⟨b.1, b.2.1⟩ : (ZMod p)ˣ) : ZMod p) = b.1 := by
        rfl
      rw [hv]
      exact b.2.2⟩,
    left_inv := by
      intro u
      apply Subtype.ext
      apply Units.ext
      rfl,
    right_inv := by
      intro b
      apply Subtype.ext
      rfl }
  exact Fintype.card_congr eSub

theorem units_primitive_card (p : ℕ) [Fact p.Prime] (h6 : 6 ∣ p - 1) :
    Fintype.card {u : (ZMod p)ˣ //
      (u : ZMod p) ^ ((p - 1) / 2) ≠ 1 ∧ (u : ZMod p) ^ ((p - 1) / 3) ≠ 1}
      = 2 * ((p - 1) / 6) := by
  let m := (p - 1) / 6
  have hp1 : p - 1 = 6 * m := by
    dsimp [m]
    rw [mul_comm]
    exact (Nat.div_mul_cancel h6).symm
  have hmpos : 0 < m := by
    have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    omega
  have h2exp : (p - 1) / 2 = 3 * m := by omega
  have h3exp : (p - 1) / 3 = 2 * m := by omega
  have hcard : Fintype.card (ZMod p)ˣ = m * 6 := by
    rw [ZMod.card_units]
    omega
  let eSub : {u : (ZMod p)ˣ //
      (u : ZMod p) ^ ((p - 1) / 2) ≠ 1 ∧ (u : ZMod p) ^ ((p - 1) / 3) ≠ 1} ≃
      {u : (ZMod p)ˣ // u ^ (3 * m) ≠ 1 ∧ u ^ (2 * m) ≠ 1} :=
  { toFun := fun u => ⟨u.1, by
      have h1 : ((u.1 : ZMod p) ^ (3 * m) ≠ 1) := by
        simpa [h2exp] using u.2.1
      have h2 : ((u.1 : ZMod p) ^ (2 * m) ≠ 1) := by
        simpa [h3exp] using u.2.2
      exact ⟨(units_val_pow_ne_one_iff p u.1 (3 * m)).mp h1,
             (units_val_pow_ne_one_iff p u.1 (2 * m)).mp h2⟩⟩,
    invFun := fun u => ⟨u.1, by
      have h1 : ((u.1 : ZMod p) ^ ((p - 1) / 2) ≠ 1) := by
        rw [h2exp]
        exact (units_val_pow_ne_one_iff p u.1 (3 * m)).mpr u.2.1
      have h2 : ((u.1 : ZMod p) ^ ((p - 1) / 3) ≠ 1) := by
        rw [h3exp]
        exact (units_val_pow_ne_one_iff p u.1 (2 * m)).mpr u.2.2
      exact ⟨h1, h2⟩⟩,
    left_inv := by intro u; rfl,
    right_inv := by intro u; rfl }
  rw [Fintype.card_congr eSub, cyclic_primitive_count (ZMod p)ˣ m hmpos hcard]

theorem field_primitive_card (p : ℕ) [Fact p.Prime] (h6 : 6 ∣ p - 1) :
    Fintype.card {b : ZMod p // b ≠ 0 ∧
      b ^ ((p - 1) / 2) ≠ 1 ∧ b ^ ((p - 1) / 3) ≠ 1}
      = 2 * ((p - 1) / 6) := by
  let P : ZMod p → Prop := fun b =>
    b ^ ((p - 1) / 2) ≠ 1 ∧ b ^ ((p - 1) / 3) ≠ 1
  have h := card_units_subtype_eq_nonzero p P
  have hu : Fintype.card {u : (ZMod p)ˣ // P (u : ZMod p)}
      = 2 * ((p - 1) / 6) := units_primitive_card p h6
  rw [← h]
  exact hu

lemma units_val_pow_eq_one_iff (p : ℕ) [Fact p.Prime] (u : (ZMod p)ˣ) (e : ℕ) :
    ((u : ZMod p) ^ e = 1) ↔ (u ^ e = 1) := by
  constructor
  · intro h
    apply Units.ext
    simpa [Units.val_pow_eq_pow_val] using h
  · intro h
    rw [← Units.val_pow_eq_pow_val, h]
    rfl

theorem units_nonprimitive_card (p : ℕ) [Fact p.Prime] (h6 : 6 ∣ p - 1) :
    Fintype.card {u : (ZMod p)ˣ //
      (u : ZMod p) ^ ((p - 1) / 2) = 1 ∨ (u : ZMod p) ^ ((p - 1) / 3) = 1}
      = 4 * ((p - 1) / 6) := by
  let m := (p - 1) / 6
  have hp1 : p - 1 = 6 * m := by
    dsimp [m]; rw [mul_comm]; exact (Nat.div_mul_cancel h6).symm
  have hmpos : 0 < m := by
    have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    omega
  have h2exp : (p - 1) / 2 = 3 * m := by omega
  have h3exp : (p - 1) / 3 = 2 * m := by omega
  have hcard : Fintype.card (ZMod p)ˣ = m * 6 := by
    rw [ZMod.card_units]; omega
  let eSub : {u : (ZMod p)ˣ //
      (u : ZMod p) ^ ((p - 1) / 2) = 1 ∨ (u : ZMod p) ^ ((p - 1) / 3) = 1} ≃
      {u : (ZMod p)ˣ // u ^ (3 * m) = 1 ∨ u ^ (2 * m) = 1} :=
  { toFun := fun u => ⟨u.1, by
      rcases u.2 with h1 | h2
      · left
        have hv : ((u.1 : ZMod p) ^ (3 * m) = 1) := by simpa [h2exp] using h1
        exact (units_val_pow_eq_one_iff p u.1 (3 * m)).mp hv
      · right
        have hv : ((u.1 : ZMod p) ^ (2 * m) = 1) := by simpa [h3exp] using h2
        exact (units_val_pow_eq_one_iff p u.1 (2 * m)).mp hv⟩,
    invFun := fun u => ⟨u.1, by
      rcases u.2 with h1 | h2
      · left
        rw [h2exp]
        exact (units_val_pow_eq_one_iff p u.1 (3 * m)).mpr h1
      · right
        rw [h3exp]
        exact (units_val_pow_eq_one_iff p u.1 (2 * m)).mpr h2⟩,
    left_inv := by intro u; rfl,
    right_inv := by intro u; rfl }
  rw [Fintype.card_congr eSub, cyclic_nonprimitive_count (ZMod p)ˣ m hmpos hcard]

theorem field_nonprimitive_card (p : ℕ) [Fact p.Prime] (h6 : 6 ∣ p - 1) :
    Fintype.card {b : ZMod p // b ≠ 0 ∧
      (b ^ ((p - 1) / 2) = 1 ∨ b ^ ((p - 1) / 3) = 1)}
      = 4 * ((p - 1) / 6) := by
  let P : ZMod p → Prop := fun b =>
    b ^ ((p - 1) / 2) = 1 ∨ b ^ ((p - 1) / 3) = 1
  have h := card_units_subtype_eq_nonzero p P
  have hu : Fintype.card {u : (ZMod p)ˣ // P (u : ZMod p)}
      = 4 * ((p - 1) / 6) := units_nonprimitive_card p h6
  rw [← h]
  exact hu

theorem field_sixth_power_card (p : ℕ) [Fact p.Prime] (h6 : 6 ∣ p - 1) :
    Fintype.card {b : ZMod p // b ≠ 0 ∧ ∃ y : ZMod p, y ^ 6 = b}
      = (p - 1) / 6 := by
  let m := (p - 1) / 6
  have hp1 : p - 1 = 6 * m := by
    dsimp [m]; rw [mul_comm]; exact (Nat.div_mul_cancel h6).symm
  have hmpos : 0 < m := by
    have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    omega
  have hcard : Fintype.card (ZMod p)ˣ = m * 6 := by
    rw [ZMod.card_units]; omega
  have hu := cyclic_sixth_power_count (ZMod p)ˣ m hmpos hcard
  let e6 : {u : (ZMod p)ˣ // ∃ v : (ZMod p)ˣ, v ^ 6 = u} ≃
      {b : ZMod p // b ≠ 0 ∧ ∃ y : ZMod p, y ^ 6 = b} :=
  { toFun := fun u => ⟨(u.1 : ZMod p), ⟨Units.ne_zero u.1, by
      obtain ⟨v, hv⟩ := u.2
      refine ⟨(v : ZMod p), ?_⟩
      rw [← Units.val_pow_eq_pow_val, hv]⟩⟩,
    invFun := fun b =>
      let y := Classical.choose b.2.2
      have hy : y ^ 6 = b.1 := Classical.choose_spec b.2.2
      have hyne : y ≠ 0 := by
        intro h0; rw [h0] at hy; simp at hy; exact b.2.1 hy.symm
      let v : (ZMod p)ˣ := Units.mk0 y hyne
      let u : (ZMod p)ˣ := Units.mk0 b.1 b.2.1
      ⟨u, ⟨v, by
        apply Units.ext
        change ((v : ZMod p) ^ 6) = (u : ZMod p)
        rw [show (v : ZMod p) = y from rfl]
        exact hy⟩⟩,
    left_inv := by
      intro u
      apply Subtype.ext
      apply Units.ext
      rfl,
    right_inv := by
      intro b
      apply Subtype.ext
      rfl }
  change Fintype.card {b : ZMod p // b ≠ 0 ∧ ∃ y : ZMod p, y ^ 6 = b} = m
  rw [← hu]
  exact (Fintype.card_congr e6).symm

section CMArithmetic

theorem cm_norm_identity (p r t c : ℤ)
    (hp : 4 * p = t ^ 2 + 3 * c ^ 2) (hr : r = p + 1 - t) :
    4 * r = (t - 2) ^ 2 + 3 * c ^ 2 := by
  rw [hr]
  linear_combination hp

theorem zmod3_sq (a : ZMod 3) : a ^ 2 = 0 ∨ a ^ 2 = 1 := by
  fin_cases a <;> decide

theorem zmod3_norm_reduction (r t c : ℤ)
    (h : 4 * r = (t - 2) ^ 2 + 3 * c ^ 2) :
    (r : ZMod 3) = ((t - 2 : ℤ) : ZMod 3) ^ 2 := by
  have hcast : ((4 * r : ℤ) : ZMod 3) = (((t - 2) ^ 2 + 3 * c ^ 2 : ℤ) : ZMod 3) := by
    rw [h]
  push_cast at hcast
  have h4 : (4 : ZMod 3) = 1 := by decide
  have h3 : (3 : ZMod 3) = 0 := by decide
  rw [h4, one_mul, h3, zero_mul, add_zero] at hcast
  simpa using hcast

theorem three_dvd_pred (r t c : ℤ)
    (h : 4 * r = (t - 2) ^ 2 + 3 * c ^ 2) (h3 : ¬ (3 : ℤ) ∣ r) :
    (3 : ℤ) ∣ r - 1 := by
  have hr : (r : ZMod 3) = ((t - 2 : ℤ) : ZMod 3) ^ 2 :=
    zmod3_norm_reduction r t c h
  have hsq := zmod3_sq ((t - 2 : ℤ) : ZMod 3)
  have hrne : (r : ZMod 3) ≠ 0 := by
    intro hz
    exact h3 ((ZMod.intCast_zmod_eq_zero_iff_dvd r 3).mp hz)
  have hr1 : (r : ZMod 3) = 1 := by
    rcases hsq with h0 | h1
    · rw [hr, h0] at hrne
      exact absurd rfl hrne
    · rw [hr, h1]
  have h0 : ((r - 1 : ℤ) : ZMod 3) = 0 := by
    push_cast
    rw [hr1]
    norm_num
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd (r - 1) 3).mp h0

theorem six_dvd_of_two_three (r : ℤ)
    (h2 : ¬ (2 : ℤ) ∣ r) (h3 : (3 : ℤ) ∣ r - 1) : (6 : ℤ) ∣ r - 1 := by
  have h2d : (2 : ℤ) ∣ r - 1 := by
    have h2' : r % 2 = 1 := by
      have h2'' : ¬(2 : ℤ) ∣ r := h2
      have h2''' : r % 2 = 0 ∨ r % 2 = 1 := by omega
      cases h2''' with
      | inl h => exfalso; exact h2'' (by omega)
      | inr h => exact h
    omega
  omega

theorem six_dvd_pred (r t c : ℤ)
    (h : 4 * r = (t - 2) ^ 2 + 3 * c ^ 2)
    (hodd : ¬ (2 : ℤ) ∣ r) (h3 : ¬ (3 : ℤ) ∣ r) :
    (6 : ℤ) ∣ r - 1 := by
  have h3d : (3 : ℤ) ∣ r - 1 := three_dvd_pred r t c h h3
  exact six_dvd_of_two_three r hodd h3d

theorem six_dvd_of_cm_data (p r t c : ℤ)
    (hp : 4 * p = t ^ 2 + 3 * c ^ 2) (hr : r = p + 1 - t)
    (hodd : ¬ (2 : ℤ) ∣ r) (h3 : ¬ (3 : ℤ) ∣ r) :
    (6 : ℤ) ∣ r - 1 := by
  have hnorm : 4 * r = (t - 2) ^ 2 + 3 * c ^ 2 :=
    cm_norm_identity p r t c hp hr
  exact six_dvd_pred r t c hnorm hodd h3

end CMArithmetic

abbrev IsPrimitiveCoeff (p : ℕ) (b : ZMod p) : Prop :=
  b ≠ 0 ∧ b ^ ((p - 1) / 2) ≠ 1 ∧ b ^ ((p - 1) / 3) ≠ 1

abbrev IsNonPrimitiveCoeff (p : ℕ) (b : ZMod p) : Prop :=
  b ≠ 0 ∧ (b ^ ((p - 1) / 2) = 1 ∨ b ^ ((p - 1) / 3) = 1)

abbrev IsSixthPowerCoeff (p : ℕ) (b : ZMod p) : Prop :=
  b ≠ 0 ∧ ∃ y : ZMod p, y ^ 6 = b

theorem sextic_class_partition (p : ℕ) [Fact p.Prime] (h6 : 6 ∣ p - 1) :
    Fintype.card {b : ZMod p // IsPrimitiveCoeff p b} = 2 * ((p - 1) / 6) ∧
    Fintype.card {b : ZMod p // IsNonPrimitiveCoeff p b} = 4 * ((p - 1) / 6) ∧
    Fintype.card {b : ZMod p // IsSixthPowerCoeff p b} = (p - 1) / 6 := by
  refine ⟨?_, ?_, ?_⟩
  · exact field_primitive_card p h6
  · exact field_nonprimitive_card p h6
  · exact field_sixth_power_card p h6

theorem free_orbit_divisibility (p r t c : ℤ)
    (hp : 4 * p = t ^ 2 + 3 * c ^ 2) (hr : r = p + 1 - t)
    (hodd : ¬ (2 : ℤ) ∣ r) (h3 : ¬ (3 : ℤ) ∣ r) :
    (6 : ℤ) ∣ r - 1 :=
  six_dvd_of_cm_data p r t c hp hr hodd h3

theorem half_pow_eq_neg_one (p : ℕ) [Fact p.Prime] (h6 : 6 ∣ p - 1) {b : ZMod p}
    (hb : b ≠ 0) (h : b ^ ((p - 1) / 2) ≠ 1) : b ^ ((p - 1) / 2) = -1 := by
  have hsq : (b ^ ((p - 1) / 2)) ^ 2 = 1 := by
    rw [← pow_mul]
    have h2 : (p - 1) / 2 * 2 = p - 1 := by
      have hd := Nat.div_mul_cancel h6
      have hcomm : (p - 1) / 6 * 6 = 6 * ((p - 1) / 6) := Nat.mul_comm _ _
      have hm : p - 1 = 6 * ((p - 1) / 6) := by omega
      omega
    rw [h2]
    exact ZMod.pow_card_sub_one_eq_one hb
  set x := b ^ ((p - 1) / 2)
  have hfac : (x - 1) * (x + 1) = 0 := by
    have : x * x = 1 := by simpa [sq] using hsq
    linear_combination this
  have hx1 : x - 1 ≠ 0 := sub_ne_zero.mpr h
  have hzero := (mul_eq_zero.mp hfac).resolve_left hx1
  linear_combination hzero


theorem H3 (p : ℕ) [Fact p.Prime] (h6 : 6 ∣ p - 1)
    (r t c : ℤ)
    (hpcm : 4 * (p : ℤ) = t ^ 2 + 3 * c ^ 2)
    (hr : r = (p : ℤ) + 1 - t)
    (hodd : ¬ (2 : ℤ) ∣ r) (h3 : ¬ (3 : ℤ) ∣ r) :
    Fintype.card {b : ZMod p // IsPrimitiveCoeff p b} = 2 * ((p - 1) / 6) ∧
    Fintype.card {b : ZMod p // IsNonPrimitiveCoeff p b} = 4 * ((p - 1) / 6) ∧
    Fintype.card {b : ZMod p // IsSixthPowerCoeff p b} = (p - 1) / 6 ∧
    (∀ b : ZMod p, b ≠ 0 → b ^ ((p - 1) / 2) ≠ 1 → b ^ ((p - 1) / 2) = -1) ∧
    (6 : ℤ) ∣ r - 1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact field_primitive_card p h6
  · exact field_nonprimitive_card p h6
  · exact field_sixth_power_card p h6
  · intro b hb h; exact half_pow_eq_neg_one p h6 hb h
  · exact six_dvd_of_cm_data (p : ℤ) r t c hpcm hr hodd h3



end ECDLP.R1009
