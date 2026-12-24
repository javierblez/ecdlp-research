import Mathlib
/-! # T-7786: Good-Reduction Homomorphism `E(Q) -> E(F_p)`, Torsion Injectivity (`p >= 3`), and `|E(Q)_tors| | #E(F_p)` -/
namespace TorsionReductionInjectivity
open WeierstrassCurve WeierstrassCurve.Affine
/-! ### Part 1: `p`-adic Local Ring `Z_(p)` -/
def IsPInt (p : ℕ) (q : ℚ) : Prop := ¬ (p ∣ q.den)
instance (p : ℕ) (q : ℚ) : Decidable (IsPInt p q) := inferInstanceAs (Decidable (¬ (p ∣ q.den)))
noncomputable def ModP (p : ℕ) (q : ℚ) : ZMod p := (q.num : ZMod p) * ((q.den : ZMod p))⁻¹
def IsPDiv (p k : ℕ) (q : ℚ) : Prop := IsPInt p q ∧ ((p : ℤ) ^ k ∣ q.num)
section PAdic
variable {p : ℕ} [Fact p.Prime]
lemma two_ne_zero_zmod (hp3 : 3 ≤ p) : (2 : ZMod p) ≠ 0 := by
  intro h
  have := Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h))
  omega
lemma den_ne_zero_zmod {q : ℚ} (hq : IsPInt p q) : (q.den : ZMod p) ≠ 0 :=
  fun h => hq ((ZMod.natCast_eq_zero_iff q.den p).mp h)
lemma rat_cross_mul {q : ℚ} {a : ℤ} {b : ℕ} (hb : b ≠ 0) (hq : q = (a : ℚ) / (b : ℚ)) :
    q.num * (b : ℤ) = a * (q.den : ℤ) :=
  Int.cast_injective (α := ℚ) (by
    have h1 := (Rat.num_div_den q).trans hq; push_cast
    field_simp [Nat.cast_ne_zero.mpr hb, Nat.cast_ne_zero.mpr (Nat.ne_of_gt q.pos)] at h1; linarith)
lemma ne0_of_not_dvd {b : ℕ} (h : ¬ (p ∣ b)) : (b : ℚ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (fun h0 => h (h0 ▸ dvd_zero p))
lemma zmod_ne0_of_not_dvd {b : ℕ} (h : ¬ (p ∣ b)) : (b : ZMod p) ≠ 0 :=
  fun h0 => h ((ZMod.natCast_eq_zero_iff b p).mp h0)
lemma int_eq_sgn_mul_natAbs (z : ℤ) :
    ∃ s : ℤ, (s = -1 ∨ s = 1) ∧ s.natAbs = 1 ∧ (z : ℚ) = (s : ℚ) * (z.natAbs : ℚ) := by
  by_cases h : z < 0
  · refine ⟨-1, Or.inl rfl, by decide, ?_⟩
    have hz : z + (z.natAbs : ℤ) = 0 := by omega
    have hq := congrArg (Int.cast (R := ℚ)) hz
    simp only [Int.cast_add, Int.cast_natCast, Int.cast_zero] at hq
    push_cast; linarith
  · refine ⟨1, Or.inr rfl, by decide, ?_⟩
    have hz : z = (z.natAbs : ℤ) := by omega
    have hq := congrArg (Int.cast (R := ℚ)) hz
    simp only [Int.cast_natCast] at hq
    push_cast; linarith
lemma pI_iff {q : ℚ} :
    IsPInt p q ↔ ∃ a : ℤ, ∃ b : ℕ, ¬ (p ∣ b) ∧ q = (a : ℚ) / (b : ℚ) := by
  refine ⟨fun hq => ⟨q.num, q.den, hq, (Rat.num_div_den q).symm⟩, ?_⟩
  rintro ⟨a, b, hpb, hq⟩
  have hint := rat_cross_mul (fun h0 => hpb (by rw [h0]; exact dvd_zero p)) hq
  have h1 : q.den ∣ q.num.natAbs * b := by
    simpa [Int.natAbs_mul] using Int.natAbs_dvd_natAbs.mpr (⟨a, by linarith⟩ : (q.den : ℤ) ∣ q.num * (b : ℤ))
  exact fun hpden => hpb (dvd_trans hpden (q.reduced.symm.dvd_of_dvd_mul_left h1))
lemma mP_eq_of_div {q : ℚ} {a : ℤ} {b : ℕ} (hpb : ¬ (p ∣ b)) (hq : q = (a : ℚ) / (b : ℚ)) :
    ModP p q = (a : ZMod p) * ((b : ZMod p))⁻¹ := by
  have hqint : IsPInt p q := pI_iff.mpr ⟨a, b, hpb, hq⟩
  have hmod : (q.num : ZMod p) * (b : ZMod p) = (a : ZMod p) * (q.den : ZMod p) := by
    simpa [Int.cast_mul, Int.cast_natCast] using
      congrArg (Int.cast (R := ZMod p)) (rat_cross_mul (fun h0 => hpb (by rw [h0]; exact dvd_zero p)) hq)
  have hbZ : (b : ZMod p) ≠ 0 := fun h => hpb ((ZMod.natCast_eq_zero_iff b p).mp h)
  have hdZ := den_ne_zero_zmod hqint
  unfold ModP
  exact mul_right_cancel₀ (mul_ne_zero hdZ hbZ) (by
    calc (q.num : ZMod p) * (q.den : ZMod p)⁻¹ * ((q.den : ZMod p) * (b : ZMod p))
        = (q.num : ZMod p) * (b : ZMod p) * ((q.den : ZMod p)⁻¹ * (q.den : ZMod p)) := by ring
      _ = (a : ZMod p) * (q.den : ZMod p) * 1 := by rw [hmod, inv_mul_cancel₀ hdZ]
      _ = (a : ZMod p) * (q.den : ZMod p) * ((b : ZMod p)⁻¹ * (b : ZMod p)) := by rw [inv_mul_cancel₀ hbZ]
      _ = _ := by ring)
@[simp] lemma pI_intCast (p : ℕ) [Fact p.Prime] (z : ℤ) : IsPInt p (z : ℚ) := by
  unfold IsPInt; simp [(Fact.out : p.Prime).not_dvd_one]
@[simp] lemma pI_natCast (p : ℕ) [Fact p.Prime] (n : ℕ) : IsPInt p (n : ℚ) := by simpa using pI_intCast p (n : ℤ)
@[simp] lemma pI_zero (p : ℕ) [Fact p.Prime] : IsPInt p 0 := by simpa using pI_intCast p 0
@[simp] lemma pI_one (p : ℕ) [Fact p.Prime] : IsPInt p 1 := by simpa using pI_intCast p 1
@[simp] lemma pI_ofNat (p : ℕ) [Fact p.Prime] (n : ℕ) [n.AtLeastTwo] : IsPInt p (OfNat.ofNat n : ℚ) := by
  rw [← Nat.cast_ofNat]; exact pI_natCast p (OfNat.ofNat n)
@[simp] lemma mP_intCast (p : ℕ) [Fact p.Prime] (z : ℤ) : ModP p (z : ℚ) = (z : ZMod p) := by
  simpa using mP_eq_of_div (p := p) (q := (z : ℚ)) (a := z) (b := 1) (Fact.out : p.Prime).not_dvd_one (by simp)
@[simp] lemma mP_natCast (p : ℕ) [Fact p.Prime] (n : ℕ) : ModP p (n : ℚ) = (n : ZMod p) := by simpa using mP_intCast p (n : ℤ)
@[simp] lemma mP_zero (p : ℕ) [Fact p.Prime] : ModP p 0 = 0 := by simpa using mP_intCast p 0
@[simp] lemma mP_one (p : ℕ) [Fact p.Prime] : ModP p 1 = 1 := by simpa using mP_intCast p 1
@[simp] lemma mP_ofNat (p : ℕ) [Fact p.Prime] (n : ℕ) [n.AtLeastTwo] : ModP p (OfNat.ofNat n : ℚ) = (OfNat.ofNat n : ZMod p) := by
  rw [← Nat.cast_ofNat, ← Nat.cast_ofNat]; exact mP_natCast p (OfNat.ofNat n)
@[simp] lemma pI_neg {q : ℚ} (hq : IsPInt p q) : IsPInt p (-q) := by
  obtain ⟨a, b, hpb, rfl⟩ := pI_iff.mp hq; exact pI_iff.mpr ⟨-a, b, hpb, by push_cast; ring⟩
@[simp] lemma mP_neg {q : ℚ} (hq : IsPInt p q) : ModP p (-q) = -ModP p q := by
  obtain ⟨a, b, hpb, rfl⟩ := pI_iff.mp hq
  rw [mP_eq_of_div hpb rfl, mP_eq_of_div (a := -a) (b := b) hpb (by push_cast; ring)]; push_cast; ring
@[simp] lemma pI_add {q1 q2 : ℚ} (h1 : IsPInt p q1) (h2 : IsPInt p q2) : IsPInt p (q1 + q2) := by
  have hp : p.Prime := Fact.out
  obtain ⟨a1, b1, hb1, rfl⟩ := pI_iff.mp h1; obtain ⟨a2, b2, hb2, rfl⟩ := pI_iff.mp h2
  exact pI_iff.mpr ⟨a1 * (b2 : ℤ) + a2 * (b1 : ℤ), b1 * b2,
    fun hd => (hp.dvd_mul.mp hd).elim hb1 hb2, by push_cast; field_simp [ne0_of_not_dvd hb1, ne0_of_not_dvd hb2]⟩
@[simp] lemma mP_add {q1 q2 : ℚ} (h1 : IsPInt p q1) (h2 : IsPInt p q2) : ModP p (q1 + q2) = ModP p q1 + ModP p q2 := by
  have hp : p.Prime := Fact.out
  obtain ⟨a1, b1, hb1, rfl⟩ := pI_iff.mp h1; obtain ⟨a2, b2, hb2, rfl⟩ := pI_iff.mp h2
  rw [mP_eq_of_div hb1 rfl, mP_eq_of_div hb2 rfl,
    mP_eq_of_div (a := a1 * (b2 : ℤ) + a2 * (b1 : ℤ)) (b := b1 * b2)
      (fun hd => (hp.dvd_mul.mp hd).elim hb1 hb2) (by push_cast; field_simp [ne0_of_not_dvd hb1, ne0_of_not_dvd hb2])]
  push_cast; field_simp [zmod_ne0_of_not_dvd hb1, zmod_ne0_of_not_dvd hb2]
@[simp] lemma pI_sub {q1 q2 : ℚ} (h1 : IsPInt p q1) (h2 : IsPInt p q2) : IsPInt p (q1 - q2) := by
  rw [sub_eq_add_neg]; exact pI_add h1 (pI_neg h2)
@[simp] lemma mP_sub {q1 q2 : ℚ} (h1 : IsPInt p q1) (h2 : IsPInt p q2) : ModP p (q1 - q2) = ModP p q1 - ModP p q2 := by
  rw [sub_eq_add_neg, mP_add h1 (pI_neg h2), mP_neg h2, sub_eq_add_neg]
@[simp] lemma pI_mul {q1 q2 : ℚ} (h1 : IsPInt p q1) (h2 : IsPInt p q2) : IsPInt p (q1 * q2) := by
  have hp : p.Prime := Fact.out
  obtain ⟨a1, b1, hb1, rfl⟩ := pI_iff.mp h1; obtain ⟨a2, b2, hb2, rfl⟩ := pI_iff.mp h2
  exact pI_iff.mpr ⟨a1 * a2, b1 * b2, fun hd => (hp.dvd_mul.mp hd).elim hb1 hb2, by push_cast; ring⟩
@[simp] lemma mP_mul {q1 q2 : ℚ} (h1 : IsPInt p q1) (h2 : IsPInt p q2) : ModP p (q1 * q2) = ModP p q1 * ModP p q2 := by
  have hp : p.Prime := Fact.out
  obtain ⟨a1, b1, hb1, rfl⟩ := pI_iff.mp h1; obtain ⟨a2, b2, hb2, rfl⟩ := pI_iff.mp h2
  rw [mP_eq_of_div hb1 rfl, mP_eq_of_div hb2 rfl,
    mP_eq_of_div (a := a1 * a2) (b := b1 * b2) (fun hd => (hp.dvd_mul.mp hd).elim hb1 hb2) (by push_cast; ring)]
  push_cast; rw [mul_inv]; ring
@[simp] lemma pI_pow {q : ℚ} (hq : IsPInt p q) (n : ℕ) : IsPInt p (q ^ n) := by
  induction n with | zero => simpa using pI_one p | succ k ih => rw [pow_succ]; exact pI_mul ih hq
@[simp] lemma mP_pow {q : ℚ} (hq : IsPInt p q) (n : ℕ) : ModP p (q ^ n) = (ModP p q) ^ n := by
  induction n with | zero => simpa using mP_one p | succ k ih => rw [pow_succ, pow_succ, mP_mul (pI_pow hq k) hq, ih]
def pIntSubring (p : ℕ) [Fact p.Prime] : Subring ℚ where
  carrier := {q | IsPInt p q}
  mul_mem' := pI_mul; one_mem' := pI_one p
  add_mem' := pI_add; zero_mem' := pI_zero p; neg_mem' := pI_neg
noncomputable def modPHom (p : ℕ) [Fact p.Prime] : pIntSubring p →+* ZMod p where
  toFun x := ModP p x.1
  map_one' := mP_one p; map_mul' x y := mP_mul x.2 y.2
  map_zero' := mP_zero p; map_add' x y := mP_add x.2 y.2
abbrev Zp := pIntSubring
noncomputable abbrev mH := modPHom
@[simp] lemma mem_Zp_iff (p : ℕ) [Fact p.Prime] (q : ℚ) : q ∈ Zp p ↔ IsPInt p q := Iff.rfl
@[simp] lemma mH_mk (p : ℕ) [Fact p.Prime] (x : ℚ) (hx : IsPInt p x) : mH p ⟨x, hx⟩ = ModP p x := rfl
lemma pI_div {q1 q2 : ℚ} (h1 : IsPInt p q1) (h2 : IsPInt p q2) (hu : ModP p q2 ≠ 0) :
    IsPInt p (q1 / q2) := by
  have hp : p.Prime := Fact.out
  have hnum2 : ¬ (p ∣ q2.num.natAbs) := fun hd => hu (by
    unfold ModP; rw [(ZMod.intCast_zmod_eq_zero_iff_dvd q2.num p).mpr (Int.natCast_dvd.mpr hd), zero_mul])
  have hq2ne : q2.num ≠ 0 := fun h0 => hnum2 (by rw [h0]; simp)
  obtain ⟨sgn, hsgn, _, hsgn_eq⟩ := int_eq_sgn_mul_natAbs q2.num
  have hdiv : q1 / q2 = ((sgn * q1.num * (q2.den : ℤ) : ℤ) : ℚ) / ((q1.den * q2.num.natAbs : ℕ) : ℚ) := by
    conv_lhs => rw [← Rat.num_div_den q1, ← Rat.num_div_den q2, hsgn_eq]
    have hq1Q : (q1.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt q1.pos)
    have hq2Q : (q2.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt q2.pos)
    have haQ : (q2.num.natAbs : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Int.natAbs_ne_zero.mpr hq2ne)
    rcases hsgn with rfl | rfl <;> (push_cast; field_simp [hq1Q, hq2Q, haQ]; try ring)
  exact pI_iff.mpr ⟨_, _, fun hd => (hp.dvd_mul.mp hd).elim h1 hnum2, hdiv⟩
lemma mP_div {q1 q2 : ℚ} (h1 : IsPInt p q1) (h2 : IsPInt p q2) (hu : ModP p q2 ≠ 0) :
    ModP p (q1 / q2) = ModP p q1 / ModP p q2 := by
  have hq2ne : q2 ≠ 0 := fun h0 => hu (by rw [h0, mP_zero])
  exact (eq_div_iff hu).mpr (by rw [← mP_mul (pI_div h1 h2 hu) h2, div_mul_cancel₀ _ hq2ne])
lemma pD_iff {k : ℕ} {q : ℚ} :
    IsPDiv p k q ↔ ∃ a : ℤ, ∃ b : ℕ, ¬ (p ∣ b) ∧ q = (((p : ℤ) ^ k * a : ℤ) : ℚ) / (b : ℚ) := by
  have hp : p.Prime := Fact.out
  refine ⟨fun ⟨hqint, ⟨a, ha⟩⟩ => ⟨a, q.den, hqint, by rw [← ha]; exact (Rat.num_div_den q).symm⟩, ?_⟩
  rintro ⟨a, b, hpb, hq⟩
  have hint := rat_cross_mul (fun h0 => hpb (by rw [h0]; exact dvd_zero p)) hq
  have h1 : p ^ k ∣ q.num.natAbs * b := by
    simpa [Int.natAbs_mul, Int.natAbs_pow] using Int.natAbs_dvd_natAbs.mpr
      (show ((p ^ k : ℕ) : ℤ) ∣ q.num * (b : ℤ) from ⟨a * (q.den : ℤ), by push_cast; linarith⟩)
  exact ⟨pI_iff.mpr ⟨_, b, hpb, hq⟩, by
    simpa [Int.natCast_pow] using Int.natCast_dvd.mpr (((hp.coprime_iff_not_dvd.mpr hpb).pow_left k).dvd_of_dvd_mul_right h1)⟩
lemma pD_zero (p k : ℕ) [Fact p.Prime] : IsPDiv p k 0 := ⟨pI_zero p, dvd_zero _⟩
lemma pD_mono {k m : ℕ} {q : ℚ} (h : IsPDiv p k q) (hmk : m ≤ k) : IsPDiv p m q :=
  ⟨h.1, dvd_trans (pow_dvd_pow (p : ℤ) hmk) h.2⟩
lemma pDiv1_iff {q : ℚ} (hq : IsPInt p q) : IsPDiv p 1 q ↔ ModP p q = 0 := by
  have hdZ := den_ne_zero_zmod hq
  refine ⟨fun ⟨_, hdvd⟩ => by unfold ModP; rw [(ZMod.intCast_zmod_eq_zero_iff_dvd q.num p).mpr (by simpa using hdvd), zero_mul], ?_⟩
  intro hm; refine ⟨hq, ?_⟩; unfold ModP at hm
  simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd q.num p).mp ((mul_eq_zero.mp hm).resolve_right (inv_ne_zero hdZ))
lemma pD_neg {k : ℕ} {q : ℚ} (h : IsPDiv p k q) : IsPDiv p k (-q) := by
  obtain ⟨a, b, hpb, rfl⟩ := pD_iff.mp h
  exact pD_iff.mpr ⟨-a, b, hpb, by push_cast; ring⟩
lemma pD_add {k : ℕ} {q1 q2 : ℚ} (h1 : IsPDiv p k q1) (h2 : IsPDiv p k q2) : IsPDiv p k (q1 + q2) := by
  have hp : p.Prime := Fact.out
  obtain ⟨a1, b1, hb1, rfl⟩ := pD_iff.mp h1; obtain ⟨a2, b2, hb2, rfl⟩ := pD_iff.mp h2
  exact pD_iff.mpr ⟨a1 * (b2 : ℤ) + a2 * (b1 : ℤ), b1 * b2,
    fun hd => (hp.dvd_mul.mp hd).elim hb1 hb2, by push_cast; field_simp [ne0_of_not_dvd hb1, ne0_of_not_dvd hb2]⟩
lemma pD_sub {k : ℕ} {q1 q2 : ℚ} (h1 : IsPDiv p k q1) (h2 : IsPDiv p k q2) : IsPDiv p k (q1 - q2) := by
  rw [sub_eq_add_neg]; exact pD_add h1 (pD_neg h2)
lemma pD_mul {k m : ℕ} {q1 q2 : ℚ} (h1 : IsPDiv p k q1) (h2 : IsPDiv p m q2) : IsPDiv p (k + m) (q1 * q2) := by
  have hp : p.Prime := Fact.out
  obtain ⟨a1, b1, hb1, rfl⟩ := pD_iff.mp h1; obtain ⟨a2, b2, hb2, rfl⟩ := pD_iff.mp h2
  exact pD_iff.mpr ⟨a1 * a2, b1 * b2, fun hd => (hp.dvd_mul.mp hd).elim hb1 hb2, by push_cast; rw [pow_add]; ring⟩
lemma pD_mulp {k : ℕ} {q1 q2 : ℚ} (h1 : IsPDiv p k q1) (h2 : IsPInt p q2) : IsPDiv p k (q1 * q2) := by
  simpa using pD_mul h1 (⟨h2, by simp⟩ : IsPDiv p 0 q2)
lemma pD_pmul {k : ℕ} {q1 q2 : ℚ} (h1 : IsPInt p q1) (h2 : IsPDiv p k q2) : IsPDiv p k (q1 * q2) := by
  rw [mul_comm]; exact pD_mulp h2 h1
lemma pD_sq {k : ℕ} {q : ℚ} (h : IsPDiv p k q) : IsPDiv p (2 * k) (q ^ 2) := by
  rw [sq, two_mul]; exact pD_mul h h
lemma pD_div_unit {k : ℕ} {q1 q2 : ℚ} (h1 : IsPDiv p k q1) (h2 : IsPInt p q2) (hu : ModP p q2 ≠ 0) :
    IsPDiv p k (q1 / q2) := by
  rw [div_eq_mul_inv]; exact pD_mulp h1 (by simpa using pI_div (pI_one p) h2 hu)
lemma pD_unit1 {k : ℕ} {q : ℚ} (hk : 1 ≤ k) (hq : IsPDiv p k q) :
    IsPInt p (1 + q) ∧ ModP p (1 + q) = 1 ∧ 1 + q ≠ 0 := by
  have hmod : ModP p (1 + q) = 1 := by
    rw [mP_add (pI_one p) hq.1, mP_one, (pDiv1_iff hq.1).mp (pD_mono hq hk), add_zero]
  exact ⟨pI_add (pI_one p) hq.1, hmod, fun h0 => by rw [h0, mP_zero] at hmod; exact zero_ne_one hmod⟩
lemma not_pI_pole {num den c : ℚ} (hn : IsPInt p num) (hnu : ModP p num ≠ 0)
    (hd : IsPDiv p 1 den) (hdne : den ≠ 0) (hc : IsPInt p c) : ¬ IsPInt p ((num / den) ^ 2 - c) := by
  intro hint
  have hsq : IsPInt p ((num / den) ^ 2) := by simpa using pI_add hint hc
  have hnum2 : IsPDiv p 2 (num ^ 2) := by
    rw [show num ^ 2 = (num / den) ^ 2 * den ^ 2 by field_simp [hdne]]
    exact pD_pmul hsq (pD_sq hd)
  have hm0 := (pDiv1_iff (pI_pow hn 2)).mp (pD_mono hnum2 (by decide))
  rw [mP_pow hn 2, sq_eq_zero_iff] at hm0; exact hnu hm0
end PAdic
/-! ### Part 2 -/
def swCurve {R : Type*} [CommRing R] (a b : R) : Affine R where
  a₁ := 0; a₂ := 0; a₃ := 0; a₄ := a; a₆ := b
abbrev shortCurve (a b : ℤ) : Affine ℚ := swCurve (a : ℚ) (b : ℚ)
abbrev shortCurveMod (p : ℕ) (a b : ℤ) : Affine (ZMod p) := swCurve (a : ZMod p) (b : ZMod p)
abbrev IsGoodRed (p : ℕ) (a b : ℤ) : Prop := ¬ ((p : ℤ) ∣ 4 * a ^ 3 + 27 * b ^ 2)
abbrev E := shortCurve
abbrev Ep := shortCurveMod
lemma sw_eq_iff {R : Type*} [CommRing R] (a b x y : R) :
    (swCurve a b).Equation x y ↔ y ^ 2 = x ^ 3 + a * x + b := by
  simp only [swCurve, Affine.equation_iff]; constructor <;> intro h <;> linear_combination h
lemma sw_negY {R : Type*} [CommRing R] (a b x y : R) : (swCurve a b).negY x y = -y := by
  simp [swCurve, Affine.negY]
lemma sw_addX {R : Type*} [CommRing R] (a b x1 x2 L : R) :
    (swCurve a b).addX x1 x2 L = L ^ 2 - x1 - x2 := by simp only [swCurve, Affine.addX]; ring
lemma sw_addY {R : Type*} [CommRing R] (a b x1 x2 y1 L : R) :
    (swCurve a b).addY x1 x2 y1 L = -(L * ((swCurve a b).addX x1 x2 L - x1) + y1) := by
  simp only [swCurve, Affine.addY, Affine.negAddY, Affine.negY, Affine.addX]; ring
lemma sw_slope_ne {F : Type*} [Field F] [DecidableEq F] (a b : F) {x1 x2 y1 y2 : F} (hx : x1 ≠ x2) :
    (swCurve a b).slope x1 x2 y1 y2 = (y2 - y1) / (x2 - x1) := by
  simp only [Affine.slope, hx, ↓reduceIte]; field_simp [sub_ne_zero.mpr hx, sub_ne_zero.mpr (Ne.symm hx)]; ring
lemma sw_slope_self {F : Type*} [Field F] [DecidableEq F] (h2 : (2 : F) ≠ 0) (a b : F) {x y : F} (hy : y ≠ 0) :
    (swCurve a b).slope x x y y = (3 * x ^ 2 + a) / (2 * y) := by
  have hyn : y ≠ -y := fun h => (mul_eq_zero.mp (show (2 : F) * y = 0 by linear_combination h)).elim h2 hy
  rw [Affine.slope, if_pos rfl, sw_negY, if_neg hyn]; simp only [swCurve]; congr 1 <;> ring
lemma pt_ext {F : Type*} [Field F] {W : Affine F} {x1 y1 x2 y2 : F}
    {h1 : W.Nonsingular x1 y1} {h2 : W.Nonsingular x2 y2} (hx : x1 = x2) (hy : y1 = y2) :
    Point.some (W' := W) x1 y1 h1 = Point.some x2 y2 h2 := by subst hx hy; rfl
lemma sw_neg_some {F : Type*} [Field F] {a b x y : F} (h : (swCurve a b).Nonsingular x y) :
    -(Point.some (W' := swCurve a b) x y h) =
      Point.some (W' := swCurve a b) x (-y)
        (by have hn := ((swCurve a b).nonsingular_neg x y).mpr h; rwa [sw_negY] at hn) := by
  rw [Point.neg_some]; congr 1; exact sw_negY a b x y
lemma y_eq_of_x_eq {a b : ℤ} {x y1 y2 : ℚ}
    {h1 : (E a b).Nonsingular x y1} {h2 : (E a b).Nonsingular x y2}
    (hne : Point.some (W' := E a b) x y1 h1 ≠ -(Point.some x y2 h2)) : y1 = y2 := by
  have e1 := (sw_eq_iff (a : ℚ) (b : ℚ) x y1).mp h1.1
  have e2 := (sw_eq_iff (a : ℚ) (b : ℚ) x y2).mp h2.1
  rcases mul_eq_zero.mp (show (y1 - y2) * (y1 + y2) = 0 by linear_combination e1 - e2) with h | h
  · linarith
  · exfalso; apply hne; rw [sw_neg_some]; congr 1; linarith
theorem discriminant_resultant_id {R : Type*} [CommRing R] (a b x : R) :
    4 * a ^ 3 + 27 * b ^ 2 =
      27 * (b - x ^ 3 - a * x) * (x ^ 3 + a * x + b) + (3 * x ^ 2 + 4 * a) * (3 * x ^ 2 + a) ^ 2 := by ring
theorem shortCurveMod_nonsingular {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) {a b : ℤ}
    (hgood : IsGoodRed p a b) {x y : ZMod p}
    (heq : y ^ 2 = x ^ 3 + (a : ZMod p) * x + (b : ZMod p)) : (Ep p a b).Nonsingular x y := by
  rw [Affine.nonsingular_iff]
  refine ⟨(sw_eq_iff (a : ZMod p) (b : ZMod p) x y).mpr heq, ?_⟩
  have hdisc : 4 * (a : ZMod p) ^ 3 + 27 * (b : ZMod p) ^ 2 ≠ 0 := fun h0 =>
    hgood ((ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp (by push_cast; exact h0))
  simp only [swCurve]
  by_contra h; push Not at h; obtain ⟨hx0, hy0⟩ := h
  have hy_zero : y = 0 :=
    (mul_eq_zero.mp (show (2 : ZMod p) * y = 0 by simp only [zero_mul, sub_zero] at hy0; linear_combination hy0)).resolve_left
      (two_ne_zero_zmod hp3)
  have hderiv : 3 * x ^ 2 + (a : ZMod p) = 0 := by simp only [zero_mul] at hx0; linear_combination -hx0
  have hcub : x ^ 3 + (a : ZMod p) * x + (b : ZMod p) = 0 := by rw [hy_zero] at heq; linear_combination -heq
  apply hdisc; rw [discriminant_resultant_id (a : ZMod p) (b : ZMod p) x, hcub, hderiv]; ring
lemma deriv_ne0_of_y0 {p : ℕ} [Fact p.Prime] {a b : ℤ}
    (hgood : IsGoodRed p a b) {x : ZMod p}
    (heq : (0 : ZMod p) ^ 2 = x ^ 3 + (a : ZMod p) * x + (b : ZMod p)) :
    3 * x ^ 2 + (a : ZMod p) ≠ 0 := fun hderiv => hgood <|
  (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp (by
    have hcub : x ^ 3 + (a : ZMod p) * x + (b : ZMod p) = 0 := by linear_combination -heq
    push_cast; rw [discriminant_resultant_id (a : ZMod p) (b : ZMod p) x, hcub, hderiv]; ring)
theorem rat_point_denom_sq {a b : ℤ} {x y : ℚ}
    (heq : y ^ 2 = x ^ 3 + (a : ℚ) * x + (b : ℚ)) :
    ∃ t : ℕ, 0 < t ∧ x.den = t ^ 2 ∧ y.den = t ^ 3 := by
  set u := x.num; set v := x.den; set r := y.num; set s := y.den
  rw [← Rat.num_div_den x, ← Rat.num_div_den y] at heq
  have hint : r ^ 2 * (v : ℤ) ^ 3 = (s : ℤ) ^ 2 * (u ^ 3 + a * u * (v : ℤ) ^ 2 + b * (v : ℤ) ^ 3) :=
    Int.cast_injective (α := ℚ) (by
      push_cast; field_simp [Nat.cast_ne_zero.mpr (Nat.ne_of_gt x.pos), Nat.cast_ne_zero.mpr (Nat.ne_of_gt y.pos)] at heq
      linarith)
  have hs2_dvd_v3 : s ^ 2 ∣ v ^ 3 := ((y.reduced.pow_left 2).pow_right 2).symm.dvd_of_dvd_mul_left (by
    simpa [Int.natAbs_mul, Int.natAbs_pow] using Int.natAbs_dvd_natAbs.mpr
      (show ((s ^ 2 : ℕ) : ℤ) ∣ r ^ 2 * (v : ℤ) ^ 3 from ⟨_, by push_cast; exact hint⟩))
  have hcop : Nat.Coprime (u ^ 3 + a * u * (v : ℤ) ^ 2 + b * (v : ℤ) ^ 3).natAbs v := by
    rw [Nat.coprime_iff_gcd_eq_one]; apply Nat.eq_one_of_dvd_one
    set d := Nat.gcd (u ^ 3 + a * u * (v : ℤ) ^ 2 + b * (v : ℤ) ^ 3).natAbs v
    have hdu3 : (d : ℤ) ∣ u ^ 3 := by
      rw [show u ^ 3 = (u ^ 3 + a * u * (v : ℤ) ^ 2 + b * (v : ℤ) ^ 3) -
          (v : ℤ) * (a * u * (v : ℤ) + b * (v : ℤ) ^ 2) by ring]
      exact dvd_sub (Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _))
        (dvd_mul_of_dvd_left (Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)) _)
    rw [← (x.reduced.pow_left 3).gcd_eq_one]
    exact Nat.dvd_gcd (by simpa [Int.natAbs_pow] using Int.natAbs_dvd_natAbs.mpr hdu3) (Nat.gcd_dvd_right _ _)
  have hv3_dvd_s2 : v ^ 3 ∣ s ^ 2 := (hcop.pow_right 3).symm.dvd_of_dvd_mul_right (by
    simpa [Int.natAbs_mul, Int.natAbs_pow] using Int.natAbs_dvd_natAbs.mpr
      (show ((v ^ 3 : ℕ) : ℤ) ∣ (s : ℤ) ^ 2 * (u ^ 3 + a * u * (v : ℤ) ^ 2 + b * (v : ℤ) ^ 3) from
        ⟨r ^ 2, by push_cast; linarith⟩))
  have hs2_eq_v3 : s ^ 2 = v ^ 3 := Nat.dvd_antisymm hs2_dvd_v3 hv3_dvd_s2
  obtain ⟨t, ht⟩ := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp (show v ^ 2 ∣ s ^ 2 by rw [hs2_eq_v3]; exact ⟨v, by ring⟩)
  have hv_eq : v = t ^ 2 := (Nat.mul_left_cancel (pow_pos x.pos 2) (by
    calc v ^ 2 * t ^ 2 = (v * t) ^ 2 := by ring
      _ = v ^ 2 * v := by rw [← ht, hs2_eq_v3]; ring)).symm
  have hs_eq : s = t ^ 3 := by rw [ht, hv_eq]; ring
  have ht_pos : 0 < t := Nat.pos_of_ne_zero (fun ht0 => Nat.ne_of_gt x.pos (show x.den = 0 by change v = 0; rw [hv_eq, ht0]; rfl))
  exact ⟨t, ht_pos, hv_eq, hs_eq⟩
lemma pI_y_of_x {p : ℕ} [Fact p.Prime] {a b : ℤ} {x y : ℚ}
    (heq : y ^ 2 = x ^ 3 + (a : ℚ) * x + (b : ℚ)) (hx : IsPInt p x) : IsPInt p y := by
  have hp : p.Prime := Fact.out
  obtain ⟨t, _, hxd, hyd⟩ := rat_point_denom_sq heq
  intro hy; apply hx; rw [hxd]; rw [hyd] at hy; exact dvd_pow (hp.dvd_of_dvd_pow hy) (by decide)
lemma mP_curve_eq {p : ℕ} [Fact p.Prime] {a b : ℤ} {x y : ℚ}
    (heq : y ^ 2 = x ^ 3 + (a : ℚ) * x + (b : ℚ)) (hx : IsPInt p x) (hy : IsPInt p y) :
    (ModP p y) ^ 2 = (ModP p x) ^ 3 + (a : ZMod p) * ModP p x + (b : ZMod p) := by
  let x' : Zp p := ⟨x, hx⟩; let y' : Zp p := ⟨y, hy⟩
  have h' : y' ^ 2 = x' ^ 3 + (a : Zp p) * x' + (b : Zp p) := Subtype.ext (by simpa [x', y'] using heq)
  simpa [x', y'] using congrArg (mH p) h'
/-! ### Part 3 -/
noncomputable def redPFun (p : ℕ) [Fact p.Prime] (hp3 : 3 ≤ p) (a b : ℤ) (hgood : IsGoodRed p a b) :
    (E a b).Point → (Ep p a b).Point
  | .zero => .zero
  | .some x y h =>
    if hx : IsPInt p x then
      have heq := (sw_eq_iff (a : ℚ) (b : ℚ) x y).mp h.1
      .some (ModP p x) (ModP p y)
        (shortCurveMod_nonsingular hp3 hgood (mP_curve_eq heq hx (pI_y_of_x heq hx)))
    else .zero
@[simp] lemma redPFun_zero (p : ℕ) [Fact p.Prime] (hp3 : 3 ≤ p) (a b : ℤ) (hgood : IsGoodRed p a b) :
    redPFun p hp3 a b hgood 0 = 0 := rfl
lemma redPFun_neg {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) {a b : ℤ} (hgood : IsGoodRed p a b)
    (P : (E a b).Point) : redPFun p hp3 a b hgood (-P) = -(redPFun p hp3 a b hgood P) := by
  cases P with
  | zero => change redPFun p hp3 a b hgood (-0) = -(redPFun p hp3 a b hgood 0); simp
  | some x y h =>
    rw [sw_neg_some]
    by_cases hx : IsPInt p x
    · have hy := pI_y_of_x ((sw_eq_iff (a : ℚ) (b : ℚ) x y).mp h.1) hx
      simp only [redPFun, hx, ↓reduceDIte]; rw [sw_neg_some]; congr 1; exact mP_neg hy
    · simp only [redPFun, hx, ↓reduceDIte]; exact (neg_zero (G := (Ep p a b).Point)).symm
lemma mP_addXY {p : ℕ} [Fact p.Prime] {a b : ℤ} {x1 x2 y1 L : ℚ} {xm1 xm2 ym1 Lm : ZMod p}
    (hx1 : IsPInt p x1) (hx2 : IsPInt p x2) (hy1 : IsPInt p y1) (hL : IsPInt p L)
    (hxm1 : ModP p x1 = xm1) (hxm2 : ModP p x2 = xm2) (hym1 : ModP p y1 = ym1) (hLm : ModP p L = Lm) :
    IsPInt p ((E a b).addX x1 x2 L) ∧
    ModP p ((E a b).addX x1 x2 L) = (Ep p a b).addX xm1 xm2 Lm ∧
    ModP p ((E a b).addY x1 x2 y1 L) = (Ep p a b).addY xm1 xm2 ym1 Lm := by
  let x1' : Zp p := ⟨x1, hx1⟩; let x2' : Zp p := ⟨x2, hx2⟩
  let y1' : Zp p := ⟨y1, hy1⟩; let L' : Zp p := ⟨L, hL⟩
  let ax' : Zp p := L' ^ 2 - x1' - x2'; let ay' : Zp p := -(L' * (ax' - x1') + y1')
  refine ⟨by rw [sw_addX]; exact ax'.2, ?_, ?_⟩
  · rw [sw_addX, sw_addX]; change mH p ax' = _; simp [ax', L', x1', x2', hLm, hxm1, hxm2]
  · rw [sw_addY, sw_addY, sw_addX, sw_addX]
    change mH p ay' = _; simp [ay', ax', L', x1', x2', y1', hLm, hxm1, hxm2, hym1]
lemma redPFun_add_ker_left {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) {a b : ℤ} (hgood : IsGoodRed p a b)
    {x1 y1 x2 y2 : ℚ} (h1 : (E a b).Nonsingular x1 y1) (h2 : (E a b).Nonsingular x2 y2)
    (hx1 : ¬ IsPInt p x1) (hx2 : IsPInt p x2) :
    redPFun p hp3 a b hgood (Point.some x1 y1 h1 + Point.some x2 y2 h2) =
      redPFun p hp3 a b hgood (Point.some x2 y2 h2) := by
  have hp : p.Prime := Fact.out
  have hx12 : x1 ≠ x2 := fun h => hx1 (h ▸ hx2)
  have e1 := (sw_eq_iff (a : ℚ) (b : ℚ) x1 y1).mp h1.1
  have hy2 := pI_y_of_x ((sw_eq_iff (a : ℚ) (b : ℚ) x2 y2).mp h2.1) hx2
  obtain ⟨t1, ht1_pos, hxd1, hyd1⟩ := rat_point_denom_sq e1
  have hp_t1 : p ∣ t1 := hp.dvd_of_dvd_pow (hxd1 ▸ Classical.not_not.mp hx1)
  set u1 : ℤ := x1.num; set r1 : ℤ := y1.num
  have hpu1 : ¬ ((p : ℤ) ∣ u1) := fun hd =>
    hp.not_dvd_one (x1.reduced.gcd_eq_one ▸ Nat.dvd_gcd (Int.natCast_dvd.mp hd) (hxd1 ▸ dvd_pow hp_t1 (by decide)))
  have ht1Q : (t1 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt ht1_pos)
  have hx1_eq : x1 = (u1 : ℚ) / (t1 : ℚ) ^ 2 := by rw [← Rat.num_div_den x1, hxd1]; push_cast; rfl
  have hy1_eq : y1 = (r1 : ℚ) / (t1 : ℚ) ^ 3 := by rw [← Rat.num_div_den y1, hyd1]; push_cast; rfl
  have he1_int : (r1 : ℚ) ^ 2 = (u1 : ℚ) ^ 3 + (a : ℚ) * (u1 : ℚ) * (t1 : ℚ) ^ 4 + (b : ℚ) * (t1 : ℚ) ^ 6 := by
    rw [hx1_eq, hy1_eq] at e1; field_simp [ht1Q] at e1; linarith
  have ht1_mod : (t1 : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff t1 p).mpr hp_t1
  have huZ : (u1 : ZMod p) ≠ 0 := fun h0 => hpu1 ((ZMod.intCast_zmod_eq_zero_iff_dvd u1 p).mp h0)
  let t1' : Zp p := (t1 : Zp p); let u1' : Zp p := (u1 : Zp p); let r1' : Zp p := (r1 : Zp p)
  let c2 : Zp p := 1 + 1; let c3 : Zp p := 1 + 1 + 1
  let x2' : Zp p := ⟨x2, hx2⟩; let y2' : Zp p := ⟨y2, hy2⟩
  let denom' : Zp p := t1' ^ 2 * x2' - u1'
  let Nx' : Zp p := t1' ^ 4 * y2' ^ 2 - c2 * t1' * r1' * y2' + (a : Zp p) * t1' ^ 2 * u1' +
    (b : Zp p) * t1' ^ 4 - t1' ^ 2 * u1' * x2' ^ 2 + c2 * u1' ^ 2 * x2' - x2' * denom' ^ 2
  let M2' : Zp p := t1' ^ 3 * y2' ^ 2 - c2 * r1' * y2' + (a : Zp p) * t1' * u1' +
    (b : Zp p) * t1' ^ 3 + c3 * t1' * u1' * x2' ^ 2 - c2 * t1' ^ 3 * x2' ^ 3
  let My' : Zp p := (t1' ^ 3 * y2' - r1') * M2'
  set denom : ℚ := denom'.1; set N_x : ℚ := Nx'.1; set M_2 : ℚ := M2'.1; set M_y : ℚ := My'.1
  have hdenom_mod : ModP p denom = -(u1 : ZMod p) := by
    change mH p denom' = _; simp [denom', t1', u1', ht1_mod]
  have hdenom_ne_mod : ModP p denom ≠ 0 := by rw [hdenom_mod]; exact neg_ne_zero.mpr huZ
  have hdenom_ne : denom ≠ 0 := fun h0 => hdenom_ne_mod (by rw [h0, mP_zero])
  have hdval : denom = (t1 : ℚ) ^ 2 * x2 - (u1 : ℚ) := by simp [denom, denom', t1', u1', x2']
  have hdne' : (t1 : ℚ) ^ 2 * x2 - (u1 : ℚ) ≠ 0 := hdval ▸ hdenom_ne
  set lam := (E a b).slope x1 x2 y1 y2; set x3 := (E a b).addX x1 x2 lam; set y3 := (E a b).addY x1 x2 y1 lam
  have hlam_eq : lam = ((t1 : ℚ) ^ 3 * y2 - (r1 : ℚ)) / ((t1 : ℚ) * denom) := by
    simp only [lam, sw_slope_ne _ _ hx12, hx1_eq, hy1_eq]; rw [hdval]; field_simp [ht1Q, hdne']
  have hx3_eq : x3 = N_x / denom ^ 2 := by
    simp only [x3, sw_addX, hlam_eq, hx1_eq]; rw [div_pow, mul_pow]; field_simp [ht1Q, hdenom_ne]
    simp [N_x, Nx', c2, denom, denom', t1', u1', r1', x2', y2']; linear_combination he1_int
  have hx3_sub_x2 : x3 - x2 = (t1 : ℚ) * M_2 / denom ^ 2 := by
    rw [hx3_eq]; field_simp [hdenom_ne]
    simp [N_x, Nx', M_2, M2', c2, c3, denom, denom', t1', u1', r1', x2', y2']; ring
  have hy3_eq : y3 = -(M_y / denom ^ 3 + y2) := by
    have hy3_alt : y3 = -(lam * (x3 - x2) + y2) := by
      simp only [y3, sw_addY]
      have hsec : lam * (x2 - x1) = y2 - y1 := by
        simp only [lam, sw_slope_ne _ _ hx12]; field_simp [sub_ne_zero.mpr (Ne.symm hx12)]
      linear_combination -hsec
    rw [hy3_alt, hlam_eq, hx3_sub_x2]; field_simp [ht1Q, hdenom_ne]; simp [M_y, My', M_2, t1', r1', y2']
  have hd2_mod : ModP p (denom ^ 2) ≠ 0 := by rw [mP_pow denom'.2 2]; exact pow_ne_zero 2 hdenom_ne_mod
  have hd3_mod : ModP p (denom ^ 3) ≠ 0 := by rw [mP_pow denom'.2 3]; exact pow_ne_zero 3 hdenom_ne_mod
  have hx3_int : IsPInt p x3 := by rw [hx3_eq]; exact pI_div Nx'.2 (pI_pow denom'.2 2) hd2_mod
  have hx3_mod : ModP p x3 = ModP p x2 := by
    rw [hx3_eq, mP_div Nx'.2 (pI_pow denom'.2 2) hd2_mod,
      show ModP p N_x = (u1 : ZMod p) ^ 2 * ModP p x2 by
        change mH p Nx' = _; simp [Nx', c2, denom', t1', u1', r1', x2', y2', ht1_mod]; ring,
      mP_pow denom'.2 2, hdenom_mod]
    field_simp [show (-(u1 : ZMod p)) ^ 2 ≠ 0 by rw [neg_sq]; exact pow_ne_zero 2 huZ]
  have hy3_mod : ModP p y3 = ModP p y2 := by
    have hMy_div : IsPInt p (M_y / denom ^ 3) := pI_div My'.2 (pI_pow denom'.2 3) hd3_mod
    rw [hy3_eq, mP_neg (pI_add hMy_div hy2), mP_add hMy_div hy2, mP_div My'.2 (pI_pow denom'.2 3) hd3_mod,
      show ModP p M_y = 2 * (r1 : ZMod p) ^ 2 * ModP p y2 by
        change mH p My' = _; simp [My', M2', c2, c3, t1', u1', r1', x2', y2', ht1_mod]; ring,
      mP_pow denom'.2 3, hdenom_mod]
    have hr2_u3 : (r1 : ZMod p) ^ 2 = (u1 : ZMod p) ^ 3 := by
      have h' : r1' ^ 2 = u1' ^ 3 + (a : Zp p) * u1' * t1' ^ 4 + (b : Zp p) * t1' ^ 6 :=
        Subtype.ext (by simpa [r1', u1', t1'] using he1_int)
      simpa [r1', u1', t1', ht1_mod] using congrArg (mH p) h'
    rw [hr2_u3]; field_simp [pow_ne_zero 3 (neg_ne_zero.mpr huZ)]; ring
  rw [Point.add_of_X_ne hx12]
  change redPFun p hp3 a b hgood (.some x3 y3 _) = redPFun p hp3 a b hgood (.some x2 y2 h2)
  simp only [redPFun, dif_pos hx3_int, dif_pos hx2]
  exact pt_ext hx3_mod hy3_mod
theorem redPFun_add {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) {a b : ℤ} (hgood : IsGoodRed p a b)
    (P Q : (E a b).Point) :
    redPFun p hp3 a b hgood (P + Q) = redPFun p hp3 a b hgood P + redPFun p hp3 a b hgood Q := by
  by_cases hP0 : P = 0; · subst hP0; simp
  by_cases hQ0 : Q = 0; · subst hQ0; simp
  by_cases hPQ : P = -Q; · subst hPQ; rw [neg_add_cancel, redPFun_zero, redPFun_neg, neg_add_cancel]
  cases P with
  | zero => exact absurd rfl hP0
  | some x1 y1 h1 =>
    cases Q with
    | zero => exact absurd rfl hQ0
    | some x2 y2 h2 =>
      by_cases hx1 : IsPInt p x1
      · by_cases hx2 : IsPInt p x2
        · have e1 := (sw_eq_iff (a : ℚ) (b : ℚ) x1 y1).mp h1.1
          have e2 := (sw_eq_iff (a : ℚ) (b : ℚ) x2 y2).mp h2.1
          have hy1 := pI_y_of_x e1 hx1; have hy2 := pI_y_of_x e2 hx2
          let x1' : Zp p := ⟨x1, hx1⟩; let x2' : Zp p := ⟨x2, hx2⟩
          let y1' : Zp p := ⟨y1, hy1⟩; let y2' : Zp p := ⟨y2, hy2⟩
          let snum' : Zp p := x2' ^ 2 + x1' * x2' + x1' ^ 2 + (a : Zp p)
          have htnum_int : IsPInt p (3 * x1 ^ 2 + (a : ℚ)) := pI_add (pI_mul (pI_ofNat p 3) (pI_pow hx1 2)) (pI_intCast p a)
          have htnum_mod : ModP p (3 * x1 ^ 2 + (a : ℚ)) = 3 * (ModP p x1) ^ 2 + (a : ZMod p) := by
            rw [mP_add (pI_mul (pI_ofNat p 3) (pI_pow hx1 2)) (pI_intCast p a),
              mP_mul (pI_ofNat p 3) (pI_pow hx1 2), mP_ofNat, mP_pow hx1 2, mP_intCast]
          have hsnum_int : IsPInt p (x2 ^ 2 + x1 * x2 + x1 ^ 2 + (a : ℚ)) := by simpa [snum', x1', x2'] using snum'.2
          have h2y_int : IsPInt p (2 * y1) := pI_mul (pI_ofNat p 2) hy1
          by_cases hxm : ModP p x1 = ModP p x2
          · have hm1 := mP_curve_eq e1 hx1 hy1; have hm2 := mP_curve_eq e2 hx2 hy2
            have hysq : (ModP p y1) ^ 2 = (ModP p y2) ^ 2 := by rw [hm1, hm2, hxm]
            by_cases hym : ModP p y1 = -ModP p y2
            · have hrhs : redPFun p hp3 a b hgood (.some x1 y1 h1) +
                  redPFun p hp3 a b hgood (.some x2 y2 h2) = 0 := by
                simp only [redPFun, hx1, hx2, ↓reduceDIte]
                exact Point.add_of_Y_eq hxm (by rw [sw_negY]; exact hym)
              rw [hrhs]
              by_cases hx12 : x1 = x2
              · subst hx12; have := y_eq_of_x_eq hPQ; subst this
                have hy0 : y1 ≠ 0 := fun h0 => hPQ (by subst h0; rw [sw_neg_some]; simp)
                rw [Point.add_of_Y_ne (by rw [sw_negY]; intro hc; exact hy0 (by linarith))]
                have hym0 : ModP p y1 = 0 :=
                  (mul_eq_zero.mp (show (2 : ZMod p) * ModP p y1 = 0 by linear_combination hym)).resolve_left
                    (two_ne_zero_zmod hp3)
                have hnum_mod : ModP p (3 * x1 ^ 2 + (a : ℚ)) ≠ 0 := by
                  rw [htnum_mod]; exact deriv_ne0_of_y0 hgood (by rwa [hym0] at hm1)
                have hden_div : IsPDiv p 1 (2 * y1) :=
                  (pDiv1_iff h2y_int).mpr (by rw [mP_mul (pI_ofNat p 2) hy1, hym0, mul_zero])
                have hnotint : ¬ IsPInt p ((E a b).addX x1 x1 ((E a b).slope x1 x1 y1 y1)) := by
                  rw [sw_slope_self two_ne_zero _ _ hy0, sw_addX,
                    show ((3 * x1 ^ 2 + (a : ℚ)) / (2 * y1)) ^ 2 - x1 - x1 =
                      ((3 * x1 ^ 2 + (a : ℚ)) / (2 * y1)) ^ 2 - (x1 + x1) by ring]
                  exact not_pI_pole htnum_int hnum_mod hden_div (mul_ne_zero two_ne_zero hy0) (pI_add hx1 hx1)
                simp only [redPFun, hnotint, ↓reduceDIte]; rfl
              · rw [Point.add_of_X_ne hx12]
                have hnotint : ¬ IsPInt p ((E a b).addX x1 x2 ((E a b).slope x1 x2 y1 y2)) := by
                  rw [sw_slope_ne _ _ hx12, sw_addX,
                    show ((y2 - y1) / (x2 - x1)) ^ 2 - x1 - x2 = ((y2 - y1) / (x2 - x1)) ^ 2 - (x1 + x2) by ring]
                  by_cases hym0 : ModP p y1 = 0
                  · have hnum_mod : ModP p (x2 ^ 2 + x1 * x2 + x1 ^ 2 + (a : ℚ)) ≠ 0 := by
                      have h1 : ModP p (x2 ^ 2 + x1 * x2 + x1 ^ 2 + (a : ℚ)) = mH p snum' := rfl
                      rw [h1]; simp [snum', x1', x2', ← hxm]
                      convert deriv_ne0_of_y0 hgood (by rwa [hym0] at hm1) using 1; ring
                    have hy21_ne : y2 + y1 ≠ 0 := fun hsum => hnum_mod (by
                      have h0 : (x2 - x1) * (x2 ^ 2 + x1 * x2 + x1 ^ 2 + (a : ℚ)) = 0 := by
                        linear_combination (y2 - y1) * hsum - (e2 - e1)
                      rw [(mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr (Ne.symm hx12)), mP_zero])
                    rw [show (y2 - y1) / (x2 - x1) = (x2 ^ 2 + x1 * x2 + x1 ^ 2 + (a : ℚ)) / (y2 + y1) by
                      field_simp [sub_ne_zero.mpr (Ne.symm hx12), hy21_ne]; linear_combination e2 - e1]
                    exact not_pI_pole hsnum_int hnum_mod
                      ((pDiv1_iff (pI_add hy2 hy1)).mpr (by rw [mP_add hy2 hy1]; linear_combination hym))
                      hy21_ne (pI_add hx1 hx2)
                  · have hnum_mod : ModP p (y2 - y1) ≠ 0 := by
                      rw [mP_sub hy2 hy1, show ModP p y2 - ModP p y1 = -(2 : ZMod p) * ModP p y1 by linear_combination hym]
                      exact mul_ne_zero (neg_ne_zero.mpr (two_ne_zero_zmod hp3)) hym0
                    exact not_pI_pole (pI_sub hy2 hy1) hnum_mod
                      ((pDiv1_iff (pI_sub hx2 hx1)).mpr (by rw [mP_sub hx2 hx1, hxm, sub_self]))
                      (sub_ne_zero.mpr (Ne.symm hx12)) (pI_add hx1 hx2)
                simp only [redPFun, hnotint, ↓reduceDIte]; rfl
            · have hym_eq : ModP p y1 = ModP p y2 := by
                rcases mul_eq_zero.mp (show (ModP p y1 - ModP p y2) * (ModP p y1 + ModP p y2) = 0 by
                  linear_combination hysq) with h | h
                · exact sub_eq_zero.mp h
                · exact absurd (eq_neg_of_add_eq_zero_left h) hym
              have hym_ne0 : ModP p y1 ≠ 0 := fun h0 => hym (by rw [h0, ← hym_eq, h0, neg_zero])
              have hred_eq : redPFun p hp3 a b hgood (.some x2 y2 h2) = redPFun p hp3 a b hgood (.some x1 y1 h1) := by
                simp only [redPFun, hx1, hx2, ↓reduceDIte]; congr 1 <;> exact Eq.symm (by assumption)
              have hyn_m : ModP p y1 ≠ (Ep p a b).negY (ModP p x1) (ModP p y1) := by
                rw [sw_negY]; rwa [← hym_eq] at hym
              rw [hred_eq]
              by_cases hx12 : x1 = x2
              · subst hx12; have := y_eq_of_x_eq hPQ; subst this
                have hy0 : y1 ≠ 0 := fun h0 => hym_ne0 (by rw [h0, mP_zero])
                rw [Point.add_of_Y_ne (by rw [sw_negY]; intro hc; exact hy0 (by linarith))]
                let L := (E a b).slope x1 x1 y1 y1
                have hL_eq : L = (3 * x1 ^ 2 + (a : ℚ)) / (2 * y1) := sw_slope_self two_ne_zero _ _ hy0
                have h2y_mod : ModP p (2 * y1) ≠ 0 := by
                  rw [mP_mul (pI_ofNat p 2) hy1, mP_ofNat]; exact mul_ne_zero (two_ne_zero_zmod hp3) hym_ne0
                have hL_int : IsPInt p L := by rw [hL_eq]; exact pI_div htnum_int h2y_int h2y_mod
                have hL_mod : ModP p L = (Ep p a b).slope (ModP p x1) (ModP p x1) (ModP p y1) (ModP p y1) := by
                  rw [hL_eq, mP_div htnum_int h2y_int h2y_mod, sw_slope_self (two_ne_zero_zmod hp3) _ _ hym_ne0,
                    htnum_mod, mP_mul (pI_ofNat p 2) hy1, mP_ofNat]
                obtain ⟨hx3_int, hx3_m, hy3_m⟩ := mP_addXY (a := a) (b := b) hx1 hx1 hy1 hL_int rfl rfl rfl hL_mod
                dsimp only [L] at hx3_int hx3_m hy3_m
                simp only [redPFun, dif_pos hx3_int, dif_pos hx1]; rw [Point.add_of_Y_ne hyn_m]
                exact pt_ext hx3_m hy3_m
              · rw [Point.add_of_X_ne hx12]
                let L := (E a b).slope x1 x2 y1 y2
                have hy21_mod : ModP p (y2 + y1) ≠ 0 := by
                  rw [mP_add hy2 hy1, ← hym_eq, show ModP p y1 + ModP p y1 = 2 * ModP p y1 by ring]
                  exact mul_ne_zero (two_ne_zero_zmod hp3) hym_ne0
                have hy21_ne : y2 + y1 ≠ 0 := fun h0 => hy21_mod (by rw [h0, mP_zero])
                have hL_eq : L = (x2 ^ 2 + x1 * x2 + x1 ^ 2 + (a : ℚ)) / (y2 + y1) := by
                  rw [show L = (y2 - y1) / (x2 - x1) from sw_slope_ne _ _ hx12]
                  field_simp [sub_ne_zero.mpr (Ne.symm hx12), hy21_ne]; linear_combination e2 - e1
                have hL_int : IsPInt p L := by rw [hL_eq]; exact pI_div hsnum_int (pI_add hy2 hy1) hy21_mod
                have hL_mod : ModP p L = (Ep p a b).slope (ModP p x1) (ModP p x1) (ModP p y1) (ModP p y1) := by
                  rw [hL_eq, mP_div hsnum_int (pI_add hy2 hy1) hy21_mod,
                    sw_slope_self (two_ne_zero_zmod hp3) _ _ hym_ne0,
                    show ModP p (x2 ^ 2 + x1 * x2 + x1 ^ 2 + (a : ℚ)) = mH p snum' from rfl,
                    mP_add hy2 hy1]; simp [snum', x1', x2', ← hxm, ← hym_eq]; congr 1 <;> ring
                obtain ⟨hx3_int, hx3_m, hy3_m⟩ := mP_addXY (a := a) (b := b) hx1 hx2 hy1 hL_int rfl hxm.symm rfl hL_mod
                dsimp only [L] at hx3_int hx3_m hy3_m
                simp only [redPFun, dif_pos hx3_int, dif_pos hx1]; rw [Point.add_of_Y_ne hyn_m]
                exact pt_ext hx3_m hy3_m
          · have hx12 : x1 ≠ x2 := fun h => hxm (by rw [h])
            rw [Point.add_of_X_ne hx12]
            have hdx_mod : ModP p (x2 - x1) ≠ 0 := by rw [mP_sub hx2 hx1]; exact sub_ne_zero.mpr (Ne.symm hxm)
            let L := (E a b).slope x1 x2 y1 y2
            have hL_eq : L = (y2 - y1) / (x2 - x1) := sw_slope_ne _ _ hx12
            have hL_int : IsPInt p L := by rw [hL_eq]; exact pI_div (pI_sub hy2 hy1) (pI_sub hx2 hx1) hdx_mod
            have hL_mod : ModP p L = (Ep p a b).slope (ModP p x1) (ModP p x2) (ModP p y1) (ModP p y2) := by
              rw [hL_eq, mP_div (pI_sub hy2 hy1) (pI_sub hx2 hx1) hdx_mod, mP_sub hy2 hy1, mP_sub hx2 hx1,
                sw_slope_ne _ _ hxm]
            obtain ⟨hx3_int, hx3_m, hy3_m⟩ := mP_addXY (a := a) (b := b) hx1 hx2 hy1 hL_int rfl rfl rfl hL_mod
            dsimp only [L] at hx3_int hx3_m hy3_m
            simp only [redPFun, dif_pos hx3_int, dif_pos hx1, dif_pos hx2]; rw [Point.add_of_X_ne hxm]
            exact pt_ext hx3_m hy3_m
        · rw [add_comm, redPFun_add_ker_left hp3 hgood h2 h1 hx2 hx1]
          have h0 : redPFun p hp3 a b hgood (.some x2 y2 h2) = 0 := by simp [redPFun, hx2]; rfl
          rw [h0, add_zero]
      · by_cases hx2 : IsPInt p x2
        · rw [redPFun_add_ker_left hp3 hgood h1 h2 hx1 hx2]
          have h0 : redPFun p hp3 a b hgood (.some x1 y1 h1) = 0 := by simp [redPFun, hx1]; rfl
          rw [h0, zero_add]
        · have hP_ker : redPFun p hp3 a b hgood (.some x1 y1 h1) = 0 := by simp [redPFun, hx1]; rfl
          have hQ_ker : redPFun p hp3 a b hgood (.some x2 y2 h2) = 0 := by simp [redPFun, hx2]; rfl
          rw [hP_ker, hQ_ker, add_zero]
          set R := Point.some (W' := E a b) x1 y1 h1 + .some x2 y2 h2
          cases hR : R with
          | zero => rfl
          | some x3 y3 h3 =>
            by_cases hx3 : IsPInt p x3
            · exfalso
              have hnegP : -(Point.some (W' := E a b) x1 y1 h1) + R = .some x2 y2 h2 := by simp only [R]; abel
              rw [hR, sw_neg_some] at hnegP
              have hred := congrArg (redPFun p hp3 a b hgood) hnegP
              rw [redPFun_add_ker_left hp3 hgood _ h3 hx1 hx3, hQ_ker] at hred; simp [redPFun, hx3] at hred
            · simp only [redPFun, hx3, ↓reduceDIte]; rfl
noncomputable def redPHom (p : ℕ) [Fact p.Prime] (hp3 : 3 ≤ p) (a b : ℤ) (hgood : IsGoodRed p a b) :
    (E a b).Point →+ (Ep p a b).Point where
  toFun := redPFun p hp3 a b hgood; map_zero' := redPFun_zero p hp3 a b hgood; map_add' := redPFun_add hp3 hgood
/-! ### Part 4 -/
def coordZ {a b : ℤ} : (E a b).Point → ℚ
  | .zero => 0
  | .some x y _ => x / y
def coordW {a b : ℤ} : (E a b).Point → ℚ
  | .zero => 0
  | .some _ y _ => 1 / y
lemma coordZ_neg {a b : ℤ} (P : (E a b).Point) : coordZ (-P) = -coordZ P := by
  cases P with
  | zero => change coordZ (-0) = -coordZ 0; simp [coordZ]
  | some x y h => rw [sw_neg_some]; simp [coordZ]; ring
theorem formal_group_vieta_z {a b x1 x2 x3 lam nu : ℚ}
    (h1 : lam * x1 + nu ≠ 0) (h2 : lam * x2 + nu ≠ 0) (h3 : lam * x3 + nu ≠ 0) (hnu : nu ≠ 0)
    (hs1 : x1 + x2 + x3 = lam ^ 2)
    (hs2 : x1 * x2 + x2 * x3 + x3 * x1 = a - 2 * lam * nu)
    (hs3 : x1 * x2 * x3 = nu ^ 2 - b) :
    x1 / (lam * x1 + nu) + x2 / (lam * x2 + nu) - (-x3 / (lam * x3 + nu)) =
      -(2 * a * (-lam / nu) * (1 / nu) + 3 * b * (-lam / nu) ^ 2 * (1 / nu)) /
        (1 + a * (-lam / nu) ^ 2 + b * (-lam / nu) ^ 3) := by
  have hden : (lam * x1 + nu) * (lam * x2 + nu) * (lam * x3 + nu) =
      nu ^ 3 + a * lam ^ 2 * nu - b * lam ^ 3 := by
    linear_combination lam ^ 3 * hs3 + lam ^ 2 * nu * hs2 + lam * nu ^ 2 * hs1
  have hnum : x1 * (lam * x2 + nu) * (lam * x3 + nu) + x2 * (lam * x1 + nu) * (lam * x3 + nu) +
      x3 * (lam * x1 + nu) * (lam * x2 + nu) = 2 * a * lam * nu - 3 * b * lam ^ 2 := by
    linear_combination 3 * lam ^ 2 * hs3 + 2 * lam * nu * hs2 + nu ^ 2 * hs1
  have hlhs : x1 / (lam * x1 + nu) + x2 / (lam * x2 + nu) - (-x3 / (lam * x3 + nu)) =
      (2 * a * lam * nu - 3 * b * lam ^ 2) / (nu ^ 3 + a * lam ^ 2 * nu - b * lam ^ 3) := by
    set d1 := lam * x1 + nu; set d2 := lam * x2 + nu; set d3 := lam * x3 + nu
    rw [← hden, ← hnum, eq_div_iff (mul_ne_zero (mul_ne_zero h1 h2) h3), sub_mul, add_mul]
    have t1 : x1 / d1 * (d1 * d2 * d3) = x1 * d2 * d3 := by
      rw [show d1 * d2 * d3 = d1 * (d2 * d3) by ring, ← mul_assoc, div_mul_cancel₀ _ h1]; ring
    have t2 : x2 / d2 * (d1 * d2 * d3) = x2 * d1 * d3 := by
      rw [show d1 * d2 * d3 = d2 * (d1 * d3) by ring, ← mul_assoc, div_mul_cancel₀ _ h2]; ring
    have t3 : -x3 / d3 * (d1 * d2 * d3) = -(x3 * d1 * d2) := by
      rw [show d1 * d2 * d3 = d3 * (d1 * d2) by ring, ← mul_assoc, div_mul_cancel₀ _ h3]; ring
    rw [t1, t2, t3]; ring
  rw [hlhs]
  have hden_ne : nu ^ 3 + a * lam ^ 2 * nu - b * lam ^ 3 ≠ 0 := by
    rw [← hden]; exact mul_ne_zero (mul_ne_zero h1 h2) h3
  have hnu2 : nu ^ 2 ≠ 0 := pow_ne_zero 2 hnu; have hnu3 : nu ^ 3 ≠ 0 := pow_ne_zero 3 hnu
  rw [show 1 + a * (-lam / nu) ^ 2 + b * (-lam / nu) ^ 3 = (nu ^ 3 + a * lam ^ 2 * nu - b * lam ^ 3) / nu ^ 3 by
    rw [div_pow, div_pow]; field_simp [hnu, hnu2, hnu3]; ring]
  rw [div_pow]; field_simp [hnu, hnu2, hnu3, hden_ne]; ring
lemma mem_ker_iff {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) {a b : ℤ} (hgood : IsGoodRed p a b)
    (P : (E a b).Point) :
    P ∈ (redPHom p hp3 a b hgood).ker ↔ P = 0 ∨ ∃ x y h, P = Point.some x y h ∧ ¬ IsPInt p x := by
  cases P with
  | zero => exact ⟨fun _ => Or.inl rfl, fun _ => (redPHom p hp3 a b hgood).ker.zero_mem⟩
  | some x y h =>
    simp only [AddMonoidHom.mem_ker, redPHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk, redPFun]
    by_cases hx : IsPInt p x
    · simp only [hx, ↓reduceDIte]
      exact ⟨fun h0 => absurd h0 (by simp), fun hc => by
        rcases hc with h0 | ⟨_, _, _, heq, hnx⟩
        · exact absurd h0 (by simp)
        · obtain ⟨rfl, rfl⟩ := Point.some.inj heq; exact absurd hx hnx⟩
    · simp only [hx, ↓reduceDIte]; exact ⟨fun _ => Or.inr ⟨x, y, h, rfl, hx⟩, fun _ => rfl⟩
lemma ker_z_w_pdiv {p : ℕ} [Fact p.Prime] {a b : ℤ} {x y : ℚ}
    (heq : y ^ 2 = x ^ 3 + (a : ℚ) * x + (b : ℚ)) (hx : ¬ IsPInt p x) :
    ∃ e : ℕ, 1 ≤ e ∧ y ≠ 0 ∧ IsPDiv p e (x / y) ∧ ¬ IsPDiv p (e + 1) (x / y) ∧ IsPDiv p (3 * e) (1 / y) := by
  have hp : p.Prime := Fact.out
  obtain ⟨t, ht_pos, hxd, hyd⟩ := rat_point_denom_sq heq
  have hp_t : p ∣ t := hp.dvd_of_dvd_pow (hxd ▸ Classical.not_not.mp hx)
  let e := t.factorization p
  have he1 : 1 ≤ e := (hp.pow_dvd_iff_le_factorization (Nat.ne_of_gt ht_pos)).mp (by simpa using hp_t)
  have hpe1_t : ¬ (p ^ (e + 1) ∣ t) := fun hd => by
    have hle : e + 1 ≤ e := (hp.pow_dvd_iff_le_factorization (Nat.ne_of_gt ht_pos)).mp hd
    omega
  have hpu : ¬ (p ∣ x.num.natAbs) := fun hd =>
    hp.not_dvd_one (x.reduced.gcd_eq_one ▸ Nat.dvd_gcd hd (hxd ▸ dvd_pow hp_t (by decide)))
  have hpr : ¬ (p ∣ y.num.natAbs) := fun hd =>
    hp.not_dvd_one (y.reduced.gcd_eq_one ▸ Nat.dvd_gcd hd (hyd ▸ dvd_pow hp_t (by decide)))
  have hyne : y ≠ 0 := fun h0 => by
    subst h0; simp at hyd; have : t = 1 := by nlinarith
    subst this; exact hp.not_dvd_one hp_t
  obtain ⟨sgn, hsgn, hsgn_abs, hsgn_eq⟩ := int_eq_sgn_mul_natAbs y.num
  have htQ : (t : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt ht_pos)
  have hyaQ : (y.num.natAbs : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hyne))
  obtain ⟨t', ht'⟩ := (Nat.ordProj_dvd t p : p ^ e ∣ t)
  have hpt' : ¬ (p ∣ t') := fun ⟨m, hm⟩ => hpe1_t ⟨m, by rw [ht', hm, pow_succ]; ring⟩
  have hz_eq : x / y = (((p : ℤ) ^ e * (sgn * x.num * (t' : ℤ)) : ℤ) : ℚ) / (y.num.natAbs : ℚ) := by
    conv_lhs => rw [← Rat.num_div_den x, ← Rat.num_div_den y, hxd, hyd, hsgn_eq]
    rcases hsgn with rfl | rfl <;> (push_cast; field_simp [htQ, hyaQ]; rw [ht']; push_cast; ring)
  have hw_eq : 1 / y = (((p : ℤ) ^ (3 * e) * (sgn * (t' : ℤ) ^ 3) : ℤ) : ℚ) / (y.num.natAbs : ℚ) := by
    conv_lhs => rw [← Rat.num_div_den y, hyd, hsgn_eq]
    rcases hsgn with rfl | rfl <;> (push_cast; field_simp [htQ, hyaQ]; rw [ht']; push_cast; rw [mul_pow, ← pow_mul, mul_comm e 3]; try ring)
  refine ⟨e, he1, hyne, pD_iff.mpr ⟨_, _, hpr, hz_eq⟩, ?_, pD_iff.mpr ⟨_, _, hpr, hw_eq⟩⟩
  intro hdiv
  obtain ⟨a', b', hpb', hq'⟩ := pD_iff.mp hdiv
  have hint : (p : ℤ) ^ e * (sgn * x.num * (t' : ℤ)) * (b' : ℤ) =
      (p : ℤ) ^ (e + 1) * a' * (y.num.natAbs : ℤ) := Int.cast_injective (α := ℚ) (by
    have h1 := (div_eq_div_iff hyaQ (ne0_of_not_dvd hpb')).mp (hz_eq.symm.trans hq')
    simp only [Int.cast_mul, Int.cast_pow, Int.cast_natCast] at h1 ⊢; exact h1)
  have hcan : sgn * x.num * (t' : ℤ) * (b' : ℤ) = (p : ℤ) * (a' * (y.num.natAbs : ℤ)) :=
    mul_left_cancel₀ (pow_ne_zero e (Int.ofNat_ne_zero.mpr hp.ne_zero)) (by rw [pow_succ] at hint; linarith)
  have hp_dvd : p ∣ (sgn * x.num * (t' : ℤ) * (b' : ℤ)).natAbs := by
    simpa using Int.natAbs_dvd_natAbs.mpr (show (p : ℤ) ∣ sgn * x.num * (t' : ℤ) * (b' : ℤ) from ⟨_, hcan⟩)
  simp only [Int.natAbs_mul, hsgn_abs, one_mul, Int.natAbs_natCast] at hp_dvd
  rcases hp.dvd_mul.mp hp_dvd with h1 | h2
  · rcases hp.dvd_mul.mp h1 with h3 | h4
    · exact hpu h3
    · exact hpt' h4
  · exact hpb' h2
lemma ker_w_of_z {p e : ℕ} [Fact p.Prime] {a b : ℤ} {x y : ℚ}
    (heq : y ^ 2 = x ^ 3 + (a : ℚ) * x + (b : ℚ)) (hx : ¬ IsPInt p x) (hz : IsPDiv p e (x / y)) :
    IsPDiv p (3 * e) (1 / y) := by
  obtain ⟨e0, _, _, _, hz_not, hw_e0⟩ := ker_z_w_pdiv heq hx
  have : e ≤ e0 := by by_contra hlt; exact hz_not (pD_mono hz (by omega))
  exact pD_mono hw_e0 (by omega)
section Red
variable {p : ℕ} [Fact p.Prime] (hp3 : 3 ≤ p) {a b : ℤ} (hgood : IsGoodRed p a b)
theorem formal_group_add_congr {e : ℕ} (he : 1 ≤ e) {P Q : (E a b).Point}
    (hP : P ∈ (redPHom p hp3 a b hgood).ker) (hQ : Q ∈ (redPHom p hp3 a b hgood).ker)
    (hzP : IsPDiv p e (coordZ P)) (hzQ : IsPDiv p e (coordZ Q)) :
    IsPDiv p (5 * e) (coordZ P + coordZ Q - coordZ (P + Q)) := by
  by_cases hP0 : P = 0; · subst hP0; simpa [coordZ] using pD_zero p (5 * e)
  by_cases hQ0 : Q = 0; · subst hQ0; simpa [coordZ] using pD_zero p (5 * e)
  by_cases hPQ : P = -Q
  · subst hPQ; rw [neg_add_cancel, coordZ_neg]; simpa [coordZ] using pD_zero p (5 * e)
  have hPQ_ker := (redPHom p hp3 a b hgood).ker.add_mem hP hQ
  rcases (mem_ker_iff hp3 hgood P).mp hP with h | ⟨x1, y1, h1, rfl, hx1⟩; · exact absurd h hP0
  rcases (mem_ker_iff hp3 hgood Q).mp hQ with h | ⟨x2, y2, h2, rfl, hx2⟩; · exact absurd h hQ0
  have e1 := (sw_eq_iff (a : ℚ) (b : ℚ) x1 y1).mp h1.1
  have e2 := (sw_eq_iff (a : ℚ) (b : ℚ) x2 y2).mp h2.1
  obtain ⟨_, _, hy1_ne, _, _, _⟩ := ker_z_w_pdiv e1 hx1
  obtain ⟨_, _, hy2_ne, _, _, _⟩ := ker_z_w_pdiv e2 hx2
  have hw1 := ker_w_of_z e1 hx1 hzP; have hw2 := ker_w_of_z e2 hx2 hzQ
  set z1 := x1 / y1; set w1 := 1 / y1; set z2 := x2 / y2; set w2 := 1 / y2
  have hw1_eq : w1 = z1 ^ 3 + (a : ℚ) * z1 * w1 ^ 2 + (b : ℚ) * w1 ^ 3 := by
    simp only [z1, w1]; field_simp [hy1_ne]; linear_combination e1
  have hw2_eq : w2 = z2 ^ 3 + (a : ℚ) * z2 * w2 ^ 2 + (b : ℚ) * w2 ^ 3 := by
    simp only [z2, w2]; field_simp [hy2_ne]; linear_combination e2
  have hline : ∃ lam nu x3 y3 : ℚ,
      y1 = lam * x1 + nu ∧ y2 = lam * x2 + nu ∧ x1 + x2 + x3 = lam ^ 2 ∧
      x1 * x2 + x2 * x3 + x3 * x1 = (a : ℚ) - 2 * lam * nu ∧ x1 * x2 * x3 = nu ^ 2 - (b : ℚ) ∧
      y3 = -(lam * x3 + nu) ∧
      (∃ h3, Point.some (W' := E a b) x1 y1 h1 + .some x2 y2 h2 = .some x3 y3 h3) ∧
      nu ≠ 0 ∧ IsPDiv p (2 * e) (-lam / nu) := by
    by_cases hx12 : x1 = x2
    · subst hx12; have := y_eq_of_x_eq hPQ; subst this
      set lam := (3 * x1 ^ 2 + (a : ℚ)) / (2 * y1); set nu := y1 - lam * x1
      set x3 := lam ^ 2 - 2 * x1; set y3 := -(lam * x3 + nu)
      have hyn : y1 ≠ (E a b).negY x1 y1 := by rw [sw_negY]; intro hc; exact hy1_ne (by linarith)
      have hax : (E a b).addX x1 x1 ((E a b).slope x1 x1 y1 y1) = x3 := by
        rw [sw_slope_self two_ne_zero _ _ hy1_ne, sw_addX]; simp only [x3, lam]; ring
      have hay : (E a b).addY x1 x1 y1 ((E a b).slope x1 x1 y1 y1) = y3 := by
        rw [sw_slope_self two_ne_zero _ _ hy1_ne, sw_addY, sw_addX]; simp only [y3, x3, nu, lam]; ring
      have hadd : ∃ h3, Point.some (W' := E a b) x1 y1 h1 + .some x1 y1 h1 = .some x3 y3 h3 :=
        ⟨by have hns := (E a b).nonsingular_add h1 h1 (fun hc => hyn hc.2); rwa [hax, hay] at hns,
         by rw [Point.add_of_Y_ne hyn]; exact pt_ext hax hay⟩
      set E1 := -(2 * (a : ℚ) * z1 * w1 + 3 * (b : ℚ) * w1 ^ 2)
      have hE1a : IsPDiv p (4 * e) (2 * (a : ℚ) * z1 * w1) := by
        rw [mul_assoc]
        exact pD_pmul (pI_mul (pI_ofNat p 2) (pI_intCast p a))
          (by rw [show 4 * e = e + 3 * e by omega]; exact pD_mul hzP hw1)
      have hE1 : IsPDiv p (4 * e) E1 := pD_neg <| pD_add hE1a
        (pD_pmul (pI_mul (pI_ofNat p 3) (pI_intCast p b)) (pD_mono (pD_sq hw1) (by omega)))
      obtain ⟨hD_int, hD_mod, hD_ne⟩ := pD_unit1 (by omega) hE1
      have hnu_eq : nu = -(1 + E1) / (2 * w1) := by
        simp only [nu, lam, E1, z1, w1]; field_simp [hy1_ne]; linear_combination 3 * e1
      have hnu_ne : nu ≠ 0 := by
        rw [hnu_eq]; exact div_ne_zero (neg_ne_zero.mpr hD_ne) (mul_ne_zero two_ne_zero (div_ne_zero one_ne_zero hy1_ne))
      have halpha_div : IsPDiv p (2 * e) (-lam / nu) := by
        rw [show -lam / nu = (3 * z1 ^ 2 + (a : ℚ) * w1 ^ 2) / (1 + E1) by
          rw [hnu_eq]; simp only [lam, z1, w1]; rw [div_pow, div_pow]; field_simp [hy1_ne, hD_ne]]
        exact pD_div_unit (pD_add (pD_pmul (pI_ofNat p 3) (pD_sq hzP))
          (pD_pmul (pI_intCast p a) (pD_mono (pD_sq hw1) (by omega)))) hD_int (by rw [hD_mod]; exact one_ne_zero)
      have h2yl : 2 * y1 * lam = 3 * x1 ^ 2 + (a : ℚ) := by simp only [lam]; field_simp [hy1_ne]
      refine ⟨lam, nu, x3, y3, by simp only [nu]; ring, by simp only [nu]; ring, by simp only [x3]; ring, ?_, ?_,
        rfl, hadd, hnu_ne, halpha_div⟩
      · simp only [x3, nu]; linear_combination h2yl
      · simp only [x3, nu]; linear_combination x1 * h2yl - e1
    · have hdx : x2 - x1 ≠ 0 := sub_ne_zero.mpr (Ne.symm hx12)
      set lam := (y2 - y1) / (x2 - x1); set nu := y1 - lam * x1
      set x3 := lam ^ 2 - x1 - x2; set y3 := -(lam * x3 + nu)
      have hax : (E a b).addX x1 x2 ((E a b).slope x1 x2 y1 y2) = x3 := by
        rw [sw_slope_ne _ _ hx12, sw_addX]
      have hay : (E a b).addY x1 x2 y1 ((E a b).slope x1 x2 y1 y2) = y3 := by
        rw [sw_slope_ne _ _ hx12, sw_addY, sw_addX]; simp only [y3, x3, nu, lam]; ring
      have hadd : ∃ h3, Point.some (W' := E a b) x1 y1 h1 + .some x2 y2 h2 = .some x3 y3 h3 :=
        ⟨by have hns := (E a b).nonsingular_add h1 h2 (fun hc => hx12 hc.1); rwa [hax, hay] at hns,
         by rw [Point.add_of_X_ne hx12]; exact pt_ext hax hay⟩
      set E2 := -((a : ℚ) * z1 * (w2 + w1) + (b : ℚ) * (w2 ^ 2 + w1 * w2 + w1 ^ 2))
      have hE2a : IsPDiv p (4 * e) ((a : ℚ) * z1 * (w2 + w1)) := by
        rw [mul_assoc]
        exact pD_pmul (pI_intCast p a)
          (by rw [show 4 * e = e + 3 * e by omega]; exact pD_mul hzP (pD_add hw2 hw1))
      have hE2 : IsPDiv p (4 * e) E2 := pD_neg <| pD_add hE2a
        (pD_pmul (pI_intCast p b) (pD_mono (pD_add (pD_add (pD_sq hw2)
          (by rw [show 2 * (3 * e) = 3 * e + 3 * e by omega]; exact pD_mul hw1 hw2)) (pD_sq hw1)) (by omega)))
      obtain ⟨hD_int, hD_mod, hD_ne⟩ := pD_unit1 (by omega) hE2
      have hz12 : z1 ≠ z2 := fun hzeq => by
        have hwd : (w2 - w1) * (1 + E2) = 0 := by simp only [E2]; rw [hzeq] at hw1_eq ⊢; linear_combination hw2_eq - hw1_eq
        have hweq : w2 = w1 := sub_eq_zero.mp ((mul_eq_zero.mp hwd).resolve_right hD_ne)
        have hyeq : y1 = y2 := by simp only [w1, w2] at hweq; field_simp [hy1_ne, hy2_ne] at hweq; exact hweq
        apply hx12; simp only [z1, z2, hyeq] at hzeq; field_simp [hy2_ne] at hzeq; exact hzeq
      have hnu_ne : nu ≠ 0 := fun hnu0 => by
        have hy1l : y1 = lam * x1 := by simp only [nu] at hnu0; linarith
        have hy2l : y2 = lam * x2 := by simp only [nu, lam] at hnu0 ⊢; field_simp [hdx] at hnu0 ⊢; linarith
        apply hz12; simp only [z1, z2]; field_simp [hy1_ne, hy2_ne]; rw [hy1l, hy2l]; ring
      have halpha_div : IsPDiv p (2 * e) (-lam / nu) := by
        rw [show -lam / nu = (z2 ^ 2 + z1 * z2 + z1 ^ 2 + (a : ℚ) * w2 ^ 2) / (1 + E2) by
          have h1 : -lam / nu = (w2 - w1) / (z2 - z1) := by
            simp only [lam, nu, z1, w1, z2, w2]; field_simp [hdx, hnu_ne, hy1_ne, hy2_ne, sub_ne_zero.mpr (Ne.symm hz12)]; ring
          rw [h1]; field_simp [sub_ne_zero.mpr (Ne.symm hz12), hD_ne]; simp only [E2]; linear_combination hw2_eq - hw1_eq]
        exact pD_div_unit (pD_add (pD_add (pD_add (pD_sq hzQ)
          (by rw [two_mul]; exact pD_mul hzP hzQ)) (pD_sq hzP))
          (pD_pmul (pI_intCast p a) (pD_mono (pD_sq hw2) (by omega))))
          hD_int (by rw [hD_mod]; exact one_ne_zero)
      have hsum_y : lam * (y2 + y1) = x2 ^ 2 + x1 * x2 + x1 ^ 2 + (a : ℚ) := by
        simp only [lam]; field_simp [hdx]; linear_combination e2 - e1
      have hdiff_y : y2 - y1 = lam * (x2 - x1) := by simp only [lam]; field_simp [hdx]
      refine ⟨lam, nu, x3, y3, by simp only [nu]; ring, by simp only [nu, lam]; field_simp [hdx]; ring,
        by simp only [x3]; ring, ?_, ?_, rfl, hadd, hnu_ne, halpha_div⟩
      · simp only [x3, nu]; linear_combination hsum_y - lam * hdiff_y
      · simp only [x3, nu]; linear_combination x1 * hsum_y - e1 - lam * x1 * hdiff_y
  obtain ⟨lam, nu, x3, y3, hy1l, hy2l, hs1, hs2, hs3, hy3l, ⟨h3, hadd⟩, hnu_ne, hα_div⟩ := hline
  have hy3_ne : y3 ≠ 0 := by
    rcases (mem_ker_iff hp3 hgood _).mp hPQ_ker with h0 | ⟨_, _, h', heq', hx'⟩
    · rw [hadd] at h0; exact absurd h0 (by simp)
    · rw [hadd] at heq'; obtain ⟨rfl, rfl⟩ := Point.some.inj heq'
      obtain ⟨_, _, hy3', _, _, _⟩ := ker_z_w_pdiv ((sw_eq_iff (a : ℚ) (b : ℚ) x3 y3).mp h'.1) hx'
      exact hy3'
  set α := -lam / nu; set β := 1 / nu
  have hβ_div : IsPDiv p (3 * e) β := by
    rw [show β = w1 - α * z1 by simp only [α, β, z1, w1]; field_simp [hy1_ne, hnu_ne]; linear_combination hy1l]
    exact pD_sub hw1 (by rw [show 3 * e = 2 * e + e by omega]; exact pD_mul hα_div hzP)
  have hα2 : IsPDiv p (4 * e) (α ^ 2) := by rw [show 4 * e = 2 * (2 * e) by omega]; exact pD_sq hα_div
  have hα3 : IsPDiv p (6 * e) (α ^ 3) := by rw [pow_succ, show 6 * e = 4 * e + 2 * e by omega]; exact pD_mul hα2 hα_div
  obtain ⟨hden_int, hden_mod, _⟩ := pD_unit1 (by omega)
    (pD_add (pD_pmul (pI_intCast p a) hα2) (pD_pmul (pI_intCast p b) (pD_mono hα3 (by omega))))
  rw [← add_assoc] at hden_int hden_mod
  have hvieta := formal_group_vieta_z (a := (a : ℚ)) (b := (b : ℚ))
    (by rw [← hy1l]; exact hy1_ne) (by rw [← hy2l]; exact hy2_ne)
    (fun h0 => hy3_ne (by rw [hy3l, h0, neg_zero])) hnu_ne hs1 hs2 hs3
  rw [show coordZ (Point.some (W' := E a b) x1 y1 h1) + coordZ (.some x2 y2 h2) -
      coordZ (Point.some (W' := E a b) x1 y1 h1 + .some x2 y2 h2) =
      -(2 * (a : ℚ) * α * β + 3 * (b : ℚ) * α ^ 2 * β) / (1 + (a : ℚ) * α ^ 2 + (b : ℚ) * α ^ 3) by
    rw [hadd]; simp only [coordZ]; rw [hy1l, hy2l, hy3l, div_neg, ← neg_div]; exact hvieta]
  have hnum1 : IsPDiv p (5 * e) (2 * (a : ℚ) * α * β) := by
    rw [mul_assoc (2 * (a : ℚ))]
    exact pD_pmul (pI_mul (pI_ofNat p 2) (pI_intCast p a))
      (by rw [show 5 * e = 2 * e + 3 * e by omega]; exact pD_mul hα_div hβ_div)
  have hnum2 : IsPDiv p (5 * e) (3 * (b : ℚ) * α ^ 2 * β) := by
    rw [mul_assoc (3 * (b : ℚ))]
    exact pD_pmul (pI_mul (pI_ofNat p 3) (pI_intCast p b)) (pD_mono (pD_mul hα2 hβ_div) (by omega))
  exact pD_div_unit (pD_neg (pD_add hnum1 hnum2)) hden_int (by rw [hden_mod]; exact one_ne_zero)
theorem formal_group_nsmul_congr {e : ℕ} (he : 1 ≤ e) {P : (E a b).Point}
    (hP : P ∈ (redPHom p hp3 a b hgood).ker) (hzP : IsPDiv p e (coordZ P)) (n : ℕ) :
    IsPDiv p e (coordZ (n • P)) ∧ IsPDiv p (e + 2) (coordZ (n • P) - (n : ℚ) * coordZ P) := by
  induction n with
  | zero => simpa [coordZ] using ⟨pD_zero p e, pD_zero p (e + 2)⟩
  | succ k ih =>
    have hstep2 := pD_mono (formal_group_add_congr hp3 hgood he
      ((redPHom p hp3 a b hgood).ker.nsmul_mem hP k) hP ih.1 hzP) (by omega : e + 2 ≤ 5 * e)
    rw [succ_nsmul]
    have hcongr : IsPDiv p (e + 2) (coordZ (k • P + P) - ((k + 1 : ℕ) : ℚ) * coordZ P) := by
      rw [show coordZ (k • P + P) - ((k + 1 : ℕ) : ℚ) * coordZ P =
        (coordZ (k • P) - (k : ℚ) * coordZ P) - (coordZ (k • P) + coordZ P - coordZ (k • P + P)) by push_cast; ring]
      exact pD_sub ih.2 hstep2
    refine ⟨?_, hcongr⟩
    rw [show coordZ (k • P + P) = (coordZ (k • P + P) - ((k + 1 : ℕ) : ℚ) * coordZ P) +
      ((k + 1 : ℕ) : ℚ) * coordZ P by ring]
    exact pD_add (pD_mono hcongr (by omega)) (pD_pmul (pI_natCast p (k + 1)) hzP)
theorem ker_redP_torsion_free {P : (E a b).Point}
    (hP : P ∈ (redPHom p hp3 a b hgood).ker) {n : ℕ} (hn : 0 < n) (htor : n • P = 0) : P = 0 := by
  have hp : p.Prime := Fact.out
  induction n using Nat.strong_induction_on generalizing P with
  | ind n ih =>
    by_cases hP0 : P = 0; · exact hP0
    by_cases hn1 : n = 1; · subst hn1; simpa using htor
    set q := n.minFac; have hq : q.Prime := Nat.minFac_prime hn1
    obtain ⟨m, hm⟩ := Nat.minFac_dvd n
    have hm_pos : 0 < m := Nat.pos_of_ne_zero (fun hm0 => by rw [hm0, mul_zero] at hm; omega)
    have hm_lt : m < n := by rw [hm]; nlinarith [hq.two_le]
    by_cases hmP : m • P = 0
    · exact ih m hm_lt hP hm_pos hmP
    · set Q := m • P
      have hQ_ker : Q ∈ (redPHom p hp3 a b hgood).ker := (redPHom p hp3 a b hgood).ker.nsmul_mem hP m
      have hqQ : q • Q = 0 := by simp only [Q]; rw [← mul_nsmul', ← hm]; exact htor
      rcases (mem_ker_iff hp3 hgood Q).mp hQ_ker with h0 | ⟨x, y, h, hQ_eq, hx⟩
      · exact absurd h0 hmP
      obtain ⟨e, he1, _, hz_div, hz_not, _⟩ := ker_z_w_pdiv ((sw_eq_iff (a : ℚ) (b : ℚ) x y).mp h.1) hx
      have hcongr := (formal_group_nsmul_congr hp3 hgood he1 hQ_ker (by rw [hQ_eq]; exact hz_div) q).2
      rw [hqQ] at hcongr
      have hq_z : IsPDiv p (e + 2) ((q : ℚ) * (x / y)) := by
        have h0 : coordZ (0 : (E a b).Point) = 0 := rfl
        rw [h0, zero_sub] at hcongr; have := pD_neg hcongr; rw [neg_neg, hQ_eq] at this; exact this
      exfalso
      by_cases hqp : q = p
      · rw [hqp] at hq_z; apply hz_not
        obtain ⟨a', b', hpb', hq'⟩ := pD_iff.mp hq_z
        refine pD_iff.mpr ⟨a', b', hpb', ?_⟩
        have h1 : (p : ℚ) * (x / y) = (p : ℚ) * (((p : ℤ) ^ (e + 1) * a' : ℤ) : ℚ) / (b' : ℚ) := by
          rw [hq']; push_cast; rw [pow_succ]; ring
        rw [mul_div_assoc] at h1; exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp.ne_zero) h1
      · apply hz_not
        have hq_unit : ModP p (q : ℚ) ≠ 0 := by
          rw [mP_natCast]; intro h0
          exact hqp ((Nat.prime_dvd_prime_iff_eq hp hq).mp ((ZMod.natCast_eq_zero_iff q p).mp h0)).symm
        have hdiv := pD_div_unit (pD_mono (m := e + 1) hq_z (by omega)) (pI_natCast p q) hq_unit
        rwa [mul_div_cancel_left₀ (x / y) (Nat.cast_ne_zero.mpr hq.ne_zero)] at hdiv
/-! ### Part 5 -/
theorem redP_injective_on_torsion {P Q : (E a b).Point}
    (hP : ∃ m : ℕ, 0 < m ∧ m • P = 0) (hQ : ∃ n : ℕ, 0 < n ∧ n • Q = 0)
    (heq : redPHom p hp3 a b hgood P = redPHom p hp3 a b hgood Q) : P = Q := by
  obtain ⟨m, hm, hmP⟩ := hP; obtain ⟨n, hn, hnQ⟩ := hQ
  have hker : P - Q ∈ (redPHom p hp3 a b hgood).ker := by rw [AddMonoidHom.mem_ker, map_sub, heq, sub_self]
  have htor : (m * n) • (P - Q) = 0 := by
    rw [nsmul_sub, show (m * n) • P = n • (m • P) by rw [mul_comm, mul_nsmul'], hmP, nsmul_zero,
      mul_nsmul', hnQ, nsmul_zero, sub_self]
  exact sub_eq_zero.mp (ker_redP_torsion_free hp3 hgood hker (Nat.mul_pos hm hn) htor)
theorem redP_restrict_injective (H : AddSubgroup (E a b).Point) [Finite H] :
    Function.Injective ((redPHom p hp3 a b hgood).domRestrict H) := by
  intro ⟨P, hP⟩ ⟨Q, hQ⟩ heq; apply Subtype.ext
  have htor : ∀ x : H, ∃ k : ℕ, 0 < k ∧ k • (x : (E a b).Point) = 0 := fun x => by
    have : Fintype H := Fintype.ofFinite H
    refine ⟨Fintype.card H, Fintype.card_pos_iff.mpr ⟨x⟩, ?_⟩
    obtain ⟨c, hc⟩ := addOrderOf_dvd_card (x := x)
    exact congrArg Subtype.val (show Fintype.card H • x = 0 by
      rw [hc, mul_comm, mul_nsmul', addOrderOf_nsmul_eq_zero, nsmul_zero])
  exact redP_injective_on_torsion hp3 hgood (htor ⟨P, hP⟩) (htor ⟨Q, hQ⟩) heq
include hp3 hgood in
theorem card_torsion_subgroup_dvd (H : AddSubgroup (E a b).Point) [Finite H] :
    Nat.card H ∣ Nat.card (Ep p a b).Point := by
  let f := (redPHom p hp3 a b hgood).domRestrict H
  have hfin_mod : Finite (Ep p a b).Point := by
    let e : (Ep p a b).Point → Option (ZMod p × ZMod p) := fun P =>
      match P with | .zero => none | .some x y _ => some (x, y)
    refine Finite.of_injective e (fun P Q hPQ => ?_)
    cases P <;> cases Q <;> simp [e] at hPQ ⊢
    exact hPQ
  have heq : Nat.card H = Nat.card f.range :=
    Nat.card_congr (AddEquiv.ofBijective (f.rangeRestrict)
      ⟨fun x y h => redP_restrict_injective hp3 hgood H (congrArg Subtype.val h), f.rangeRestrict_surjective⟩).toEquiv
  rw [heq]; exact ⟨f.range.index, (AddSubgroup.card_mul_index f.range).symm⟩
end Red
theorem card_torsion_subgroup_dvd_gcd {p1 p2 : ℕ} [Fact p1.Prime] [Fact p2.Prime]
    (hp1 : 3 ≤ p1) (hp2 : 3 ≤ p2) {a b : ℤ} (hg1 : IsGoodRed p1 a b) (hg2 : IsGoodRed p2 a b)
    (H : AddSubgroup (E a b).Point) [Finite H] :
    Nat.card H ∣ Nat.gcd (Nat.card (Ep p1 a b).Point) (Nat.card (Ep p2 a b).Point) :=
  Nat.dvd_gcd (card_torsion_subgroup_dvd hp1 hg1 H) (card_torsion_subgroup_dvd hp2 hg2 H)
end TorsionReductionInjectivity
