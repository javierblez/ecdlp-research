import Mathlib

/-!
# T-2453: BLS Rogue-Key Attack, BDN 2-Fork Delinearization, BGLS Aggregate Signatures,
and Small-Exponent RLC Batch Verification Soundness (`<= 1 / |S|`) in Lean 4

Standalone Mathlib formalization using strictly standard core axioms
(`propext`, `Classical.choice`, `Quot.sound`) and zero `sorry` / `axiom` / `native_decide`.

Sections:
1. Type-III prime-order bilinear group core `e : G1 -> G2 -> GT`, BLS completeness,
   subgroup uniqueness, ROM signing-query simulation, and constructive single-signer
   forgery -> co-CDH extraction
2. Constructive rogue-key attack against naive BLS multi-signatures (registering
   `pk_adv = [alpha]P2 - sum pk_i` forges `sigma = [alpha]M` under arbitrary victim keys)
3. BDN weighted multi-signature completeness, Proof-of-Possession (PoP) extraction,
   and NO-PoP BDN 2-fork delinearization canceling an arbitrary unknown rogue group
   element `R_rogue : G2` from two transcripts (`t1 != t2`) and chaining to co-CDH
4. BGLS distinct-message aggregate signature completeness plus both PoP and no-PoP
   co-image `G1` single-signer extractions
5. RLC batch verification completeness, same-message 2-pairing collapse, per-fiber
   uniqueness `<= 1`, and exact finite-set small-exponent soundness `|bad| * |S| <= |S|^n`
   (`Pr <= 1 / |S|`) over arbitrary nonempty finite weight sets `S subset ZMod r`
-/

open Finset

namespace BLSMultiSigBatchECDLP

/-! ## 1. Type-III Prime-Order Bilinear Group Core & Single-Signer BLS -> co-CDH -/

section BilinearCore

variable {r : ℕ} [Fact (Nat.Prime r)]

/-- Scalar multiplication `k ↦ k.val • Q` of a group element `Q : G` by `k : ZMod r`. -/
def ecMul {G : Type*} [AddCommGroup G] (k : ZMod r) (Q : G) : G := k.val • Q

theorem ecMul_zero {G : Type*} [AddCommGroup G] (Q : G) :
    ecMul (r := r) 0 Q = 0 := by
  simp [ecMul]

theorem ecMul_one {G : Type*} [AddCommGroup G] (Q : G) :
    ecMul (r := r) 1 Q = Q := by
  have hr1 : 1 < r := Nat.Prime.one_lt Fact.out
  simp [ecMul, ZMod.val_one'' hr1.ne']

omit [Fact (Nat.Prime r)] in
theorem nsmul_mod_eq {G : Type*} [AddCommGroup G] (Q : G) (hQ : r • Q = 0) (n : ℕ) :
    n • Q = (n % r) • Q := by
  have hdiv : n = r * (n / r) + n % r := (Nat.div_add_mod n r).symm
  conv_lhs => rw [hdiv]
  rw [add_nsmul, mul_nsmul, hQ, smul_zero, zero_add]

theorem ecMul_add {G : Type*} [AddCommGroup G] (Q : G) (hQ : r • Q = 0) (a b : ZMod r) :
    ecMul (a + b) Q = ecMul a Q + ecMul b Q := by
  unfold ecMul
  rw [ZMod.val_add, ← nsmul_mod_eq Q hQ (a.val + b.val), add_nsmul]

theorem ecMul_mul {G : Type*} [AddCommGroup G] (Q : G) (hQ : r • Q = 0) (a b : ZMod r) :
    ecMul (a * b) Q = ecMul a (ecMul b Q) := by
  unfold ecMul
  rw [ZMod.val_mul, ← nsmul_mod_eq Q hQ (a.val * b.val), mul_comm, mul_nsmul]

theorem ecMul_neg {G : Type*} [AddCommGroup G] (Q : G) (hQ : r • Q = 0) (a : ZMod r) :
    ecMul (-a) Q = -(ecMul a Q) := by
  have h := ecMul_add Q hQ a (-a)
  rw [add_neg_cancel, ecMul_zero] at h
  exact eq_neg_of_add_eq_zero_right h.symm

theorem ecMul_sub {G : Type*} [AddCommGroup G] (Q : G) (hQ : r • Q = 0) (a b : ZMod r) :
    ecMul (a - b) Q = ecMul a Q - ecMul b Q := by
  rw [sub_eq_add_neg, ecMul_add Q hQ, ecMul_neg Q hQ, sub_eq_add_neg]

theorem ecMul_sum {G : Type*} [AddCommGroup G] {ι : Type*} (Q : G) (hQ : r • Q = 0)
    (s : Finset ι) (f : ι → ZMod r) :
    ecMul (∑ i ∈ s, f i) Q = ∑ i ∈ s, ecMul (f i) Q := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simp [ecMul_zero]
  · intro i s' hi ih
    rw [Finset.sum_insert hi, Finset.sum_insert hi, ecMul_add Q hQ, ih]

theorem ecMul_eq_zero_iff {G : Type*} [AddCommGroup G] (P : G)
    (hord : r • P = 0) (hP : P ≠ 0) (k : ZMod r) :
    ecMul k P = 0 ↔ k = 0 := by
  constructor
  · intro hk
    by_contra hne
    have hinv : ecMul (k⁻¹ * k) P = ecMul k⁻¹ (ecMul k P) := ecMul_mul P hord k⁻¹ k
    rw [inv_mul_cancel₀ hne, ecMul_one, hk] at hinv
    unfold ecMul at hinv
    rw [smul_zero] at hinv
    exact hP hinv
  · intro hk; rw [hk, ecMul_zero]

theorem ecMul_injective {G : Type*} [AddCommGroup G] (P : G)
    (hord : r • P = 0) (hP : P ≠ 0) :
    Function.Injective (fun k : ZMod r => ecMul k P) := by
  intro a b hab
  dsimp only at hab
  have hsub : ecMul (a - b) P = 0 := by
    rw [ecMul_sub P hord, hab, sub_self]
  exact sub_eq_zero.mp ((ecMul_eq_zero_iff P hord hP (a - b)).mp hsub)

/-- Type-III prime-order bilinear group interface `e : G1 → G2 → GT`. -/
structure TypeIIIBilinearGroup (G1 G2 GT : Type*)
    [AddCommGroup G1] [AddCommGroup G2] [AddCommGroup GT] (r : ℕ) [Fact (Nat.Prime r)] where
  P1 : G1
  P2 : G2
  PT : GT
  e : G1 → G2 → GT
  ordP1 : r • P1 = 0
  ordP2 : r • P2 = 0
  ordPT : r • PT = 0
  PT_ne_zero : PT ≠ 0
  e_add_left : ∀ A1 A2 B, e (A1 + A2) B = e A1 B + e A2 B
  e_add_right : ∀ A B1 B2, e A (B1 + B2) = e A B1 + e A B2
  e_gen : e P1 P2 = PT

namespace TypeIIIBilinearGroup

variable {G1 G2 GT : Type*} [AddCommGroup G1] [AddCommGroup G2] [AddCommGroup GT]
variable (bg : TypeIIIBilinearGroup G1 G2 GT r)

theorem e_zero_left (B : G2) : bg.e 0 B = 0 := by
  have h : bg.e 0 B + bg.e 0 B = bg.e 0 B + 0 := by
    rw [← bg.e_add_left, add_zero, add_zero]
  exact add_left_cancel h

theorem e_zero_right (A : G1) : bg.e A 0 = 0 := by
  have h : bg.e A 0 + bg.e A 0 = bg.e A 0 + 0 := by
    rw [← bg.e_add_right, add_zero, add_zero]
  exact add_left_cancel h

theorem e_neg_left (A : G1) (B : G2) : bg.e (-A) B = -bg.e A B := by
  have h : bg.e A B + bg.e (-A) B = 0 := by
    rw [← bg.e_add_left, add_neg_cancel, bg.e_zero_left]
  exact eq_neg_of_add_eq_zero_right h

theorem e_neg_right (A : G1) (B : G2) : bg.e A (-B) = -bg.e A B := by
  have h : bg.e A B + bg.e A (-B) = 0 := by
    rw [← bg.e_add_right, add_neg_cancel, bg.e_zero_right]
  exact eq_neg_of_add_eq_zero_right h

theorem e_sub_left (A1 A2 : G1) (B : G2) : bg.e (A1 - A2) B = bg.e A1 B - bg.e A2 B := by
  rw [sub_eq_add_neg, bg.e_add_left, bg.e_neg_left, sub_eq_add_neg]

theorem e_sub_right (A : G1) (B1 B2 : G2) : bg.e A (B1 - B2) = bg.e A B1 - bg.e A B2 := by
  rw [sub_eq_add_neg, bg.e_add_right, bg.e_neg_right, sub_eq_add_neg]

theorem e_nsmul_left (n : ℕ) (A : G1) (B : G2) : bg.e (n • A) B = n • bg.e A B := by
  induction n with
  | zero => simp [bg.e_zero_left]
  | succ k ih => rw [succ_nsmul, succ_nsmul, bg.e_add_left, ih]

theorem e_nsmul_right (n : ℕ) (A : G1) (B : G2) : bg.e A (n • B) = n • bg.e A B := by
  induction n with
  | zero => simp [bg.e_zero_right]
  | succ k ih => rw [succ_nsmul, succ_nsmul, bg.e_add_right, ih]

theorem e_ecMul_left (k : ZMod r) (A : G1) (B : G2) :
    bg.e (ecMul k A) B = ecMul k (bg.e A B) :=
  bg.e_nsmul_left k.val A B

theorem e_ecMul_right (k : ZMod r) (A : G1) (B : G2) :
    bg.e A (ecMul k B) = ecMul k (bg.e A B) :=
  bg.e_nsmul_right k.val A B

theorem e_sum_left {ι : Type*} (s : Finset ι) (f : ι → G1) (B : G2) :
    bg.e (∑ i ∈ s, f i) B = ∑ i ∈ s, bg.e (f i) B := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simp [bg.e_zero_left]
  · intro i s' hi ih
    rw [Finset.sum_insert hi, Finset.sum_insert hi, bg.e_add_left, ih]

theorem e_sum_right {ι : Type*} (A : G1) (s : Finset ι) (f : ι → G2) :
    bg.e A (∑ i ∈ s, f i) = ∑ i ∈ s, bg.e A (f i) := by
  classical
  refine Finset.induction_on s ?_ ?_
  · simp [bg.e_zero_right]
  · intro i s' hi ih
    rw [Finset.sum_insert hi, Finset.sum_insert hi, bg.e_add_right, ih]

theorem ord_e_of_ord_right (A : G1) {B : G2} (hB : r • B = 0) : r • bg.e A B = 0 := by
  rw [← bg.e_nsmul_right, hB, bg.e_zero_right]

theorem ecMul_PT_inj {a b : ZMod r} (h : ecMul a bg.PT = ecMul b bg.PT) : a = b :=
  ecMul_injective bg.PT bg.ordPT bg.PT_ne_zero h

theorem e_ecMul_generators (a b : ZMod r) :
    bg.e (ecMul a bg.P1) (ecMul b bg.P2) = ecMul (a * b) bg.PT := by
  rw [bg.e_ecMul_left, bg.e_ecMul_right, bg.e_gen, ← ecMul_mul bg.PT bg.ordPT]

end TypeIIIBilinearGroup

variable {G1 G2 GT : Type*} [AddCommGroup G1] [AddCommGroup G2] [AddCommGroup GT]

/-- BLS public key `pk = [sk]P2`. -/
def blsPk (bg : TypeIIIBilinearGroup G1 G2 GT r) (sk : ZMod r) : G2 :=
  ecMul sk bg.P2

/-- BLS signature `σ = [sk]M`. -/
def blsSign (sk : ZMod r) (M : G1) : G1 :=
  ecMul sk M

/-- BLS pairing verification equation: `e(σ, P2) = e(M, pk)`. -/
def blsVerify (bg : TypeIIIBilinearGroup G1 G2 GT r) (pk : G2) (M σ : G1) : Prop :=
  bg.e σ bg.P2 = bg.e M pk

/-- Single-signer BLS completeness. -/
theorem bls_completeness (bg : TypeIIIBilinearGroup G1 G2 GT r) (sk : ZMod r) (M : G1) :
    blsVerify bg (blsPk bg sk) M (blsSign sk M) := by
  unfold blsVerify blsPk blsSign
  rw [bg.e_ecMul_left, bg.e_ecMul_right]

/-- BLS signature uniqueness in the prime-order subgroup `⟨P1⟩`. -/
theorem bls_subgroup_uniqueness (bg : TypeIIIBilinearGroup G1 G2 GT r) (sk m s : ZMod r)
    (hv : blsVerify bg (blsPk bg sk) (ecMul m bg.P1) (ecMul s bg.P1)) :
    ecMul s bg.P1 = blsSign sk (ecMul m bg.P1) := by
  unfold blsVerify blsPk at hv
  rw [bg.e_ecMul_left, bg.e_gen, bg.e_ecMul_generators] at hv
  have hs : s = m * sk := bg.ecMul_PT_inj hv
  unfold blsSign
  rw [hs, mul_comm, ecMul_mul bg.P1 bg.ordP1]

/-- ROM signing-query simulation: for programmed digest `H(m) = [u]P1` and `X1 = [x]P1`,
`[u]X1` is a valid BLS signature under `pk = [x]P2` without knowing `x`. -/
theorem bls_rom_query_sim (bg : TypeIIIBilinearGroup G1 G2 GT r) (x u : ZMod r) :
    blsVerify bg (blsPk bg x) (ecMul u bg.P1) (ecMul u (ecMul x bg.P1)) := by
  unfold blsVerify blsPk
  rw [bg.e_ecMul_left, bg.e_ecMul_left, bg.e_gen, bg.e_ecMul_generators,
    ← ecMul_mul bg.PT bg.ordPT]

/-- **Constructive Single-Signer BLS Forgery → co-CDH Extraction**:
given co-CDH instance `(A = [a]P1, B1 = [b]P1, B2 = [b]P2)` and programmed challenge digest
`M* = [γ]A + [δ]P1` (`γ ≠ 0`), any valid signature `σ` (`blsVerify bg B2 M* σ`) constructs
`W = [γ⁻¹](σ - [δ]B1)` solving the co-CDH pairing target `e(W, P2) = [a * b]PT`. -/
theorem bls_single_forgery_to_cocdh (bg : TypeIIIBilinearGroup G1 G2 GT r)
    (a b γ δ : ZMod r) (hγ : γ ≠ 0) (σ : G1)
    (hv : blsVerify bg (ecMul b bg.P2) (ecMul γ (ecMul a bg.P1) + ecMul δ bg.P1) σ) :
    let W : G1 := ecMul (γ⁻¹) (σ - ecMul δ (ecMul b bg.P1))
    bg.e W bg.P2 = ecMul (a * b) bg.PT := by
  intro W
  unfold blsVerify at hv
  unfold W
  rw [bg.e_ecMul_left, bg.e_sub_left, hv, bg.e_add_left]
  rw [bg.e_ecMul_left, bg.e_ecMul_generators, bg.e_ecMul_generators]
  rw [bg.e_ecMul_left, bg.e_ecMul_left, bg.e_gen, ← ecMul_mul bg.PT bg.ordPT]
  rw [← ecMul_mul bg.PT bg.ordPT]
  have hsub : ecMul (γ * (a * b)) bg.PT + ecMul (δ * b) bg.PT - ecMul (δ * b) bg.PT =
      ecMul (γ * (a * b)) bg.PT := by abel
  rw [hsub, ← ecMul_mul bg.PT bg.ordPT, ← mul_assoc, inv_mul_cancel₀ hγ, one_mul]

/-- When the forgery lies in `⟨P1⟩`, the extracted co-CDH point equals `[a * b]P1` identically. -/
theorem bls_single_forgery_to_cocdh_exact (bg : TypeIIIBilinearGroup G1 G2 GT r)
    (a b γ δ s : ZMod r) (hγ : γ ≠ 0)
    (hv : blsVerify bg (ecMul b bg.P2) (ecMul γ (ecMul a bg.P1) + ecMul δ bg.P1) (ecMul s bg.P1)) :
    ecMul (γ⁻¹) (ecMul s bg.P1 - ecMul δ (ecMul b bg.P1)) = ecMul (a * b) bg.P1 := by
  have hpair := bls_single_forgery_to_cocdh bg a b γ δ hγ (ecMul s bg.P1) hv
  dsimp only at hpair
  have hW : ecMul (γ⁻¹) (ecMul s bg.P1 - ecMul δ (ecMul b bg.P1)) =
      ecMul (γ⁻¹ * (s - δ * b)) bg.P1 := by
    rw [← ecMul_mul bg.P1 bg.ordP1, ← ecMul_sub bg.P1 bg.ordP1, ← ecMul_mul bg.P1 bg.ordP1]
  rw [hW] at hpair ⊢
  rw [bg.e_ecMul_left, bg.e_gen] at hpair
  have hsc : γ⁻¹ * (s - δ * b) = a * b := bg.ecMul_PT_inj hpair
  rw [hsc]

end BilinearCore

/-! ## 2. Constructive Rogue-Key Attack Against Naive BLS Multi-Signatures -/

section RogueKeyAttack

variable {r : ℕ} [Fact (Nat.Prime r)]
variable {G1 G2 GT : Type*} [AddCommGroup G1] [AddCommGroup G2] [AddCommGroup GT]

/-- **Constructive Rogue-Key Attack**: against arbitrary victim public keys `pk_victims : Fin n → G2`
(with ZERO knowledge of any victim secret keys!), registering `pk_adv = [α]P2 - ∑ pk_victims`
causes the aggregate key `(∑ pk_victims) + pk_adv` to collapse to `[α]P2`, so `σ_forge = [α]M`
verifies as a valid multi-signature on ANY message digest `M : G1`. -/
theorem bls_rogue_key_attack (bg : TypeIIIBilinearGroup G1 G2 GT r) {n : ℕ}
    (pk_victims : Fin n → G2) (M : G1) (α : ZMod r) :
    let pk_adv : G2 := ecMul α bg.P2 - ∑ i : Fin n, pk_victims i
    let pk_agg : G2 := (∑ i : Fin n, pk_victims i) + pk_adv
    let σ_forge : G1 := ecMul α M
    blsVerify bg pk_agg M σ_forge := by
  intro pk_adv pk_agg σ_forge
  unfold blsVerify
  have hagg : pk_agg = ecMul α bg.P2 := by
    dsimp only [pk_agg, pk_adv]; abel
  rw [hagg]
  dsimp only [σ_forge]
  rw [bg.e_ecMul_left, bg.e_ecMul_right]

end RogueKeyAttack

/-! ## 3. BDN Weighted Multi-Signature, PoP Extraction, and No-PoP 2-Fork Delinearization -> co-CDH -/

section BDNMultiSig

variable {r : ℕ} [Fact (Nat.Prime r)]
variable {G1 G2 GT : Type*} [AddCommGroup G1] [AddCommGroup G2] [AddCommGroup GT]

/-- **BDN Weighted Multi-Signature Completeness**:
with aggregate key `pk_agg = ∑ [t_i]pk_i` (`pk_i = [sk_i]P2`) and weighted aggregate
signature `σ_agg = ∑ [t_i]([sk_i]M)`, verification `e(σ_agg, P2) = e(M, pk_agg)` holds. -/
theorem bdn_weighted_completeness (bg : TypeIIIBilinearGroup G1 G2 GT r) {n : ℕ}
    (t sk : Fin n → ZMod r) (M : G1) :
    blsVerify bg
      (∑ i : Fin n, ecMul (t i) (blsPk bg (sk i)))
      M
      (∑ i : Fin n, ecMul (t i) (blsSign (sk i) M)) := by
  unfold blsVerify blsPk blsSign
  rw [bg.e_sum_left, bg.e_sum_right]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [bg.e_ecMul_left, bg.e_ecMul_left, bg.e_ecMul_right, bg.e_ecMul_right]

/-- **Proof-of-Possession (PoP) Extraction**: given a valid BDN multi-signature `σ` under
weighted victim key `[t_v]pk_v` (`t_v ≠ 0`, `r • pk_v = 0`) plus `n` other keys whose secret
keys `sk_other` were extracted via PoP, `σ_v = [t_v⁻¹](σ - ∑ [t_other i]([sk_other i]M))`
is a valid single-signer BLS signature under `pk_v`. -/
theorem bdn_pop_extraction (bg : TypeIIIBilinearGroup G1 G2 GT r) {n : ℕ}
    (pk_v : G2) (hord_v : r • pk_v = 0) (t_v : ZMod r) (htv : t_v ≠ 0)
    (t_other sk_other : Fin n → ZMod r) (M σ : G1)
    (hv : blsVerify bg
      (ecMul t_v pk_v + ∑ i : Fin n, ecMul (t_other i) (blsPk bg (sk_other i))) M σ) :
    let σ_v : G1 := ecMul (t_v⁻¹) (σ - ∑ i : Fin n, ecMul (t_other i) (blsSign (sk_other i) M))
    blsVerify bg pk_v M σ_v := by
  intro σ_v
  unfold blsVerify at hv ⊢
  unfold σ_v
  rw [bg.e_ecMul_left, bg.e_sub_left, hv, bg.e_add_right]
  have hother : bg.e (∑ i : Fin n, ecMul (t_other i) (blsSign (sk_other i) M)) bg.P2 =
      bg.e M (∑ i : Fin n, ecMul (t_other i) (blsPk bg (sk_other i))) :=
    bdn_weighted_completeness bg t_other sk_other M
  rw [hother]
  have hcancel :
      bg.e M (ecMul t_v pk_v) + bg.e M (∑ i : Fin n, ecMul (t_other i) (blsPk bg (sk_other i))) -
      bg.e M (∑ i : Fin n, ecMul (t_other i) (blsPk bg (sk_other i))) =
      bg.e M (ecMul t_v pk_v) := by abel
  rw [hcancel, bg.e_ecMul_right]
  have hord : r • bg.e M pk_v = 0 := bg.ord_e_of_ord_right M hord_v
  rw [← ecMul_mul _ hord, inv_mul_cancel₀ htv, ecMul_one]

/-- **NO-PoP BDN 2-Fork Delinearization Reduction**:
cancels an ARBITRARY unknown rogue aggregate key `R_rogue : G2` (requiring ZERO secret key
and ZERO subgroup assumption on `R_rogue`!) from two accepting BDN transcripts `(t1, σ1)`
and `(t2, σ2)` with distinct victim weights `t1 ≠ t2`, extracting the single-signer signature
`σ_v = [(t1 - t2)⁻¹](σ1 - σ2)` satisfying `blsVerify bg pk_v M σ_v`. -/
theorem bdn_two_fork_delinearize (bg : TypeIIIBilinearGroup G1 G2 GT r)
    (pk_v R_rogue : G2) (hord_v : r • pk_v = 0)
    (M σ1 σ2 : G1) (t1 t2 : ZMod r) (hne : t1 ≠ t2)
    (hv1 : blsVerify bg (ecMul t1 pk_v + R_rogue) M σ1)
    (hv2 : blsVerify bg (ecMul t2 pk_v + R_rogue) M σ2) :
    let σ_v : G1 := ecMul ((t1 - t2)⁻¹) (σ1 - σ2)
    blsVerify bg pk_v M σ_v := by
  intro σ_v
  unfold blsVerify at hv1 hv2 ⊢
  unfold σ_v
  have hord : r • bg.e M pk_v = 0 := bg.ord_e_of_ord_right M hord_v
  have hden : t1 - t2 ≠ 0 := sub_ne_zero.mpr hne
  rw [bg.e_ecMul_left, bg.e_sub_left, hv1, hv2, bg.e_add_right, bg.e_add_right]
  have hcancel :
      (bg.e M (ecMul t1 pk_v) + bg.e M R_rogue) - (bg.e M (ecMul t2 pk_v) + bg.e M R_rogue) =
      bg.e M (ecMul t1 pk_v) - bg.e M (ecMul t2 pk_v) := by abel
  rw [hcancel, bg.e_ecMul_right, bg.e_ecMul_right, ← ecMul_sub _ hord,
    ← ecMul_mul _ hord, inv_mul_cancel₀ hden, ecMul_one]

/-- **End-to-End NO-PoP BDN 2-Fork Delinearization → co-CDH Reduction**:
chains `bdn_two_fork_delinearize` directly into `bls_single_forgery_to_cocdh`, extracting
a valid co-CDH solution `W` with `e(W, P2) = [a * b]PT` despite an arbitrary unknown rogue
key `R_rogue : G2`. -/
theorem bdn_two_fork_to_cocdh (bg : TypeIIIBilinearGroup G1 G2 GT r)
    (a b γ δ t1 t2 : ZMod r) (hγ : γ ≠ 0) (hne : t1 ≠ t2)
    (R_rogue : G2) (σ1 σ2 : G1)
    (hv1 : blsVerify bg (ecMul t1 (ecMul b bg.P2) + R_rogue)
      (ecMul γ (ecMul a bg.P1) + ecMul δ bg.P1) σ1)
    (hv2 : blsVerify bg (ecMul t2 (ecMul b bg.P2) + R_rogue)
      (ecMul γ (ecMul a bg.P1) + ecMul δ bg.P1) σ2) :
    let σ_v : G1 := ecMul ((t1 - t2)⁻¹) (σ1 - σ2)
    let W : G1 := ecMul (γ⁻¹) (σ_v - ecMul δ (ecMul b bg.P1))
    bg.e W bg.P2 = ecMul (a * b) bg.PT := by
  have hord_b : r • ecMul b bg.P2 = 0 := by
    unfold ecMul; rw [← mul_nsmul, mul_comm, mul_nsmul, bg.ordP2, smul_zero]
  have hsingle := bdn_two_fork_delinearize bg (ecMul b bg.P2) R_rogue hord_b
    (ecMul γ (ecMul a bg.P1) + ecMul δ bg.P1) σ1 σ2 t1 t2 hne hv1 hv2
  exact bls_single_forgery_to_cocdh bg a b γ δ hγ (ecMul ((t1 - t2)⁻¹) (σ1 - σ2)) hsingle

end BDNMultiSig

/-! ## 4. BGLS Distinct-Message Aggregate Signatures (Completeness + PoP & No-PoP Extractions) -/

section BGLSAggregate

variable {r : ℕ} [Fact (Nat.Prime r)]
variable {G1 G2 GT : Type*} [AddCommGroup G1] [AddCommGroup G2] [AddCommGroup GT]

/-- BGLS distinct-message aggregate verification: `e(σ_agg, P2) = ∑_i e(M_i, pk_i)`. -/
def bglsVerify (bg : TypeIIIBilinearGroup G1 G2 GT r) {n : ℕ}
    (pks : Fin n → G2) (Ms : Fin n → G1) (σ_agg : G1) : Prop :=
  bg.e σ_agg bg.P2 = ∑ i : Fin n, bg.e (Ms i) (pks i)

/-- **BGLS Distinct-Message Aggregate Completeness**. -/
theorem bgls_completeness (bg : TypeIIIBilinearGroup G1 G2 GT r) {n : ℕ}
    (sk : Fin n → ZMod r) (Ms : Fin n → G1) :
    bglsVerify bg (fun i => blsPk bg (sk i)) Ms (∑ i : Fin n, blsSign (sk i) (Ms i)) := by
  unfold bglsVerify blsPk blsSign
  rw [bg.e_sum_left]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [bg.e_ecMul_left, bg.e_ecMul_right]

/-- **BGLS PoP Single-Signer Extraction**:
given a valid BGLS aggregate signature `σ_agg` combining victim `(pk_v, M_v)` with `n` other
signers `(blsPk bg (sk_other i), M_other i)` whose secrets `sk_other` are known via PoP,
`σ_v = σ_agg - ∑ [sk_other i](M_other i)` verifies as a single-signer signature under `pk_v`. -/
theorem bgls_pop_extraction (bg : TypeIIIBilinearGroup G1 G2 GT r) {n : ℕ}
    (pk_v : G2) (M_v σ_agg : G1)
    (sk_other : Fin n → ZMod r) (M_other : Fin n → G1)
    (hv : bg.e σ_agg bg.P2 = bg.e M_v pk_v + ∑ i : Fin n, bg.e (M_other i) (blsPk bg (sk_other i))) :
    let σ_v : G1 := σ_agg - ∑ i : Fin n, blsSign (sk_other i) (M_other i)
    blsVerify bg pk_v M_v σ_v := by
  intro σ_v
  unfold blsVerify
  unfold σ_v
  rw [bg.e_sub_left, hv]
  have hother : bg.e (∑ i : Fin n, blsSign (sk_other i) (M_other i)) bg.P2 =
      ∑ i : Fin n, bg.e (M_other i) (blsPk bg (sk_other i)) :=
    bgls_completeness bg sk_other M_other
  rw [hother]
  abel

/-- **BGLS No-PoP Co-Image `G1` Single-Signer Extraction**:
without PoP, when each distinct non-victim message digest is ROM-programmed as
`M_other i = [u_i]P1` and each arbitrary non-victim key `pk_other i : G2` has a co-image
`pk_other_G1 i : G1` satisfying `e(pk_other_G1 i, P2) = e(P1, pk_other i)`, the reduction
computes `σ_v = σ_agg - ∑ [u_i](pk_other_G1 i)` and recovers a valid single-signer BLS
signature under `pk_v` with ZERO knowledge of any non-victim secret key! -/
theorem bgls_nopop_coimage_extraction (bg : TypeIIIBilinearGroup G1 G2 GT r) {n : ℕ}
    (pk_v : G2) (M_v σ_agg : G1)
    (pk_other : Fin n → G2) (pk_other_G1 : Fin n → G1) (u_other : Fin n → ZMod r)
    (hcoimg : ∀ i : Fin n, bg.e (pk_other_G1 i) bg.P2 = bg.e bg.P1 (pk_other i))
    (hv : bg.e σ_agg bg.P2 =
      bg.e M_v pk_v + ∑ i : Fin n, bg.e (ecMul (u_other i) bg.P1) (pk_other i)) :
    let σ_v : G1 := σ_agg - ∑ i : Fin n, ecMul (u_other i) (pk_other_G1 i)
    blsVerify bg pk_v M_v σ_v := by
  intro σ_v
  unfold blsVerify
  unfold σ_v
  rw [bg.e_sub_left, hv, bg.e_sum_left]
  have hother : (∑ i : Fin n, bg.e (ecMul (u_other i) (pk_other_G1 i)) bg.P2) =
      ∑ i : Fin n, bg.e (ecMul (u_other i) bg.P1) (pk_other i) := by
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [bg.e_ecMul_left, bg.e_ecMul_left, hcoimg i]
  rw [hother]
  abel

end BGLSAggregate

/-! ## 5. Small-Exponent RLC Batch Verification & Exact Finite-Set Soundness (`|bad| * |S| <= |S|^n`) -/

section RLCBatchVerification

open scoped Classical

variable {r : ℕ} [Fact (Nat.Prime r)]
variable {G1 G2 GT : Type*} [AddCommGroup G1] [AddCommGroup G2] [AddCommGroup GT]

/-- RLC batch verification of `n` BLS signatures `(pk_i, M_i, σ_i)` with weights `w : Fin n → ZMod r`:
`e(∑ [w_i]σ_i, P2) = ∑ e([w_i]M_i, pk_i)`. -/
def rlcBatchVerify (bg : TypeIIIBilinearGroup G1 G2 GT r) {n : ℕ}
    (pks : Fin n → G2) (Ms σs : Fin n → G1) (w : Fin n → ZMod r) : Prop :=
  bg.e (∑ i : Fin n, ecMul (w i) (σs i)) bg.P2 =
    ∑ i : Fin n, bg.e (ecMul (w i) (Ms i)) (pks i)

/-- **RLC Batch Verification Completeness**: if every individual signature verifies, then the
batched verification equation holds for ALL weight vectors `w : Fin n → ZMod r`. -/
theorem rlc_batch_completeness (bg : TypeIIIBilinearGroup G1 G2 GT r) {n : ℕ}
    (pks : Fin n → G2) (Ms σs : Fin n → G1)
    (hvalid : ∀ i : Fin n, blsVerify bg (pks i) (Ms i) (σs i))
    (w : Fin n → ZMod r) :
    rlcBatchVerify bg pks Ms σs w := by
  unfold rlcBatchVerify
  rw [bg.e_sum_left]
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [bg.e_ecMul_left, bg.e_ecMul_left, hvalid i]

/-- **Same-Message 2-Pairing Collapse**: when all `n` signatures are on the SAME message digest
`M_0`, the RLC batch verification RHS collapses to a single pairing
`e(M_0, ∑ [w_i]pk_i)` (requiring only 2 pairings total regardless of `n`). -/
theorem rlc_same_message_two_pairing_collapse (bg : TypeIIIBilinearGroup G1 G2 GT r) {n : ℕ}
    (pks : Fin n → G2) (M_0 : G1) (σs : Fin n → G1) (w : Fin n → ZMod r) :
    rlcBatchVerify bg pks (fun _ => M_0) σs w ↔
      bg.e (∑ i : Fin n, ecMul (w i) (σs i)) bg.P2 =
        bg.e M_0 (∑ i : Fin n, ecMul (w i) (pks i)) := by
  unfold rlcBatchVerify
  rw [bg.e_sum_right]
  have hrhs : (∑ i : Fin n, bg.e (ecMul (w i) M_0) (pks i)) =
      ∑ i : Fin n, bg.e M_0 (ecMul (w i) (pks i)) := by
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [bg.e_ecMul_left, bg.e_ecMul_right]
  rw [hrhs]

/-- **Per-Fiber Uniqueness `≤ 1`**: for any finite weight set `S ⊆ ZMod r`, nonzero error
`δ_k ≠ 0`, and fixed residual sum `rest`, at most one weight `s ∈ S` satisfies `s * δ_k + rest = 0`. -/
theorem rlc_per_fiber_card_le_one (S : Finset (ZMod r)) (δ_k rest : ZMod r) (hδ : δ_k ≠ 0) :
    (S.filter (fun s : ZMod r => s * δ_k + rest = 0)).card ≤ 1 := by
  have hsub : S.filter (fun s : ZMod r => s * δ_k + rest = 0) ⊆ {-rest / δ_k} := by
    intro s hs
    simp only [Finset.mem_filter, Finset.mem_singleton] at hs ⊢
    have h1 : s * δ_k = -rest := by linear_combination hs.2
    rw [← h1, mul_div_cancel_right₀ s hδ]
  exact le_trans (Finset.card_le_card hsub) (by simp)

/-- Product space `S^n` of weight tuples `w : Fin n → ZMod r` with every `w i ∈ S`. -/
def weightCube (n : ℕ) (S : Finset (ZMod r)) : Finset (Fin n → ZMod r) :=
  Fintype.piFinset (fun _ : Fin n => S)

omit [Fact (Nat.Prime r)] in
theorem weightCube_card (n : ℕ) (S : Finset (ZMod r)) :
    (weightCube n S).card = S.card ^ n := by
  unfold weightCube
  rw [Fintype.card_piFinset]
  simp

/-- **Exact Finite-Set Small-Exponent RLC Soundness (`|bad| * |S| ≤ |S|^n`)**:
for ANY nonempty finite weight set `S ⊆ ZMod r` and ANY error vector `δ : Fin n → ZMod r`
with at least one nonzero entry `δ k ≠ 0`, the set of weight tuples `w ∈ S^n` satisfying
`∑ w_i * δ_i = 0` satisfies `|bad| * |S| ≤ |S|^n`. -/
theorem rlc_small_exponent_card_mul_le {n : ℕ} (S : Finset (ZMod r))
    (δ : Fin n → ZMod r) (hbad : ∃ k : Fin n, δ k ≠ 0) :
    ((weightCube n S).filter (fun w : Fin n → ZMod r => ∑ i : Fin n, w i * δ i = 0)).card *
      S.card ≤ S.card ^ n := by
  obtain ⟨k, hk⟩ := hbad
  let bad := (weightCube n S).filter (fun w : Fin n → ZMod r => ∑ i : Fin n, w i * δ i = 0)
  let projTarget : Finset (Fin n → ZMod r) :=
    Fintype.piFinset (fun i : Fin n => if i = k then ({0} : Finset (ZMod r)) else S)
  -- `w ↦ Function.update w k 0` maps `bad` injectively into `projTarget`
  have hmaps : Set.MapsTo (fun w : Fin n → ZMod r => Function.update w k 0) (bad : Set _)
      (projTarget : Set _) := by
    intro w hw
    simp only [Finset.mem_coe, bad, weightCube, projTarget, Finset.mem_filter,
      Fintype.mem_piFinset] at hw ⊢
    intro i
    by_cases hi : i = k
    · subst hi; simp
    · simp [hi, hw.1 i]
  have hinj : Set.InjOn (fun w : Fin n → ZMod r => Function.update w k 0) (bad : Set _) := by
    intro w1 hw1 w2 hw2 heq
    simp only [Finset.mem_coe, bad, Finset.mem_filter] at hw1 hw2
    have hother : ∀ i : Fin n, i ≠ k → w1 i = w2 i := by
      intro i hi
      have := congrFun heq i
      simpa [Function.update, hi] using this
    have hsum_eq : w1 k * δ k + ∑ i ∈ Finset.univ.erase k, w1 i * δ i =
        w2 k * δ k + ∑ i ∈ Finset.univ.erase k, w2 i * δ i := by
      rw [Finset.add_sum_erase Finset.univ (fun i => w1 i * δ i) (Finset.mem_univ k),
          Finset.add_sum_erase Finset.univ (fun i => w2 i * δ i) (Finset.mem_univ k),
          hw1.2, hw2.2]
    have hrest : ∑ i ∈ Finset.univ.erase k, w1 i * δ i =
        ∑ i ∈ Finset.univ.erase k, w2 i * δ i := by
      refine Finset.sum_congr rfl ?_
      intro i hi
      rw [hother i (Finset.ne_of_mem_erase hi)]
    have hwk_mul : w1 k * δ k = w2 k * δ k := by linear_combination hsum_eq - hrest
    have hwk : w1 k = w2 k := mul_right_cancel₀ hk hwk_mul
    funext i
    by_cases hi : i = k
    · subst hi; exact hwk
    · exact hother i hi
  have hle : bad.card ≤ projTarget.card := Finset.card_le_card_of_injOn _ hmaps hinj
  have hproj_mul : projTarget.card * S.card = S.card ^ n := by
    unfold projTarget
    rw [Fintype.card_piFinset]
    have hsplit := Finset.mul_prod_erase (Finset.univ : Finset (Fin n))
      (fun i : Fin n => (if i = k then ({0} : Finset (ZMod r)) else S).card) (Finset.mem_univ k)
    rw [← hsplit]
    have hrest_prod : ∏ i ∈ Finset.univ.erase k,
        (if i = k then ({0} : Finset (ZMod r)) else S).card =
        ∏ _i ∈ Finset.univ.erase k, S.card := by
      refine Finset.prod_congr rfl ?_
      intro i hi
      simp [Finset.ne_of_mem_erase hi]
    rw [hrest_prod]
    simp only [ite_true, Finset.card_singleton, one_mul, Finset.prod_const,
      Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin]
    have hnpos : 1 ≤ n := by have := k.2; omega
    rw [← pow_succ, Nat.sub_add_cancel hnpos]
  calc bad.card * S.card ≤ projTarget.card * S.card := Nat.mul_le_mul_right S.card hle
    _ = S.card ^ n := hproj_mul

/-- **Exact Rational Small-Exponent Soundness Bound (`Pr_{w ∈ S^n}[bad] ≤ 1 / |S|`)**. -/
theorem rlc_small_exponent_prob_le_inv {n : ℕ} (S : Finset (ZMod r)) (hS : S.Nonempty)
    (δ : Fin n → ZMod r) (hbad : ∃ k : Fin n, δ k ≠ 0) :
    (((weightCube n S).filter (fun w : Fin n → ZMod r => ∑ i : Fin n, w i * δ i = 0)).card : ℚ) /
      ((S.card : ℚ) ^ n) ≤ 1 / (S.card : ℚ) := by
  have hSpos : (0 : ℚ) < (S.card : ℚ) := Nat.cast_pos.mpr (Finset.card_pos.mpr hS)
  have hSnpos : (0 : ℚ) < (S.card : ℚ) ^ n := pow_pos hSpos n
  have hmul :
      (((weightCube n S).filter (fun w : Fin n → ZMod r => ∑ i : Fin n, w i * δ i = 0)).card : ℚ) *
        (S.card : ℚ) ≤ 1 * ((S.card : ℚ) ^ n) := by
    rw [one_mul]
    exact_mod_cast rlc_small_exponent_card_mul_le S δ hbad
  exact (div_le_div_iff₀ hSnpos hSpos).mpr hmul

/-- **Pairing-Level Small-Exponent RLC Batch Soundness (`≤ 1 / |S|`)**:
if at least one of the `n` signatures `(pk_i = [x_i]P2, M_i = [m_i]P1, σ_i = [s_i]P1)` is invalid,
then over uniform independent weights `w ∈ S^n`, the batched pairing check accepts with
probability at most `1 / |S|`. -/
theorem rlc_pairing_batch_soundness_le_inv (bg : TypeIIIBilinearGroup G1 G2 GT r) {n : ℕ}
    (S : Finset (ZMod r)) (hS : S.Nonempty) (x m s : Fin n → ZMod r)
    (hbad : ∃ k : Fin n, ¬ blsVerify bg (blsPk bg (x k)) (ecMul (m k) bg.P1) (ecMul (s k) bg.P1)) :
    (((weightCube n S).filter (fun w : Fin n → ZMod r =>
      rlcBatchVerify bg (fun i => blsPk bg (x i)) (fun i => ecMul (m i) bg.P1)
        (fun i => ecMul (s i) bg.P1) w)).card : ℚ) / ((S.card : ℚ) ^ n) ≤
      1 / (S.card : ℚ) := by
  let δ : Fin n → ZMod r := fun i => s i - m i * x i
  have hbad_δ : ∃ k : Fin n, δ k ≠ 0 := by
    obtain ⟨k, hk⟩ := hbad
    refine ⟨k, fun h0 => hk ?_⟩
    unfold blsVerify blsPk
    rw [bg.e_ecMul_left, bg.e_gen, bg.e_ecMul_generators, sub_eq_zero.mp h0]
  have hfilt : (weightCube n S).filter (fun w : Fin n → ZMod r =>
      rlcBatchVerify bg (fun i => blsPk bg (x i)) (fun i => ecMul (m i) bg.P1)
        (fun i => ecMul (s i) bg.P1) w) =
      (weightCube n S).filter (fun w : Fin n → ZMod r => ∑ i : Fin n, w i * δ i = 0) := by
    ext w
    simp only [Finset.mem_filter]
    refine and_congr_right (fun _ => ?_)
    unfold rlcBatchVerify blsPk
    rw [bg.e_sum_left]
    have hlhs : (∑ i : Fin n, bg.e (ecMul (w i) (ecMul (s i) bg.P1)) bg.P2) =
        ecMul (∑ i : Fin n, w i * s i) bg.PT := by
      rw [ecMul_sum bg.PT bg.ordPT]
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [bg.e_ecMul_left, bg.e_ecMul_left, bg.e_gen, ← ecMul_mul bg.PT bg.ordPT]
    have hrhs : (∑ i : Fin n, bg.e (ecMul (w i) (ecMul (m i) bg.P1)) (ecMul (x i) bg.P2)) =
        ecMul (∑ i : Fin n, w i * (m i * x i)) bg.PT := by
      rw [ecMul_sum bg.PT bg.ordPT]
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [bg.e_ecMul_left, bg.e_ecMul_generators, ← ecMul_mul bg.PT bg.ordPT]
    rw [hlhs, hrhs]
    constructor
    · intro heq
      have hsc := bg.ecMul_PT_inj heq
      have hsub : ∑ i : Fin n, w i * δ i =
          (∑ i : Fin n, w i * s i) - (∑ i : Fin n, w i * (m i * x i)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun i _ => by dsimp only [δ]; ring)
      rw [hsub, hsc, sub_self]
    · intro h0
      have hsub : ∑ i : Fin n, w i * δ i =
          (∑ i : Fin n, w i * s i) - (∑ i : Fin n, w i * (m i * x i)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl (fun i _ => by dsimp only [δ]; ring)
      rw [hsub, sub_eq_zero] at h0
      rw [h0]
  rw [hfilt]
  exact rlc_small_exponent_prob_le_inv S hS δ hbad_δ

end RLCBatchVerification

end BLSMultiSigBatchECDLP
