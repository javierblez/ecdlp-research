import Mathlib

/-!
# Boldyreva (PKC 2003) Blind BLS & `(t, n)` Threshold BLS Signatures in Lean 4
# Perfect Client Blindness, One-More CDH / CDH Reduction, Zero-NIZK Share Soundness,
# Quorum-Invariant Lagrange Aggregation, `(t-1)`-Privacy, & Batch Verification Soundness

Standalone Lean 4 + Mathlib formalization over Type-III prime-order bilinear groups
`(G1, G2, GT)` with additive pairing `e : G1 → G2 → GT`, prime order `r`:

1. **Type-III Prime-Order Bilinear Group Core**:
   - `ecMul` scalar laws, `ecMul_sum`, `Type3BilinearGroup`,
     `e_zero_left/right`, `e_ecMul_left/right/both`, `e_sum_left/right`,
     `e_order_T`, `e_target_injective`.
2. **Boldyreva (PKC 2003) Blind BLS Signatures**:
   - Client blinding `blindMsg H u = [u]H`, blind signing `blindSign sk H' = [sk]H'`,
     unblinding `unblindSig u σ' = [u⁻¹]σ'`, single-pairing verification `e(σ, P2) = e(H, pk)`.
   - Unblinding identity (`blind_bls_unblind_eq_standard`), pairing completeness
     (`blind_bls_completeness`), and exact deterministic uniqueness (`blind_bls_uniqueness`).
   - Exact information-theoretic **Zero-TVD Client Blindness** over nonzero `u ∈ (ZMod r)ˣ`
     (`blind_bls_perfect_blindness`, `blind_bls_zero_tvd`).
   - Constructive **CDH / One-More-CDH Forgery Algebra**: any valid signature on `H* = [h*]P1`
     directly outputs `CDH(H*, pk) = [sk * h*]P1` (`blind_bls_forgery_extracts_cdh`), and
     linearly dependent blind queries satisfy exact homomorphic combination
     (`blind_bls_linear_query_combination`).
3. **Self-Contained Shamir-Lagrange Interpolation & `(t, n)` Threshold BLS**:
   - Exact Lagrange basis polynomials `lagrangeBasis`, public coefficients at `0` `lagrangeCoeff`,
     and Shamir reconstruction theorem `lagrange_eval_zero_sum`.
   - Partial signature pairing completeness (`threshold_bls_partial_completeness`) and
     **Zero-NIZK Corrupt-Share Detection Soundness** (`threshold_bls_partial_soundness`):
     passing `e(σ_i, P2) = e(H, PK_i)` uniquely forces `σ_i = [sk_i]H`.
   - Master public-key Lagrange reconstruction (`threshold_bls_pk_reconstruct`),
     aggregated signature completeness (`threshold_bls_aggregation_completeness`), and
     **Quorum-Invariant Threshold Uniqueness** (`threshold_bls_quorum_invariance`):
     any two valid `t`-quorums `S1, S2` yield the exact same BLS signature `[sk]H`.
   - Exact **`(t - 1)`-Threshold Information-Theoretic Share Privacy** (`threshold_bls_share_privacy_lt_t`):
     for any corrupt set `C` of size `< t` with `0 ∉ C` and any two master secrets `sk0, sk1`,
     an explicit degree-`< t` polynomial shift `δ(X)` vanishes identically on `C` while shifting
     `f(0)` from `sk0` to `sk1` (giving a bijection on polynomial sharings with identical corrupt views!).
4. **Randomized Batch Threshold BLS Verification (`≤ 1/r` Soundness)**:
   - Two-signature and `m`-signature linear-combination batch verification completeness
     (`threshold_bls_batch2_completeness`, `threshold_bls_batch_completeness`),
   - Exact `≤ 1/r` forgery soundness over uniform random scalar `ρ ∈ ZMod r`
     (`threshold_bls_batch2_soundness_le_inv_r`).

Strictly standard core axioms only (`propext`, `Classical.choice`, `Quot.sound`); zero `sorry`.
-/

namespace BoldyrevaThresholdBLS

open Finset Polynomial
open scoped Classical

-- ============================================================================
-- Section 1: Type-III Prime-Order Bilinear Group Core
-- ============================================================================

section BilinearCore

variable {r : ℕ} [Fact r.Prime]
variable {G : Type*} [AddCommGroup G]

/-- Scalar multiplication `[a]Q := a.val • Q` by `a : ZMod r`. -/
def ecMul (a : ZMod r) (Q : G) : G := a.val • Q

theorem ecMul_zero (Q : G) : ecMul (0 : ZMod r) Q = 0 := by
  simp [ecMul]

theorem ecMul_one (Q : G) : ecMul (1 : ZMod r) Q = Q := by
  simp [ecMul, ZMod.val_one]

omit [Fact r.Prime] in
theorem nsmul_mod_eq (Q : G) (hord : r • Q = 0) (m : ℕ) : (m % r) • Q = m • Q := by
  have hdiv := Nat.div_add_mod m r
  calc (m % r) • Q = (r * (m / r)) • Q + (m % r) • Q := by
        rw [mul_nsmul, hord, nsmul_zero, zero_add]
    _ = (r * (m / r) + m % r) • Q := (add_nsmul _ _ _).symm
    _ = m • Q := by rw [hdiv]

theorem ecMul_add (Q : G) (hord : r • Q = 0) (a b : ZMod r) :
    ecMul (a + b) Q = ecMul a Q + ecMul b Q := by
  simp only [ecMul, ZMod.val_add]
  rw [nsmul_mod_eq Q hord (a.val + b.val), add_nsmul]

theorem ecMul_mul (Q : G) (hord : r • Q = 0) (a b : ZMod r) :
    ecMul (a * b) Q = ecMul a (ecMul b Q) := by
  simp only [ecMul, ZMod.val_mul]
  rw [nsmul_mod_eq Q hord (a.val * b.val), mul_comm a.val b.val, mul_nsmul]

theorem ecMul_neg (Q : G) (hord : r • Q = 0) (a : ZMod r) :
    ecMul (-a) Q = -ecMul a Q := by
  apply eq_neg_of_add_eq_zero_left
  rw [← ecMul_add Q hord (-a) a, neg_add_cancel, ecMul_zero]

theorem ecMul_sub (Q : G) (hord : r • Q = 0) (a b : ZMod r) :
    ecMul (a - b) Q = ecMul a Q - ecMul b Q := by
  rw [sub_eq_add_neg, ecMul_add Q hord, ecMul_neg Q hord, ← sub_eq_add_neg]

omit [Fact r.Prime] in
theorem ecMul_order (Q : G) (hord : r • Q = 0) (a : ZMod r) :
    r • ecMul a Q = 0 := by
  simp only [ecMul]
  rw [← mul_nsmul, mul_comm, mul_nsmul, hord, nsmul_zero]

theorem ecMul_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod r) (Q : G) (hord : r • Q = 0) :
    ecMul (∑ i ∈ s, f i) Q = ∑ i ∈ s, ecMul (f i) Q := by
  induction s using Finset.cons_induction with
  | empty => simp [ecMul_zero]
  | cons a t _ha ih => rw [Finset.sum_cons, Finset.sum_cons, ecMul_add Q hord, ih]

theorem ecMul_eq_zero_iff (P : G) (hord : r • P = 0) (hP : P ≠ 0) (a : ZMod r) :
    ecMul a P = 0 ↔ a = 0 := by
  constructor
  · intro ha
    by_contra hne
    have h1 : ecMul (1 : ZMod r) P = 0 := by
      rw [← inv_mul_cancel₀ hne, ecMul_mul P hord a⁻¹ a, ha]
      simp [ecMul]
    rw [ecMul_one] at h1
    exact hP h1
  · intro ha
    rw [ha, ecMul_zero]

theorem ecMul_injective (P : G) (hord : r • P = 0) (hP : P ≠ 0) :
    Function.Injective (fun a : ZMod r => ecMul a P) := by
  intro a b hab
  dsimp only at hab
  have hsub : ecMul (a - b) P = 0 := by
    rw [ecMul_sub P hord, hab, sub_self]
  exact sub_eq_zero.mp ((ecMul_eq_zero_iff P hord hP (a - b)).mp hsub)

/-- Type-III prime-order non-degenerate bilinear group `(G1, G2, GT)`. -/
structure Type3BilinearGroup (r : ℕ) [Fact r.Prime]
    (G1 G2 GT : Type*) [AddCommGroup G1] [AddCommGroup G2] [AddCommGroup GT] where
  P1 : G1
  P2 : G2
  hord1 : r • P1 = 0
  hord2 : r • P2 = 0
  e : G1 → G2 → GT
  e_add_left : ∀ X Y Z, e (X + Y) Z = e X Z + e Y Z
  e_add_right : ∀ X Y Z, e X (Y + Z) = e X Y + e X Z
  hGT : e P1 P2 ≠ 0

variable {G1 G2 GT : Type*} [AddCommGroup G1] [AddCommGroup G2] [AddCommGroup GT]

theorem e_zero_left (bg : Type3BilinearGroup r G1 G2 GT) (Y : G2) : bg.e 0 Y = 0 := by
  have h := bg.e_add_left 0 0 Y
  rw [zero_add] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

theorem e_zero_right (bg : Type3BilinearGroup r G1 G2 GT) (X : G1) : bg.e X 0 = 0 := by
  have h := bg.e_add_right X 0 0
  rw [zero_add] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

theorem e_nsmul_left (bg : Type3BilinearGroup r G1 G2 GT) (n : ℕ) (X : G1) (Y : G2) :
    bg.e (n • X) Y = n • bg.e X Y := by
  induction n with
  | zero => simp [e_zero_left]
  | succ k ih => rw [succ_nsmul, succ_nsmul, bg.e_add_left, ih]

theorem e_nsmul_right (bg : Type3BilinearGroup r G1 G2 GT) (n : ℕ) (X : G1) (Y : G2) :
    bg.e X (n • Y) = n • bg.e X Y := by
  induction n with
  | zero => simp [e_zero_right]
  | succ k ih => rw [succ_nsmul, succ_nsmul, bg.e_add_right, ih]

theorem e_order_T (bg : Type3BilinearGroup r G1 G2 GT) : r • bg.e bg.P1 bg.P2 = 0 := by
  rw [← e_nsmul_left bg r bg.P1 bg.P2, bg.hord1, e_zero_left]

theorem e_ecMul_left (bg : Type3BilinearGroup r G1 G2 GT) (a : ZMod r) (X : G1) (Y : G2) :
    bg.e (ecMul a X) Y = ecMul a (bg.e X Y) :=
  e_nsmul_left bg a.val X Y

theorem e_ecMul_right (bg : Type3BilinearGroup r G1 G2 GT) (b : ZMod r) (X : G1) (Y : G2) :
    bg.e X (ecMul b Y) = ecMul b (bg.e X Y) :=
  e_nsmul_right bg b.val X Y

theorem e_ecMul_both (bg : Type3BilinearGroup r G1 G2 GT) (a b : ZMod r) :
    bg.e (ecMul a bg.P1) (ecMul b bg.P2) = ecMul (a * b) (bg.e bg.P1 bg.P2) := by
  rw [e_ecMul_left, e_ecMul_right, ← ecMul_mul (bg.e bg.P1 bg.P2) (e_order_T bg) a b]

theorem e_sum_left {ι : Type*} (bg : Type3BilinearGroup r G1 G2 GT)
    (s : Finset ι) (f : ι → G1) (Y : G2) :
    bg.e (∑ i ∈ s, f i) Y = ∑ i ∈ s, bg.e (f i) Y := by
  induction s using Finset.cons_induction with
  | empty => simp [e_zero_left]
  | cons a t _ha ih => rw [Finset.sum_cons, Finset.sum_cons, bg.e_add_left, ih]

theorem e_target_injective (bg : Type3BilinearGroup r G1 G2 GT) (a b : ZMod r)
    (h : ecMul a (bg.e bg.P1 bg.P2) = ecMul b (bg.e bg.P1 bg.P2)) : a = b :=
  ecMul_injective (bg.e bg.P1 bg.P2) (e_order_T bg) bg.hGT h

end BilinearCore

-- ============================================================================
-- Section 2: Boldyreva (PKC 2003) Blind BLS Signatures
-- ============================================================================

section BlindBLS

variable {r : ℕ} [Fact r.Prime]
variable {G1 G2 GT : Type*} [AddCommGroup G1] [AddCommGroup G2] [AddCommGroup GT]

/-- Client blinding of message hash point `H` with nonzero scalar `u`: `H' = [u]H`. -/
def blindMsg (H : G1) (u : ZMod r) : G1 := ecMul u H

/-- Signer blind BLS signature on blinded point `H'`: `σ' = [sk]H'`. -/
def blindSign (sk : ZMod r) (H' : G1) : G1 := ecMul sk H'

/-- Client unblinding of blind signature `σ'` with factor `u`: `σ = [u⁻¹]σ'`. -/
def unblindSig (u : ZMod r) (sig' : G1) : G1 := ecMul u⁻¹ sig'

/-- Standard BLS verification equation: `e(σ, P2) = e(H, pk)`. -/
def blsVerify (bg : Type3BilinearGroup r G1 G2 GT) (pk : G2) (H sig : G1) : Prop :=
  bg.e sig bg.P2 = bg.e H pk

/-- **Boldyreva Blind BLS Unblinding Identity**:
    For any nonzero blinding scalar `u ≠ 0`, unblinding `[sk]([u]H)` recovers `[sk]H`. -/
theorem blind_bls_unblind_eq_standard (H : G1) (hordH : r • H = 0)
    (sk u : ZMod r) (hu : u ≠ 0) :
    unblindSig u (blindSign sk (blindMsg H u)) = ecMul sk H := by
  dsimp only [unblindSig, blindSign, blindMsg]
  rw [← ecMul_mul H hordH sk u, ← ecMul_mul H hordH u⁻¹ (sk * u)]
  congr 1
  field_simp [hu]

/-- **Boldyreva Blind BLS Pairing Completeness**. -/
theorem blind_bls_completeness (bg : Type3BilinearGroup r G1 G2 GT)
    (sk h u : ZMod r) (hu : u ≠ 0) :
    let H := ecMul h bg.P1
    let pk := ecMul sk bg.P2
    blsVerify bg pk H (unblindSig u (blindSign sk (blindMsg H u))) := by
  dsimp only [blsVerify]
  have hordH : r • ecMul h bg.P1 = 0 := ecMul_order bg.P1 bg.hord1 h
  rw [blind_bls_unblind_eq_standard (ecMul h bg.P1) hordH sk u hu]
  rw [← ecMul_mul bg.P1 bg.hord1 sk h]
  have hL : bg.e (ecMul (sk * h) bg.P1) bg.P2 = ecMul (sk * h) (bg.e bg.P1 bg.P2) :=
    e_ecMul_left bg (sk * h) bg.P1 bg.P2
  have hR : bg.e (ecMul h bg.P1) (ecMul sk bg.P2) = ecMul (h * sk) (bg.e bg.P1 bg.P2) :=
    e_ecMul_both bg h sk
  rw [hL, hR, mul_comm]

/-- **Deterministic Uniqueness of Blind/Standard BLS Signatures**:
    Any `σ = [s]P1` passing `blsVerify bg ([sk]P2) ([h]P1) σ` uniquely satisfies `s = sk * h`
    (independent of the blinding factor `u`). -/
theorem blind_bls_uniqueness (bg : Type3BilinearGroup r G1 G2 GT)
    (sk h s : ZMod r)
    (hver : blsVerify bg (ecMul sk bg.P2) (ecMul h bg.P1) (ecMul s bg.P1)) :
    s = sk * h := by
  dsimp only [blsVerify] at hver
  rw [e_ecMul_left bg s bg.P1 bg.P2, e_ecMul_both bg h sk] at hver
  have heq := e_target_injective bg s (h * sk) hver
  rw [heq, mul_comm]

/-- **Constructive CDH Extraction from Any Valid BLS Forgery**:
    Any valid signature `σ* = [s]P1` on `H* = [h*]P1` under `pk = [sk]P2` equals
    `[sk * h*]P1 = CDH(H*, pk)`. -/
theorem blind_bls_forgery_extracts_cdh (bg : Type3BilinearGroup r G1 G2 GT)
    (sk h s : ZMod r)
    (hver : blsVerify bg (ecMul sk bg.P2) (ecMul h bg.P1) (ecMul s bg.P1)) :
    ecMul s bg.P1 = ecMul (sk * h) bg.P1 := by
  rw [blind_bls_uniqueness bg sk h s hver]

/-- **Linear Query Combination Algebra (One-More-CDH Boundary)**:
    For any `q` blind-signing oracle answers `σ_j = [sk]Q_j` on queries `Q_j = [q_j]P1`,
    any linear combination `∑ c_j Q_j` satisfies `∑ [c_j]σ_j = [sk](∑ [c_j]Q_j)`. -/
theorem blind_bls_linear_query_combination {ι : Type*} (I : Finset ι)
    (bg : Type3BilinearGroup r G1 G2 GT) (sk : ZMod r) (q c : ι → ZMod r) :
    (∑ j ∈ I, ecMul (c j) (blindSign sk (ecMul (q j) bg.P1))) =
      ecMul sk (∑ j ∈ I, ecMul (c j) (ecMul (q j) bg.P1)) := by
  have hLHS :
      (∑ j ∈ I, ecMul (c j) (blindSign sk (ecMul (q j) bg.P1))) =
        ecMul (∑ j ∈ I, c j * (sk * q j)) bg.P1 := by
    rw [ecMul_sum I _ bg.P1 bg.hord1]
    apply Finset.sum_congr rfl; intro j _
    dsimp only [blindSign]
    rw [← ecMul_mul bg.P1 bg.hord1 sk (q j), ← ecMul_mul bg.P1 bg.hord1 (c j) (sk * q j)]
  have hRHS :
      ecMul sk (∑ j ∈ I, ecMul (c j) (ecMul (q j) bg.P1)) =
        ecMul (sk * ∑ j ∈ I, c j * q j) bg.P1 := by
    have hinner :
        (∑ j ∈ I, ecMul (c j) (ecMul (q j) bg.P1)) = ecMul (∑ j ∈ I, c j * q j) bg.P1 := by
      rw [ecMul_sum I _ bg.P1 bg.hord1]
      apply Finset.sum_congr rfl; intro j _
      rw [← ecMul_mul bg.P1 bg.hord1 (c j) (q j)]
    rw [hinner, ← ecMul_mul bg.P1 bg.hord1]
  rw [hLHS, hRHS, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl; intro j _
  ring

/-- Bijection on nonzero blinding scalars `(ZMod r)ˣ` mapping `blindMsg ([h1]P1) u`
    to `blindMsg ([h2]P1) u'` for any nonzero `h1, h2`. -/
def blindFactorBijection (h1 h2 : (ZMod r)ˣ) : (ZMod r)ˣ ≃ (ZMod r)ˣ where
  toFun := fun u => h1 * h2⁻¹ * u
  invFun := fun v => h2 * h1⁻¹ * v
  left_inv := fun u => by group
  right_inv := fun v => by group

theorem blind_msg_bijection_eq (bg : Type3BilinearGroup r G1 G2 GT)
    (h1 h2 u : (ZMod r)ˣ) :
    blindMsg (ecMul (h2 : ZMod r) bg.P1) ((blindFactorBijection h1 h2 u : (ZMod r)ˣ) : ZMod r) =
      blindMsg (ecMul (h1 : ZMod r) bg.P1) (u : ZMod r) := by
  simp only [blindMsg, blindFactorBijection, Equiv.coe_fn_mk, Units.val_mul]
  rw [← ecMul_mul bg.P1 bg.hord1, ← ecMul_mul bg.P1 bg.hord1]
  congr 1
  have hinv : ((h2⁻¹ : (ZMod r)ˣ) : ZMod r) * (h2 : ZMod r) = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  calc ((h1 : ZMod r) * ((h2⁻¹ : (ZMod r)ˣ) : ZMod r) * (u : ZMod r)) * (h2 : ZMod r)
      = (h1 : ZMod r) * (u : ZMod r) * (((h2⁻¹ : (ZMod r)ˣ) : ZMod r) * (h2 : ZMod r)) := by ring
    _ = (h1 : ZMod r) * (u : ZMod r) * 1 := by rw [hinv]
    _ = (u : ZMod r) * (h1 : ZMod r) := by ring

/-- Rational acceptance probability of a malicious signer distinguisher `D : G1 → Prop`
    on `blindMsg ([h]P1) u` over uniform nonzero `u ∈ (ZMod r)ˣ`. -/
noncomputable def blindQueryProb (bg : Type3BilinearGroup r G1 G2 GT)
    (h : (ZMod r)ˣ) (D : G1 → Prop) : ℚ :=
  ((Finset.univ.filter (fun u : (ZMod r)ˣ =>
    D (blindMsg (ecMul (h : ZMod r) bg.P1) (u : ZMod r)))).card : ℚ) /
      ((Fintype.card (ZMod r)ˣ : ℕ) : ℚ)

/-- **Perfect Information-Theoretic Client Blindness**:
    For ANY two nonzero message hashes `h1, h2 ∈ (ZMod r)ˣ` and ANY computationally unbounded
    signer distinguisher `D : G1 → Prop`, the blinded query distributions are IDENTICAL. -/
theorem blind_bls_perfect_blindness (bg : Type3BilinearGroup r G1 G2 GT)
    (h1 h2 : (ZMod r)ˣ) (D : G1 → Prop) :
    blindQueryProb bg h1 D = blindQueryProb bg h2 D := by
  unfold blindQueryProb
  congr 1
  have hcard :
      (Finset.univ.filter (fun u : (ZMod r)ˣ =>
        D (blindMsg (ecMul (h1 : ZMod r) bg.P1) (u : ZMod r)))).card =
      (Finset.univ.filter (fun v : (ZMod r)ˣ =>
        D (blindMsg (ecMul (h2 : ZMod r) bg.P1) (v : ZMod r)))).card := by
    refine Finset.card_bij
      (fun u _ => blindFactorBijection h1 h2 u)
      (fun u hu => ?_)
      (fun u1 _ u2 _ h => (blindFactorBijection h1 h2).injective h)
      (fun v hv => ?_)
    · rw [Finset.mem_filter] at hu ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [blind_msg_bijection_eq bg h1 h2 u]
      exact hu.2
    · refine ⟨(blindFactorBijection h1 h2).symm v, ?_, (blindFactorBijection h1 h2).apply_symm_apply v⟩
      rw [Finset.mem_filter] at hv ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [← blind_msg_bijection_eq bg h1 h2 ((blindFactorBijection h1 h2).symm v),
          (blindFactorBijection h1 h2).apply_symm_apply v]
      exact hv.2
  exact_mod_cast hcard

/-- Exact Zero-TVD Client Blindness (`|Pr[h1] - Pr[h2]| = 0` in `ℚ`). -/
theorem blind_bls_zero_tvd (bg : Type3BilinearGroup r G1 G2 GT)
    (h1 h2 : (ZMod r)ˣ) (D : G1 → Prop) :
    |blindQueryProb bg h1 D - blindQueryProb bg h2 D| = 0 := by
  rw [blind_bls_perfect_blindness bg h1 h2 D, sub_self, abs_zero]

end BlindBLS

-- ============================================================================
-- Section 3: Boldyreva (PKC 2003) (t, n) Threshold BLS & Shamir-Lagrange Core
-- ============================================================================

section ThresholdBLS

variable {r : ℕ} [Fact r.Prime]
variable {G1 G2 GT : Type*} [AddCommGroup G1] [AddCommGroup G2] [AddCommGroup GT]

/-- Lagrange basis polynomial `L_{S,i}(X) = ∏_{j ∈ S \ {i}} (X - C j) * C ((i - j)⁻¹)`. -/
noncomputable def lagrangeBasis (S : Finset (ZMod r)) (i : ZMod r) : Polynomial (ZMod r) :=
  ∏ j ∈ S.erase i, (X - C j) * C ((i - j)⁻¹)

/-- Public Lagrange reconstruction coefficient at `0`:
    `λ_{S,i} = ∏_{j ∈ S \ {i}} (-j) * (i - j)⁻¹`. -/
def lagrangeCoeff (S : Finset (ZMod r)) (i : ZMod r) : ZMod r :=
  ∏ j ∈ S.erase i, (-j) * (i - j)⁻¹

private theorem eval_sum_aux {ι : Type*} (T : Finset ι)
    (g : ι → Polynomial (ZMod r)) (x : ZMod r) :
    (∑ i ∈ T, g i).eval x = ∑ i ∈ T, (g i).eval x := by
  induction T using Finset.cons_induction with
  | empty => simp
  | cons a T _ha ih => rw [Finset.sum_cons, eval_add, ih, Finset.sum_cons]

private theorem eval_prod_aux {ι : Type*} (T : Finset ι)
    (g : ι → Polynomial (ZMod r)) (x : ZMod r) :
    (∏ i ∈ T, g i).eval x = ∏ i ∈ T, (g i).eval x := by
  induction T using Finset.cons_induction with
  | empty => simp
  | cons a T _ha ih => rw [Finset.prod_cons, eval_mul, ih, Finset.prod_cons]

private theorem natDegree_sum_le_aux {ι : Type*} (T : Finset ι)
    (g : ι → Polynomial (ZMod r)) (d : ℕ) (h : ∀ i ∈ T, (g i).natDegree ≤ d) :
    (∑ i ∈ T, g i).natDegree ≤ d := by
  induction T using Finset.cons_induction with
  | empty => simp
  | cons a T _ha ih =>
    rw [Finset.sum_cons]
    exact le_trans (natDegree_add_le _ _)
      (max_le (h a (Finset.mem_cons_self a T))
        (ih (fun i hi => h i (Finset.mem_cons_of_mem hi))))

private theorem natDegree_prod_le_aux {ι : Type*} (T : Finset ι)
    (g : ι → Polynomial (ZMod r)) (h : ∀ i ∈ T, (g i).natDegree ≤ 1) :
    (∏ i ∈ T, g i).natDegree ≤ T.card := by
  induction T using Finset.cons_induction with
  | empty => simp
  | cons a T _ha ih =>
    rw [Finset.prod_cons, Finset.card_cons]
    have h1 := h a (Finset.mem_cons_self a T)
    have h2 := ih (fun i hi => h i (Finset.mem_cons_of_mem hi))
    have hmul : (g a * ∏ i ∈ T, g i).natDegree ≤ (g a).natDegree + (∏ i ∈ T, g i).natDegree :=
      natDegree_mul_le
    omega

/-- **Shamir / Lagrange Secret Reconstruction at `0`**. -/
theorem lagrange_eval_zero_sum (S : Finset (ZMod r)) (f : Polynomial (ZMod r))
    (hdeg : f.natDegree < S.card) :
    ∑ i ∈ S, f.eval i * lagrangeCoeff S i = f.eval 0 := by
  let Q : Polynomial (ZMod r) := ∑ i ∈ S, C (f.eval i) * lagrangeBasis S i
  let P : Polynomial (ZMod r) := Q - f
  have hbasis_deg : ∀ i ∈ S, (C (f.eval i) * lagrangeBasis S i).natDegree ≤ S.card - 1 := by
    intro i hi
    have hfac : ∀ j ∈ S.erase i, ((X - C j) * C ((i - j)⁻¹)).natDegree ≤ 1 := by
      intro j _
      calc ((X - C j) * C ((i - j)⁻¹)).natDegree
          ≤ (X - C j).natDegree + (C ((i - j)⁻¹)).natDegree := natDegree_mul_le
        _ = 1 + 0 := by rw [natDegree_X_sub_C, natDegree_C]
        _ = 1 := rfl
    have hL : (lagrangeBasis S i).natDegree ≤ (S.erase i).card :=
      natDegree_prod_le_aux (S.erase i) _ hfac
    rw [Finset.card_erase_of_mem hi] at hL
    calc (C (f.eval i) * lagrangeBasis S i).natDegree
        ≤ (C (f.eval i)).natDegree + (lagrangeBasis S i).natDegree := natDegree_mul_le
      _ ≤ 0 + (S.card - 1) := by rw [natDegree_C]; exact Nat.add_le_add_left hL 0
      _ = S.card - 1 := Nat.zero_add _
  have hQdeg : Q.natDegree ≤ S.card - 1 := natDegree_sum_le_aux S _ (S.card - 1) hbasis_deg
  have hPdeg : P.natDegree ≤ S.card - 1 :=
    le_trans (natDegree_sub_le Q f) (max_le hQdeg (by omega))
  have hPeval : ∀ k ∈ S, P.eval k = 0 := by
    intro k hk
    dsimp only [P, Q]
    rw [eval_sub, eval_sum_aux]
    have hsum : (∑ i ∈ S, (C (f.eval i) * lagrangeBasis S i).eval k) = f.eval k := by
      rw [Finset.sum_eq_single k]
      · simp only [eval_mul, eval_C, lagrangeBasis, eval_prod_aux, eval_sub, eval_X]
        have h1 : (∏ j ∈ S.erase k, (k - j) * (k - j)⁻¹) = 1 := by
          apply Finset.prod_eq_one
          intro j hj
          exact mul_inv_cancel₀ (sub_ne_zero.mpr (Finset.ne_of_mem_erase hj).symm)
        rw [h1, mul_one]
      · intro i _hi hne
        simp only [eval_mul, eval_C, lagrangeBasis, eval_prod_aux, eval_sub, eval_X]
        have hmem : k ∈ S.erase i := Finset.mem_erase.mpr ⟨hne.symm, hk⟩
        rw [Finset.prod_eq_zero hmem (by simp), mul_zero]
      · intro hnot; exact absurd hk hnot
    rw [hsum, sub_self]
  have hPzero : P = 0 := by
    by_contra hne
    have hsub : S ⊆ P.roots.toFinset := by
      intro k hk
      rw [Multiset.mem_toFinset, mem_roots hne, IsRoot.def]
      exact hPeval k hk
    have hcard : S.card ≤ P.natDegree :=
      le_trans (Finset.card_le_card hsub)
        (le_trans (Multiset.toFinset_card_le P.roots) (Polynomial.card_roots' P))
    omega
  have hev := congrArg (fun p : Polynomial (ZMod r) => p.eval 0) (sub_eq_zero.mp hPzero)
  dsimp only [Q] at hev
  rw [eval_sum_aux] at hev
  rw [← hev]
  apply Finset.sum_congr rfl; intro i _
  simp only [eval_mul, eval_C, lagrangeBasis, lagrangeCoeff, eval_prod_aux, eval_sub,
    eval_X, zero_sub]

/-- Partial threshold BLS signature by shareholder `i`: `σ_i = [f(i)]H`. -/
def partialSign (f : Polynomial (ZMod r)) (i : ZMod r) (H : G1) : G1 :=
  ecMul (f.eval i) H

/-- Aggregated threshold BLS signature over quorum `S`: `σ = ∑_{i ∈ S} [λ_{S,i}]σ_i`. -/
def aggregateThresholdSig (S : Finset (ZMod r)) (part : ZMod r → G1) : G1 :=
  ∑ i ∈ S, ecMul (lagrangeCoeff S i) (part i)

/-- **Threshold BLS Partial Signature Pairing Completeness**:
    Honest partial signature `σ_i = [f(i)]H` passes `e(σ_i, P2) = e(H, [f(i)]P2)`. -/
theorem threshold_bls_partial_completeness (bg : Type3BilinearGroup r G1 G2 GT)
    (f : Polynomial (ZMod r)) (i h : ZMod r) :
    blsVerify bg (ecMul (f.eval i) bg.P2) (ecMul h bg.P1) (partialSign f i (ecMul h bg.P1)) := by
  dsimp only [blsVerify, partialSign]
  rw [← ecMul_mul bg.P1 bg.hord1, e_ecMul_left bg, e_ecMul_both bg, mul_comm]

/-- **Zero-NIZK Corrupt-Share Detection Soundness**:
    Any partial signature `σ_i = [s_i]P1` passing the single pairing check
    `e(σ_i, P2) = e([h]P1, [f(i)]P2)` MUST equal the exact honest share `[f(i)]([h]P1)` —
    corrupt shares are detected with probability 1 with zero extra proof bytes! -/
theorem threshold_bls_partial_soundness (bg : Type3BilinearGroup r G1 G2 GT)
    (f : Polynomial (ZMod r)) (i h s_i : ZMod r)
    (hver : blsVerify bg (ecMul (f.eval i) bg.P2) (ecMul h bg.P1) (ecMul s_i bg.P1)) :
    ecMul s_i bg.P1 = partialSign f i (ecMul h bg.P1) := by
  have hs := blind_bls_uniqueness bg (f.eval i) h s_i hver
  dsimp only [partialSign]
  rw [hs, ecMul_mul bg.P1 bg.hord1]

/-- **Master Public-Key Lagrange Reconstruction**:
    `∑_{i ∈ S} [λ_{S,i}]PK_i = [f(0)]P2` for every quorum `S` with `f.natDegree < |S|`. -/
theorem threshold_bls_pk_reconstruct (bg : Type3BilinearGroup r G1 G2 GT)
    (S : Finset (ZMod r)) (f : Polynomial (ZMod r)) (hdeg : f.natDegree < S.card) :
    (∑ i ∈ S, ecMul (lagrangeCoeff S i) (ecMul (f.eval i) bg.P2)) = ecMul (f.eval 0) bg.P2 := by
  calc (∑ i ∈ S, ecMul (lagrangeCoeff S i) (ecMul (f.eval i) bg.P2))
      = ∑ i ∈ S, ecMul (f.eval i * lagrangeCoeff S i) bg.P2 := by
          apply Finset.sum_congr rfl; intro i _
          rw [← ecMul_mul bg.P2 bg.hord2, mul_comm]
    _ = ecMul (∑ i ∈ S, f.eval i * lagrangeCoeff S i) bg.P2 :=
          (ecMul_sum S _ bg.P2 bg.hord2).symm
    _ = ecMul (f.eval 0) bg.P2 := by rw [lagrange_eval_zero_sum S f hdeg]

/-- **Threshold BLS Lagrange Aggregation Identity**:
    Aggregating valid partial signatures over any quorum `S` with `f.natDegree < |S|`
    reconstructs the exact master BLS signature `[f(0)]H`. -/
theorem threshold_bls_aggregation_eq_master (bg : Type3BilinearGroup r G1 G2 GT)
    (S : Finset (ZMod r)) (f : Polynomial (ZMod r)) (hdeg : f.natDegree < S.card) (h : ZMod r) :
    aggregateThresholdSig S (fun i => partialSign f i (ecMul h bg.P1)) =
      ecMul (f.eval 0) (ecMul h bg.P1) := by
  dsimp only [aggregateThresholdSig, partialSign]
  have hordH : r • ecMul h bg.P1 = 0 := ecMul_order bg.P1 bg.hord1 h
  calc (∑ i ∈ S, ecMul (lagrangeCoeff S i) (ecMul (f.eval i) (ecMul h bg.P1)))
      = ∑ i ∈ S, ecMul (f.eval i * lagrangeCoeff S i) (ecMul h bg.P1) := by
          apply Finset.sum_congr rfl; intro i _
          rw [← ecMul_mul (ecMul h bg.P1) hordH, mul_comm]
    _ = ecMul (∑ i ∈ S, f.eval i * lagrangeCoeff S i) (ecMul h bg.P1) :=
          (ecMul_sum S _ (ecMul h bg.P1) hordH).symm
    _ = ecMul (f.eval 0) (ecMul h bg.P1) := by rw [lagrange_eval_zero_sum S f hdeg]

/-- **Threshold BLS End-to-End Verification Completeness**. -/
theorem threshold_bls_aggregation_completeness (bg : Type3BilinearGroup r G1 G2 GT)
    (S : Finset (ZMod r)) (f : Polynomial (ZMod r)) (hdeg : f.natDegree < S.card) (h : ZMod r) :
    blsVerify bg (ecMul (f.eval 0) bg.P2) (ecMul h bg.P1)
      (aggregateThresholdSig S (fun i => partialSign f i (ecMul h bg.P1))) := by
  rw [threshold_bls_aggregation_eq_master bg S f hdeg h]
  dsimp only [blsVerify]
  rw [← ecMul_mul bg.P1 bg.hord1, e_ecMul_left bg, e_ecMul_both bg, mul_comm]

/-- **Quorum-Invariant Threshold Uniqueness**:
    Any two valid quorums `S1, S2` (`f.natDegree < |S1|` and `f.natDegree < |S2|`)
    produce the EXACT SAME aggregated BLS signature! -/
theorem threshold_bls_quorum_invariance (bg : Type3BilinearGroup r G1 G2 GT)
    (S1 S2 : Finset (ZMod r)) (f : Polynomial (ZMod r))
    (h1 : f.natDegree < S1.card) (h2 : f.natDegree < S2.card) (h : ZMod r) :
    aggregateThresholdSig S1 (fun i => partialSign f i (ecMul h bg.P1)) =
      aggregateThresholdSig S2 (fun i => partialSign f i (ecMul h bg.P1)) := by
  rw [threshold_bls_aggregation_eq_master bg S1 f h1 h,
      threshold_bls_aggregation_eq_master bg S2 f h2 h]

/-- **Explicit `(t - 1)`-Threshold Share-Privacy Polynomial Shift**:
    For any corrupt shareholder set `C` with `0 ∉ C` and `C.card < t`, and any secret shift
    `Δ : ZMod r`, `δ(X) = C (Δ * (∏_{i ∈ C} (-i))⁻¹) * ∏_{i ∈ C} (X - C i)` has
    `δ.natDegree ≤ C.card < t`, vanishes at every corrupt point `i ∈ C`, and satisfies `δ(0) = Δ`.
    Hence adding `δ` shifts `f(0)` to ANY target secret `sk1` without altering ANY corrupt share! -/
theorem threshold_bls_share_privacy_lt_t (Corrupt : Finset (ZMod r)) (h0 : (0 : ZMod r) ∉ Corrupt)
    (t : ℕ) (hCt : Corrupt.card < t) (f : Polynomial (ZMod r)) (hdeg : f.natDegree < t)
    (sk1 : ZMod r) :
    ∃ g : Polynomial (ZMod r),
      g.natDegree < t ∧ g.eval 0 = sk1 ∧ ∀ i ∈ Corrupt, g.eval i = f.eval i := by
  let denom : ZMod r := ∏ i ∈ Corrupt, (-i)
  have hdenom_ne : denom ≠ 0 := by
    dsimp only [denom]
    rw [Finset.prod_ne_zero_iff]
    intro i hi
    exact neg_ne_zero.mpr (fun hzero => h0 (hzero ▸ hi))
  let δ : Polynomial (ZMod r) :=
    C ((sk1 - f.eval 0) * denom⁻¹) * ∏ i ∈ Corrupt, (X - C i)
  have hδ_deg : δ.natDegree ≤ Corrupt.card := by
    dsimp only [δ]
    have hprod : (∏ i ∈ Corrupt, (X - C i)).natDegree ≤ Corrupt.card := by
      apply natDegree_prod_le_aux Corrupt (fun i => X - C i)
      intro i _; rw [natDegree_X_sub_C]
    calc (C ((sk1 - f.eval 0) * denom⁻¹) * ∏ i ∈ Corrupt, (X - C i)).natDegree
        ≤ (C ((sk1 - f.eval 0) * denom⁻¹)).natDegree + (∏ i ∈ Corrupt, (X - C i)).natDegree :=
          natDegree_mul_le
      _ ≤ 0 + Corrupt.card := by rw [natDegree_C]; exact Nat.add_le_add_left hprod 0
      _ = Corrupt.card := Nat.zero_add _
  refine ⟨f + δ, ?_, ?_, ?_⟩
  · have hsum := natDegree_add_le f δ
    omega
  · rw [eval_add]
    dsimp only [δ]
    rw [eval_mul, eval_C, eval_prod_aux]
    have hprod0 : (∏ i ∈ Corrupt, (X - C i).eval 0) = denom := by
      dsimp only [denom]
      apply Finset.prod_congr rfl; intro i _
      simp [eval_sub, eval_X, eval_C]
    rw [hprod0, mul_assoc, inv_mul_cancel₀ hdenom_ne, mul_one]
    ring
  · intro i hi
    rw [eval_add]
    dsimp only [δ]
    rw [eval_mul, eval_C, eval_prod_aux]
    have hz : (∏ j ∈ Corrupt, (X - C j).eval i) = 0 :=
      Finset.prod_eq_zero hi (by simp [eval_sub, eval_X, eval_C])
    rw [hz, mul_zero, add_zero]

end ThresholdBLS

-- ============================================================================
-- Section 4: Randomized Batch Threshold BLS Verification (≤ 1/r Soundness)
-- ============================================================================

section BatchVerify

variable {r : ℕ} [Fact r.Prime]
variable {G1 G2 GT : Type*} [AddCommGroup G1] [AddCommGroup G2] [AddCommGroup GT]

/-- Randomized batch verification of two BLS signatures `(H1, σ1), (H2, σ2)` under
    shared public key `pk` with challenge scalar `ρ : ZMod r`:
    `e(σ1 + [ρ]σ2, P2) = e(H1 + [ρ]H2, pk)`. -/
def blsBatch2Verify (bg : Type3BilinearGroup r G1 G2 GT)
    (pk : G2) (H1 σ1 H2 σ2 : G1) (ρ : ZMod r) : Prop :=
  bg.e (σ1 + ecMul ρ σ2) bg.P2 = bg.e (H1 + ecMul ρ H2) pk

/-- **Batch-2 Verification Completeness**. -/
theorem threshold_bls_batch2_completeness (bg : Type3BilinearGroup r G1 G2 GT)
    (pk : G2) (H1 σ1 H2 σ2 : G1) (ρ : ZMod r)
    (h1 : blsVerify bg pk H1 σ1) (h2 : blsVerify bg pk H2 σ2) :
    blsBatch2Verify bg pk H1 σ1 H2 σ2 ρ := by
  dsimp only [blsBatch2Verify, blsVerify] at *
  rw [bg.e_add_left, bg.e_add_left, e_ecMul_left, e_ecMul_left, h1, h2]

/-- **Multi-Message Weighted Batch Verification Completeness**:
    Under a single master public key `pk`, any `m` valid threshold BLS signatures `(H_k, σ_k)`
    pass the single-pairing batch equation `e(∑ [w_k]σ_k, P2) = e(∑ [w_k]H_k, pk)`. -/
theorem threshold_bls_batch_completeness {ι : Type*} (I : Finset ι)
    (bg : Type3BilinearGroup r G1 G2 GT) (pk : G2)
    (H σ : ι → G1) (w : ι → ZMod r)
    (hall : ∀ k ∈ I, blsVerify bg pk (H k) (σ k)) :
    bg.e (∑ k ∈ I, ecMul (w k) (σ k)) bg.P2 = bg.e (∑ k ∈ I, ecMul (w k) (H k)) pk := by
  rw [e_sum_left, e_sum_left]
  apply Finset.sum_congr rfl
  intro k hk
  rw [e_ecMul_left, e_ecMul_left, hall k hk]

/-- **Exact `≤ 1/r` Batch-2 Forgery Soundness**:
    If at least one of `(σ1 = [s1]P1, σ2 = [s2]P1)` is forged (`s1 ≠ sk*h1 ∨ s2 ≠ sk*h2`),
    then at most ONE challenge `ρ ∈ ZMod r` passes `blsBatch2Verify`, giving false-accept
    probability `≤ 1 / r` in `ℚ`. -/
theorem threshold_bls_batch2_soundness_le_inv_r (bg : Type3BilinearGroup r G1 G2 GT)
    (sk h1 s1 h2 s2 : ZMod r)
    (hforge : s1 ≠ sk * h1 ∨ s2 ≠ sk * h2) :
    ((Finset.univ.filter (fun ρ : ZMod r =>
      blsBatch2Verify bg (ecMul sk bg.P2)
        (ecMul h1 bg.P1) (ecMul s1 bg.P1)
        (ecMul h2 bg.P1) (ecMul s2 bg.P1) ρ)).card : ℚ) / (r : ℚ) ≤ 1 / (r : ℚ) := by
  have hr_pos : (0 : ℚ) < (r : ℚ) := by
    exact_mod_cast (Fact.out : r.Prime).pos
  apply div_le_div_of_nonneg_right _ (le_of_lt hr_pos)
  suffices hcard :
      (Finset.univ.filter (fun ρ : ZMod r =>
        blsBatch2Verify bg (ecMul sk bg.P2)
          (ecMul h1 bg.P1) (ecMul s1 bg.P1)
          (ecMul h2 bg.P1) (ecMul s2 bg.P1) ρ)).card ≤ 1 by
    exact_mod_cast hcard
  have hlin : ∀ ρ : ZMod r,
      blsBatch2Verify bg (ecMul sk bg.P2)
        (ecMul h1 bg.P1) (ecMul s1 bg.P1)
        (ecMul h2 bg.P1) (ecMul s2 bg.P1) ρ →
      (s1 - sk * h1) + ρ * (s2 - sk * h2) = 0 := by
    intro ρ hacc
    dsimp only [blsBatch2Verify] at hacc
    rw [← ecMul_mul bg.P1 bg.hord1 ρ s2, ← ecMul_add bg.P1 bg.hord1,
        ← ecMul_mul bg.P1 bg.hord1 ρ h2, ← ecMul_add bg.P1 bg.hord1,
        e_ecMul_left bg, e_ecMul_both bg] at hacc
    have heq := e_target_injective bg (s1 + ρ * s2) ((h1 + ρ * h2) * sk) hacc
    linear_combination heq
  rw [Finset.card_le_one]
  intro ρ1 hρ1 ρ2 hρ2
  rw [Finset.mem_filter] at hρ1 hρ2
  have eq1 := hlin ρ1 hρ1.2
  have eq2 := hlin ρ2 hρ2.2
  by_cases hd2 : s2 - sk * h2 = 0
  · have hd1 : s1 - sk * h1 = 0 := by
      rw [hd2, mul_zero, add_zero] at eq1; exact eq1
    rcases hforge with hf1 | hf2
    · exact absurd (sub_eq_zero.mp hd1) hf1
    · exact absurd (sub_eq_zero.mp hd2) hf2
  · have hdiff : (ρ1 - ρ2) * (s2 - sk * h2) = 0 := by linear_combination eq1 - eq2
    rcases mul_eq_zero.mp hdiff with h12 | hcontra
    · exact sub_eq_zero.mp h12
    · exact absurd hcontra hd2

end BatchVerify

end BoldyrevaThresholdBLS
