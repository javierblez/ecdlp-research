import Mathlib

/-!
# BBS+ Anonymous Credentials & Selective-Disclosure Zero-Knowledge Signatures
# Multi-Message Completeness, q-SDH Forgery Algebra, Blind Issuance, & Zero-TVD Unlinkability

Standalone Lean 4 + Mathlib formalization over any Type-III prime-order bilinear pairing group
`e : G1 → G2 → GT` (`r • P1 = 0`, `r • P2 = 0`, `r • PT = 0`, `PT ≠ 0`, `e P1 P2 = PT`, prime `r`):

1. **Type-III Prime-Order Bilinear Group Core**: `ZMod r` scalar multiplication `ecMul`,
   algebraic laws, injectivity, and bilinear pairing laws (`e_ecMul_generators`, `e_sum_left`).
2. **Multi-Message BBS+ Signatures & Blind Issuance**:
   - Multi-message commitment `B(s, m) = P1 + [s]H0 + ∑ i : Fin L, [m i](H i)`,
   - Pairing verification completeness `e(A, W + [e]P2) = e(B(s, m), P2)` (`bbs_plus_completeness`),
   - Exact non-degeneracy signature uniqueness (`bbs_plus_signature_uniqueness`),
   - Blind multi-attribute issuance completeness (`bbs_plus_blind_issuance_completeness`).
3. **Exact `q`-SDH Forgery Reduction Algebra**:
   - Polynomial division remainder `f(X) = q_poly(X) * (X + C e*) + C c` with `c = f(-e*) ≠ 0`
     whenever `e*` is fresh (`∀ j : Fin q, e* ≠ e_j`) (`bbs_plus_qsdh_poly_decomposition`),
   - Constructive `q`-SDH point extraction recovering `[(x + e*)⁻¹]P1` (`bbs_plus_qsdh_point_extraction`),
   - Collision secret-key extraction when `x + e* = 0` (`bbs_plus_zero_denom_key_extract`).
4. **Selective-Disclosure Randomized Proof (`(A', A_bar)`) & Zero-TVD Presentation Unlinkability**:
   - Randomized pairing relation `e(A', W) = e(A_bar, P2)` & linear witness relation
     `A_bar + [e]A' = [r1]B(s, m)` (`bbs_plus_randomized_pairing_relation`),
   - Selective-disclosure soundness: any valid `(A', A_bar)` with `r1 ≠ 0` yields a valid
     unblinded BBS+ signature `A = [r1⁻¹]A'` (`bbs_plus_selective_disclosure_soundness`),
   - Exact zero-TVD presentation unlinkability across ANY two nonzero signatures `A₀, A₁` over
     uniform nonzero randomizers `r1 ∈ ZMod r \ {0}` (`bbs_plus_presentation_zero_tvd_unlinkability`).

Strictly standard axioms only (`propext`, `Classical.choice`, `Quot.sound`); zero `sorry`.
-/

namespace BBSPlusCredentials

open Finset Polynomial

-- ============================================================================
-- Section 1: Type-III Prime-Order Bilinear Pairing Group Core
-- ============================================================================

section BilinearGroupCore

variable {r : ℕ} [Fact r.Prime]
variable {G G1 G2 GT : Type*} [AddCommGroup G] [AddCommGroup G1] [AddCommGroup G2] [AddCommGroup GT]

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

omit [Fact r.Prime] in
theorem ecMul_ord_of_ord (Q : G) (hord : r • Q = 0) (a : ZMod r) :
    r • ecMul a Q = 0 := by
  simp only [ecMul]
  rw [← mul_nsmul, mul_comm, mul_nsmul, hord, nsmul_zero]

/-- Type-III prime-order non-degenerate bilinear pairing group `e : G1 → G2 → GT`. -/
structure BilinearGroup (G1 G2 GT : Type*) [AddCommGroup G1] [AddCommGroup G2] [AddCommGroup GT]
    (r : ℕ) where
  P1 : G1
  P2 : G2
  PT : GT
  e : G1 → G2 → GT
  ordP1 : r • P1 = 0
  ordP2 : r • P2 = 0
  ordPT : r • PT = 0
  hPT : PT ≠ 0
  e_P1_P2 : e P1 P2 = PT
  e_add_left : ∀ X Y Z, e (X + Y) Z = e X Z + e Y Z
  e_add_right : ∀ X Y Z, e X (Y + Z) = e X Y + e X Z

omit [Fact r.Prime] in
theorem BilinearGroup.e_zero_left (bg : BilinearGroup G1 G2 GT r) (Y : G2) :
    bg.e 0 Y = 0 := by
  have h := bg.e_add_left 0 0 Y
  rw [zero_add] at h
  exact add_right_cancel (by rw [zero_add]; exact h.symm)

omit [Fact r.Prime] in
theorem BilinearGroup.e_zero_right (bg : BilinearGroup G1 G2 GT r) (X : G1) :
    bg.e X 0 = 0 := by
  have h := bg.e_add_right X 0 0
  rw [zero_add] at h
  exact add_right_cancel (by rw [zero_add]; exact h.symm)

omit [Fact r.Prime] in
theorem BilinearGroup.e_nsmul_left (bg : BilinearGroup G1 G2 GT r) (n : ℕ) (X : G1) (Y : G2) :
    bg.e (n • X) Y = n • bg.e X Y := by
  induction n with
  | zero => simp [bg.e_zero_left]
  | succ k ih => rw [succ_nsmul, bg.e_add_left, ih, succ_nsmul]

omit [Fact r.Prime] in
theorem BilinearGroup.e_nsmul_right (bg : BilinearGroup G1 G2 GT r) (n : ℕ) (X : G1) (Y : G2) :
    bg.e X (n • Y) = n • bg.e X Y := by
  induction n with
  | zero => simp [bg.e_zero_right]
  | succ k ih => rw [succ_nsmul, bg.e_add_right, ih, succ_nsmul]

omit [Fact r.Prime] in
theorem BilinearGroup.e_ecMul_left (bg : BilinearGroup G1 G2 GT r) (a : ZMod r) (X : G1) (Y : G2) :
    bg.e (ecMul a X) Y = ecMul a (bg.e X Y) :=
  bg.e_nsmul_left a.val X Y

omit [Fact r.Prime] in
theorem BilinearGroup.e_ecMul_right (bg : BilinearGroup G1 G2 GT r) (a : ZMod r) (X : G1) (Y : G2) :
    bg.e X (ecMul a Y) = ecMul a (bg.e X Y) :=
  bg.e_nsmul_right a.val X Y

theorem BilinearGroup.e_ecMul_generators (bg : BilinearGroup G1 G2 GT r) (a b : ZMod r) :
    bg.e (ecMul a bg.P1) (ecMul b bg.P2) = ecMul (a * b) bg.PT := by
  rw [bg.e_ecMul_left, bg.e_ecMul_right, bg.e_P1_P2, ← ecMul_mul bg.PT bg.ordPT]

end BilinearGroupCore

-- ============================================================================
-- Section 2: Multi-Message BBS+ Signatures, Uniqueness, & Blind Issuance
-- ============================================================================

section BBSPlusCore

variable {r : ℕ} [Fact r.Prime]
variable {G1 G2 GT : Type*} [AddCommGroup G1] [AddCommGroup G2] [AddCommGroup GT]

/-- Multi-message BBS+ Pedersen commitment `B(s, m) = P1 + [s]H0 + ∑ i : Fin L, [m i](H i)`. -/
def bbsCommit {L : ℕ} (P1 H0 : G1) (H : Fin L → G1) (s : ZMod r) (m : Fin L → ZMod r) : G1 :=
  P1 + ecMul s H0 + ∑ i : Fin L, ecMul (m i) (H i)

/-- BBS+ pairing verification equation: `e(A, W + [e]P2) = e(B, P2)`. -/
def bbsVerify (bg : BilinearGroup G1 G2 GT r) (W : G2) (B A : G1) (e_sc : ZMod r) : Prop :=
  bg.e A (W + ecMul e_sc bg.P2) = bg.e B bg.P2

omit [Fact r.Prime] in
/-- Helper: `r • B = 0` for any `bbsCommit` formed from `r`-torsion generators. -/
theorem bbsCommit_ord {L : ℕ} (P1 H0 : G1) (H : Fin L → G1)
    (hP1 : r • P1 = 0) (hH0 : r • H0 = 0) (hH : ∀ i : Fin L, r • H i = 0)
    (s : ZMod r) (m : Fin L → ZMod r) :
    r • bbsCommit P1 H0 H s m = 0 := by
  unfold bbsCommit
  rw [smul_add, smul_add, hP1, ecMul_ord_of_ord H0 hH0 s, zero_add, zero_add]
  have hsum : ∀ (T : Finset (Fin L)), r • (∑ i ∈ T, ecMul (m i) (H i)) = 0 := by
    intro T
    induction T using Finset.cons_induction with
    | empty => simp
    | cons a T _ha ih =>
      rw [Finset.sum_cons, smul_add, ecMul_ord_of_ord (H a) (hH a) (m a), ih, zero_add]
  exact hsum Finset.univ

/-- **Multi-Message BBS+ Signature Verification Completeness**:
    For ANY issuer secret `x`, blinding `s`, challenge `e` (`x + e ≠ 0`), and `L` attributes `m`,
    `A = [(x + e)⁻¹] B(s, m)` passes `bbsVerify bg ([x]P2) B(s, m) A e` identically! -/
theorem bbs_plus_completeness {L : ℕ} (bg : BilinearGroup G1 G2 GT r)
    (H0 : G1) (H : Fin L → G1) (hH0 : r • H0 = 0) (hH : ∀ i : Fin L, r • H i = 0)
    (x e_sc s : ZMod r) (hne : x + e_sc ≠ 0) (m : Fin L → ZMod r) :
    let B := bbsCommit bg.P1 H0 H s m
    let A := ecMul (x + e_sc)⁻¹ B
    bbsVerify bg (ecMul x bg.P2) B A e_sc := by
  intro B A
  unfold bbsVerify
  dsimp only [A]
  have hordB : r • B = 0 := bbsCommit_ord bg.P1 H0 H bg.ordP1 hH0 hH s m
  have hordE : r • bg.e B bg.P2 = 0 := by
    rw [← bg.e_nsmul_left r B bg.P2, hordB, bg.e_zero_left]
  rw [← ecMul_add bg.P2 bg.ordP2, bg.e_ecMul_left, bg.e_ecMul_right,
      ← ecMul_mul (bg.e B bg.P2) hordE, inv_mul_cancel₀ hne, ecMul_one]

/-- **BBS+ Non-Degeneracy Signature Uniqueness**:
    For `B = [b]P1` and `x + e ≠ 0`, ANY valid signature point `A = [a]P1` satisfying
    `bbsVerify bg ([x]P2) B A e` is FORCED by pairing non-degeneracy to satisfy `a = b * (x + e)⁻¹`! -/
theorem bbs_plus_signature_uniqueness (bg : BilinearGroup G1 G2 GT r)
    (x e_sc b a : ZMod r) (hne : x + e_sc ≠ 0)
    (hv : bbsVerify bg (ecMul x bg.P2) (ecMul b bg.P1) (ecMul a bg.P1) e_sc) :
    a = b * (x + e_sc)⁻¹ := by
  unfold bbsVerify at hv
  rw [← ecMul_add bg.P2 bg.ordP2, bg.e_ecMul_generators, bg.e_ecMul_left, bg.e_P1_P2] at hv
  have hmul : a * (x + e_sc) = b := ecMul_injective bg.PT bg.ordPT bg.hPT hv
  calc a = a * ((x + e_sc) * (x + e_sc)⁻¹) := by rw [mul_inv_cancel₀ hne, mul_one]
    _ = (a * (x + e_sc)) * (x + e_sc)⁻¹ := by ring
    _ = b * (x + e_sc)⁻¹ := by rw [hmul]

/-- **Blind Multi-Attribute BBS+ Issuance Completeness**:
    User commits `C_user = [s_u]H0 + ∑_{i ∈ hid} [m i]H_i`; issuer blindly signs
    `B_iss = P1 + C_user + [s_i]H0 + ∑_{i ∉ hid} [m i]H_i` with `A = [(x + e)⁻¹]B_iss`.
    Unblinding `s = s_u + s_i` yields a valid full BBS+ signature `(A, e, s)` on ALL `L` attributes! -/
theorem bbs_plus_blind_issuance_completeness {L : ℕ} (bg : BilinearGroup G1 G2 GT r)
    (H0 : G1) (H : Fin L → G1) (hH0 : r • H0 = 0) (hH : ∀ i : Fin L, r • H i = 0)
    (hid : Finset (Fin L)) (x e_sc s_u s_i : ZMod r) (hne : x + e_sc ≠ 0)
    (m : Fin L → ZMod r) :
    let C_user := ecMul s_u H0 + ∑ i ∈ hid, ecMul (m i) (H i)
    let B_iss := bg.P1 + C_user + ecMul s_i H0 + ∑ i ∈ Finset.univ \ hid, ecMul (m i) (H i)
    let A := ecMul (x + e_sc)⁻¹ B_iss
    B_iss = bbsCommit bg.P1 H0 H (s_u + s_i) m ∧
    bbsVerify bg (ecMul x bg.P2) (bbsCommit bg.P1 H0 H (s_u + s_i) m) A e_sc := by
  intro C_user B_iss A
  have hpart :
      (∑ i ∈ hid, ecMul (m i) (H i)) + (∑ i ∈ Finset.univ \ hid, ecMul (m i) (H i)) =
      ∑ i : Fin L, ecMul (m i) (H i) := by
    have hdisj : Disjoint hid (Finset.univ \ hid) := disjoint_sdiff_self_right
    have hunion : hid ∪ (Finset.univ \ hid) = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ hid)
    rw [← Finset.sum_union hdisj, hunion]
  have hBeq : B_iss = bbsCommit bg.P1 H0 H (s_u + s_i) m := by
    dsimp only [B_iss, C_user, bbsCommit]
    rw [ecMul_add H0 hH0 s_u s_i, ← hpart]
    abel
  refine ⟨hBeq, ?_⟩
  dsimp only [A]
  rw [hBeq]
  exact bbs_plus_completeness bg H0 H hH0 hH x e_sc (s_u + s_i) hne m

end BBSPlusCore

-- ============================================================================
-- Section 3: Exact q-SDH Forgery Reduction Algebra
-- ============================================================================

section QSDHReduction

variable {r : ℕ} [Fact r.Prime]
variable {G1 G2 GT : Type*} [AddCommGroup G1] [AddCommGroup G2] [AddCommGroup GT]

/-- Query polynomial `f(X) = ∏ j : Fin q, (X + C (e_j))` in `(ZMod r)[X]`. -/
noncomputable def queryPoly {q : ℕ} (e_q : Fin q → ZMod r) : Polynomial (ZMod r) :=
  ∏ j : Fin q, (X + C (e_q j))

private theorem eval_finset_prod_qsdh {ι : Type*} (T : Finset ι)
    (g : ι → Polynomial (ZMod r)) (x : ZMod r) :
    (∏ i ∈ T, g i).eval x = ∏ i ∈ T, (g i).eval x := by
  induction T using Finset.cons_induction with
  | empty => simp
  | cons a T _ha ih => rw [Finset.prod_cons, eval_mul, ih, Finset.prod_cons]

/-- **Exact `q`-SDH Polynomial Division Decomposition**:
    For ANY fresh forgery scalar `e*` (`∀ j : Fin q, e* ≠ e_q j`), the query polynomial
    `f(X) = ∏ j, (X + C (e_q j))` decomposes as `f(X) = q_poly(X) * (X + C e*) + C c`
    with NONZERO remainder `c = f(-e*) ≠ 0`! -/
theorem bbs_plus_qsdh_poly_decomposition {q : ℕ} (e_q : Fin q → ZMod r) (e_star : ZMod r)
    (hfresh : ∀ j : Fin q, e_star ≠ e_q j) :
    ∃ (q_poly : Polynomial (ZMod r)) (c : ZMod r),
      c ≠ 0 ∧ queryPoly e_q = q_poly * (X + C e_star) + C c := by
  let f := queryPoly e_q
  let c : ZMod r := f.eval (-e_star)
  have hc_ne : c ≠ 0 := by
    dsimp only [c, f, queryPoly]
    rw [eval_finset_prod_qsdh]
    refine Finset.prod_ne_zero_iff.mpr (fun j _ => ?_)
    simp only [eval_add, eval_X, eval_C]
    intro h0
    apply hfresh j
    linear_combination -h0
  have hdvd : (X - C (-e_star)) ∣ (f - C c) := by
    rw [dvd_iff_isRoot, IsRoot.def, eval_sub, eval_C, sub_self]
  rcases hdvd with ⟨q_poly, hq⟩
  have hlin : X - C (-e_star) = X + C e_star := by
    rw [map_neg, sub_neg_eq_add]
  refine ⟨q_poly, c, hc_ne, ?_⟩
  have hf : f = (X + C e_star) * q_poly + C c := by
    rw [← hlin]
    linear_combination hq
  change f = q_poly * (X + C e_star) + C c
  rw [hf, mul_comm]

/-- **Constructive `q`-SDH Point Extraction**:
    From `f(X) = q_poly(X) * (X + C e*) + C c` (`c ≠ 0`) and `x + e* ≠ 0`, combining
    `A_f = [f(x) * (x + e*)⁻¹]P1` with `[q_poly(x)]P1` constructively extracts the EXACT
    `q`-SDH solution **`[(x + e*)⁻¹]P1`**! -/
theorem bbs_plus_qsdh_point_extraction (P1 : G1) (hordP1 : r • P1 = 0)
    (f q_poly : Polynomial (ZMod r)) (x e_star c : ZMod r)
    (hc : c ≠ 0) (hx : x + e_star ≠ 0)
    (hdecomp : f = q_poly * (X + C e_star) + C c) :
    ecMul c⁻¹ (ecMul (f.eval x * (x + e_star)⁻¹) P1 - ecMul (q_poly.eval x) P1) =
    ecMul (x + e_star)⁻¹ P1 := by
  have hev : f.eval x = q_poly.eval x * (x + e_star) + c := by
    have := congrArg (fun p : Polynomial (ZMod r) => p.eval x) hdecomp
    simpa [eval_add, eval_mul, eval_X, eval_C] using this
  rw [← ecMul_sub P1 hordP1, ← ecMul_mul P1 hordP1]
  congr 1
  rw [hev]
  field_simp [hc, hx]
  ring

/-- **Zero-Denominator Secret-Key Extraction**:
    If a forger hits `x + e* = 0`, then `-e* = x` immediately recovers the issuer's secret key `x`. -/
theorem bbs_plus_zero_denom_key_extract (P2 : G2) (x e_star : ZMod r)
    (h0 : x + e_star = 0) :
    -e_star = x ∧ ecMul (-e_star) P2 = ecMul x P2 := by
  have hx : -e_star = x := by linear_combination -h0
  exact ⟨hx, by rw [hx]⟩

end QSDHReduction

-- ============================================================================
-- Section 4: Selective-Disclosure Proof & Zero-TVD Presentation Unlinkability
-- ============================================================================

section SelectiveDisclosureAndUnlinkability

variable {r : ℕ} [Fact r.Prime]
variable {G1 G2 GT : Type*} [AddCommGroup G1] [AddCommGroup G2] [AddCommGroup GT]

omit [Fact r.Prime] in
/-- **Selective-Disclosure Randomized Proof Completeness (CDL16)**:
    Randomizing ANY valid BBS+ signature `(A, e)` on commitment `B`
    with scalar `r1 : ZMod r` into `A' = [r1]A` and `A_bar = [r1]B - [e]A'` satisfies:
    1. Verifier's pairing check `e(A', W) = e(A_bar, P2)` (independent of `A` and `e`!), AND
    2. Linear witness relation `A_bar + [e]A' = [r1]B`! -/
theorem bbs_plus_randomized_pairing_relation (bg : BilinearGroup G1 G2 GT r)
    (W : G2) (B A : G1)
    (e_sc r1 : ZMod r) (hv : bbsVerify bg W B A e_sc) :
    let A' := ecMul r1 A
    let A_bar := ecMul r1 B - ecMul e_sc A'
    bg.e A' W = bg.e A_bar bg.P2 ∧ A_bar + ecMul e_sc A' = ecMul r1 B := by
  intro A' A_bar
  have hlin : A_bar + ecMul e_sc A' = ecMul r1 B := sub_add_cancel _ _
  refine ⟨?_, hlin⟩
  have hpair_lin : bg.e A_bar bg.P2 + bg.e (ecMul e_sc A') bg.P2 = bg.e (ecMul r1 B) bg.P2 := by
    rw [← bg.e_add_left, hlin]
  have hpair_v : bg.e A' W + bg.e A' (ecMul e_sc bg.P2) = bg.e (ecMul r1 B) bg.P2 := by
    dsimp only [A']
    rw [← bg.e_add_right, bg.e_ecMul_left, bg.e_ecMul_left]
    unfold bbsVerify at hv
    rw [hv]
  have he_comm : bg.e (ecMul e_sc A') bg.P2 = bg.e A' (ecMul e_sc bg.P2) := by
    rw [bg.e_ecMul_left, bg.e_ecMul_right]
  rw [he_comm] at hpair_lin
  exact add_right_cancel (hpair_v.trans hpair_lin.symm)

/-- **Selective-Disclosure Soundness**:
    Given ANY randomized presentation `(A', A_bar)` (`r • A' = 0`, `r • B = 0`) passing
    `e(A', W) = e(A_bar, P2)` and extracted witness `(e_sc, r1)` (`r1 ≠ 0`) satisfying
    `A_bar + [e_sc]A' = [r1]B`, the unblinded point `A := [r1⁻¹]A'` is a VALID BBS+ signature
    satisfying `bbsVerify bg W B A e_sc`! -/
theorem bbs_plus_selective_disclosure_soundness (bg : BilinearGroup G1 G2 GT r)
    (W : G2) (B A' A_bar : G1) (hordB : r • B = 0) (hordA' : r • A' = 0)
    (e_sc r1 : ZMod r) (hr1 : r1 ≠ 0)
    (hpair : bg.e A' W = bg.e A_bar bg.P2)
    (hlin : A_bar + ecMul e_sc A' = ecMul r1 B) :
    bbsVerify bg W B (ecMul r1⁻¹ A') e_sc := by
  unfold bbsVerify
  have hordEA' : r • bg.e A' bg.P2 = 0 := by
    rw [← bg.e_nsmul_left r A' bg.P2, hordA', bg.e_zero_left]
  have hordEB : r • bg.e B bg.P2 = 0 := by
    rw [← bg.e_nsmul_left r B bg.P2, hordB, bg.e_zero_left]
  have hsum : bg.e A' (W + ecMul e_sc bg.P2) = ecMul r1 (bg.e B bg.P2) := by
    rw [bg.e_add_right, hpair, bg.e_ecMul_right, ← bg.e_ecMul_left, ← bg.e_add_left,
        hlin, bg.e_ecMul_left]
  rw [bg.e_ecMul_left, hsum, ← ecMul_mul (bg.e B bg.P2) hordEB, inv_mul_cancel₀ hr1, ecMul_one]

/-- **Exact Zero-TVD Presentation Unlinkability**:
    Given ANY two nonzero BBS+ signatures `A₀ = [a₀]P1` (`a₀ ≠ 0`) and `A₁ = [a₁]P1` (`a₁ ≠ 0`)
    under the same issuer key `x`, over uniform nonzero randomizers `r1 ∈ ZMod r \ {0}`, the
    randomized presentation pair `(A', A_bar) = ([r1]A, [r1*x]A)` has EXACT statistical distance `0`
    for ANY distinguisher `D : G1 × G1 → Bool`! -/
theorem bbs_plus_presentation_zero_tvd_unlinkability (P1 : G1) (hordP1 : r • P1 = 0)
    (x a₀ a₁ : ZMod r) (ha₀ : a₀ ≠ 0) (ha₁ : a₁ ≠ 0)
    (D : G1 × G1 → Bool) :
    let NZ : Finset (ZMod r) := Finset.univ.filter (fun u : ZMod r => u ≠ 0)
    |(((NZ.filter (fun r1 =>
          D (ecMul r1 (ecMul a₀ P1), ecMul (r1 * x) (ecMul a₀ P1)) = true)).card : ℚ) /
        (NZ.card : ℚ)) -
     (((NZ.filter (fun r1 =>
          D (ecMul r1 (ecMul a₁ P1), ecMul (r1 * x) (ecMul a₁ P1)) = true)).card : ℚ) /
        (NZ.card : ℚ))| = 0 := by
  intro NZ
  let scale : ZMod r := a₀ * a₁⁻¹
  have hscale_ne : scale ≠ 0 := mul_ne_zero ha₀ (inv_ne_zero ha₁)
  have hcard :
      (NZ.filter (fun r1 => D (ecMul r1 (ecMul a₀ P1), ecMul (r1 * x) (ecMul a₀ P1)) = true)).card =
      (NZ.filter (fun r1 => D (ecMul r1 (ecMul a₁ P1), ecMul (r1 * x) (ecMul a₁ P1)) = true)).card := by
    refine Finset.card_bij (fun r1 _ => r1 * scale) ?_ ?_ ?_
    · intro r1 hr1
      simp only [NZ, Finset.mem_filter, Finset.mem_univ, true_and] at hr1 ⊢
      refine ⟨mul_ne_zero hr1.1 hscale_ne, ?_⟩
      have h1 : ecMul (r1 * scale) (ecMul a₁ P1) = ecMul r1 (ecMul a₀ P1) := by
        rw [← ecMul_mul P1 hordP1, ← ecMul_mul P1 hordP1]
        congr 1; dsimp only [scale]; field_simp [ha₁]
      have h2 : ecMul (r1 * scale * x) (ecMul a₁ P1) = ecMul (r1 * x) (ecMul a₀ P1) := by
        rw [← ecMul_mul P1 hordP1, ← ecMul_mul P1 hordP1]
        congr 1; dsimp only [scale]; field_simp [ha₁]
      rw [h1, h2]; exact hr1.2
    · intro u _ v _ heq
      exact mul_right_cancel₀ hscale_ne heq
    · intro r1' hr1'
      simp only [NZ, Finset.mem_filter, Finset.mem_univ, true_and] at hr1'
      refine ⟨r1' * scale⁻¹, ?_, by rw [mul_assoc, inv_mul_cancel₀ hscale_ne, mul_one]⟩
      simp only [NZ, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨mul_ne_zero hr1'.1 (inv_ne_zero hscale_ne), ?_⟩
      have h1 : ecMul (r1' * scale⁻¹) (ecMul a₀ P1) = ecMul r1' (ecMul a₁ P1) := by
        rw [← ecMul_mul P1 hordP1, ← ecMul_mul P1 hordP1]
        congr 1; dsimp only [scale]; field_simp [ha₀, ha₁]
      have h2 : ecMul (r1' * scale⁻¹ * x) (ecMul a₀ P1) = ecMul (r1' * x) (ecMul a₁ P1) := by
        rw [← ecMul_mul P1 hordP1, ← ecMul_mul P1 hordP1]
        congr 1; dsimp only [scale]; field_simp [ha₀, ha₁]
      rw [h1, h2]; exact hr1'.2
  rw [hcard, sub_self, abs_zero]

end SelectiveDisclosureAndUnlinkability

end BBSPlusCredentials
