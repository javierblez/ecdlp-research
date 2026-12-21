import Mathlib

/-!
# Pointcheval-Sanders (CT-RSA 2016) Short Randomizable Signatures &
# Coconut (NDSS 2019) `(t, n)` Threshold Anonymous Credentials in Lean 4

Standalone Lean 4 + Mathlib formalization over Type-III prime-order bilinear groups
`(G1, G2, GT)` with additive pairing `e : G1 → G2 → GT`, prime order `r`:

1. **Type-III Prime-Order Bilinear Group Core**:
   - `ecMul` scalar/sum laws, `ecMul_injective`, `Type3BilinearGroup`,
   - `e_zero_left/right`, `e_ecMul_left/right/both`, `e_sum_right`, `e_order_T`, `e_target_injective`.
2. **Multi-Message Pointcheval-Sanders (PS) Constant-Size Signatures & Perfect Unlinkability**:
   - Constant-size 2-element signature `(sigma1, sigma2) ∈ G1 × G1` for arbitrary `L` messages,
   - Single-pairing verification completeness (`ps_verify_completeness`),
   - Exact exponent rigidity / signature uniqueness via non-degeneracy (`ps_signature_exact_uniqueness`),
   - Keyless 1-scalar re-randomization completeness (`ps_rerandomize_completeness`),
   - Exact zero-TVD perfect credential unlinkability over uniform nonzero scalars
     `t ∈ (ZMod r) \ {0}` (`ps_rerandomize_perfect_unlinkability_zero_tvd`).
3. **Blind Issuance & Zero-TVD Message Commitment Hiding**:
   - Pedersen-style commitment `C = [o]P1 + ∑ [m_i]Y1_i`, exact zero-TVD hiding (`ps_blind_commitment_zero_tvd_hiding`),
   - Blind issuance & user unblinding recovering an exact valid PS signature (`ps_blind_issuance_unblind_completeness`).
4. **Coconut `(t, n)` Threshold Issuance via Shamir-Lagrange Interpolation & Batch Verification**:
   - Self-contained exact Shamir-Lagrange interpolation at `0` (`lagrange_reconstruct_zero`),
   - Pairing-verified partial signature completeness (`coconut_partial_sig_completeness`) &
     non-degeneracy share soundness (`coconut_partial_sig_soundness`),
   - Threshold Lagrange aggregation reconstructing the exact master PS signature (`coconut_threshold_aggregation_completeness`),
   - Randomized batch verification completeness & `<= 1/r` forgery soundness bound (`ps_batch_verify_completeness`,
     `ps_batch_verify_soundness_le_inv_r`).

Strictly standard core axioms only (`propext`, `Classical.choice`, `Quot.sound`); zero `sorry`.
-/

namespace PointchevalSandersCoconut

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

theorem ecMul_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod r) (Q : G) (hord : r • Q = 0) :
    ecMul (∑ i ∈ s, f i) Q = ∑ i ∈ s, ecMul (f i) Q := by
  induction s using Finset.induction_on with
  | empty => simp [ecMul_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ecMul_add Q hord, ih]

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

/-- Type-III prime-order bilinear group `(G1, G2, GT)` with additive pairing `e`. -/
structure Type3BilinearGroup (r : ℕ) [Fact r.Prime]
    (G1 G2 GT : Type*) [AddCommGroup G1] [AddCommGroup G2] [AddCommGroup GT] where
  P1 : G1
  P2 : G2
  hord1 : r • P1 = 0
  hord2 : r • P2 = 0
  hP1 : P1 ≠ 0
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

theorem e_target_injective (bg : Type3BilinearGroup r G1 G2 GT) :
    Function.Injective (fun a : ZMod r => ecMul a (bg.e bg.P1 bg.P2)) :=
  ecMul_injective (bg.e bg.P1 bg.P2) (e_order_T bg) bg.hGT

end BilinearCore

-- ============================================================================
-- Section 2: Pointcheval-Sanders Multi-Message Short Signatures & Unlinkability
-- ============================================================================

section PointchevalSanders

variable {r : ℕ} [Fact r.Prime]
variable {G1 G2 GT : Type*} [AddCommGroup G1] [AddCommGroup G2] [AddCommGroup GT]

/-- Pointcheval-Sanders secret key for `L` message attributes: `(x, y_0, ..., y_{L-1})`. -/
structure PSSecretKey (r L : ℕ) where
  x : ZMod r
  y : Fin L → ZMod r

/-- Combined verification key scalar `x + ∑_i y_i * m_i`. -/
def psMsgComb {L : ℕ} (sk : PSSecretKey r L) (m : Fin L → ZMod r) : ZMod r :=
  sk.x + ∑ i : Fin L, sk.y i * m i

/-- Verification key point in `G2`: `X2 + ∑_i [m_i]Y2_i`. -/
def psVerifyKeyPoint {L : ℕ} (bg : Type3BilinearGroup r G1 G2 GT)
    (sk : PSSecretKey r L) (m : Fin L → ZMod r) : G2 :=
  ecMul sk.x bg.P2 + ∑ i : Fin L, ecMul (m i) (ecMul (sk.y i) bg.P2)

/-- Helper: `psVerifyKeyPoint` collapses to `[psMsgComb sk m]P2`. -/
theorem psVerifyKeyPoint_eq {L : ℕ} (bg : Type3BilinearGroup r G1 G2 GT)
    (sk : PSSecretKey r L) (m : Fin L → ZMod r) :
    psVerifyKeyPoint bg sk m = ecMul (psMsgComb sk m) bg.P2 := by
  unfold psVerifyKeyPoint psMsgComb
  rw [ecMul_add bg.P2 bg.hord2, ecMul_sum Finset.univ _ bg.P2 bg.hord2]
  congr 1
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [← ecMul_mul bg.P2 bg.hord2 (m i) (sk.y i), mul_comm]

/-- Constant-size Pointcheval-Sanders signature `([u]P1, [u * (x + ∑ y_i m_i)]P1)`. -/
def psSign {L : ℕ} (bg : Type3BilinearGroup r G1 G2 GT)
    (sk : PSSecretKey r L) (m : Fin L → ZMod r) (u : ZMod r) : G1 × G1 :=
  (ecMul u bg.P1, ecMul (u * psMsgComb sk m) bg.P1)

/-- Single-pairing Pointcheval-Sanders verification predicate:
    `sigma.1 ≠ 0 ∧ e(sigma.1, X2 + ∑ [m_i]Y2_i) = e(sigma.2, P2)`. -/
def psVerify {L : ℕ} (bg : Type3BilinearGroup r G1 G2 GT)
    (sk : PSSecretKey r L) (m : Fin L → ZMod r) (sigma : G1 × G1) : Prop :=
  sigma.1 ≠ 0 ∧ bg.e sigma.1 (psVerifyKeyPoint bg sk m) = bg.e sigma.2 bg.P2

/-- **PS Signature Verification Completeness**:
    Every honest signature generated with `u ≠ 0` passes `psVerify` for arbitrary `L` messages. -/
theorem ps_verify_completeness {L : ℕ} (bg : Type3BilinearGroup r G1 G2 GT)
    (sk : PSSecretKey r L) (m : Fin L → ZMod r) (u : ZMod r) (hu : u ≠ 0) :
    psVerify bg sk m (psSign bg sk m u) := by
  unfold psVerify psSign
  dsimp only
  refine ⟨?_, ?_⟩
  · intro h0
    exact hu ((ecMul_eq_zero_iff bg.P1 bg.hord1 bg.hP1 u).mp h0)
  · rw [psVerifyKeyPoint_eq bg sk m, e_ecMul_both]
    have h1 : bg.P2 = ecMul (1 : ZMod r) bg.P2 := (ecMul_one bg.P2).symm
    conv_rhs => rw [h1]
    rw [e_ecMul_both, mul_one]

/-- **PS Exact Exponent Rigidity (Signature Uniqueness via Non-Degeneracy)**:
    Any passing signature `([u]P1, [v]P1)` necessarily satisfies `u ≠ 0` and
    `v = u * (x + ∑ y_i m_i)`. -/
theorem ps_signature_exact_uniqueness {L : ℕ} (bg : Type3BilinearGroup r G1 G2 GT)
    (sk : PSSecretKey r L) (m : Fin L → ZMod r) (u v : ZMod r)
    (hver : psVerify bg sk m (ecMul u bg.P1, ecMul v bg.P1)) :
    u ≠ 0 ∧ v = u * psMsgComb sk m := by
  rcases hver with ⟨h1, hpair⟩
  dsimp only at h1 hpair
  have hu : u ≠ 0 := by
    intro h0
    apply h1
    rw [h0, ecMul_zero]
  rw [psVerifyKeyPoint_eq bg sk m, e_ecMul_both] at hpair
  have hP2 : bg.P2 = ecMul (1 : ZMod r) bg.P2 := (ecMul_one bg.P2).symm
  conv_rhs at hpair => rw [hP2]
  rw [e_ecMul_both, mul_one] at hpair
  exact ⟨hu, (e_target_injective bg hpair).symm⟩

/-- Keyless 1-scalar PS signature re-randomization `(sigma1, sigma2) ↦ ([t]sigma1, [t]sigma2)`. -/
def psRerandomize (t : ZMod r) (sigma : G1 × G1) : G1 × G1 :=
  (ecMul t sigma.1, ecMul t sigma.2)

/-- **PS Re-Randomization Completeness (Keyless)**:
    For ANY valid PS signature `sigma = ([u]P1, [v]P1)` and ANY nonzero `t ≠ 0`,
    `psRerandomize t sigma` is a valid PS signature on the same message vector `m`! -/
theorem ps_rerandomize_completeness {L : ℕ} (bg : Type3BilinearGroup r G1 G2 GT)
    (sk : PSSecretKey r L) (m : Fin L → ZMod r) (u v t : ZMod r) (ht : t ≠ 0)
    (hver : psVerify bg sk m (ecMul u bg.P1, ecMul v bg.P1)) :
    psVerify bg sk m (psRerandomize t (ecMul u bg.P1, ecMul v bg.P1)) := by
  rcases ps_signature_exact_uniqueness bg sk m u v hver with ⟨hu, hv⟩
  unfold psRerandomize
  dsimp only
  rw [← ecMul_mul bg.P1 bg.hord1 t u, ← ecMul_mul bg.P1 bg.hord1 t v, hv, ← mul_assoc]
  exact ps_verify_completeness bg sk m (t * u) (mul_ne_zero ht hu)

/-- **Exact Zero-TVD Perfect Credential Unlinkability of PS Re-Randomization**:
    Given ANY two valid base signatures `psSign sk m u1` and `psSign sk m u2` (`u1 ≠ 0, u2 ≠ 0`)
    and ANY distinguisher `D : G1 × G1 → Bool`, re-randomizing by uniform nonzero `t ∈ (ZMod r) \ {0}`
    produces IDENTICAL distributions (`TVD = 0` in `ℚ`)! -/
theorem ps_rerandomize_perfect_unlinkability_zero_tvd {L : ℕ}
    (bg : Type3BilinearGroup r G1 G2 GT) (sk : PSSecretKey r L) (m : Fin L → ZMod r)
    (u1 u2 : ZMod r) (hu1 : u1 ≠ 0) (hu2 : u2 ≠ 0) (D : G1 × G1 → Bool) :
    let nonZero := Finset.univ.filter (fun t : ZMod r => t ≠ 0)
    |(((nonZero.filter (fun t : ZMod r => D (psRerandomize t (psSign bg sk m u1)) = true)).card : ℚ) /
        ((r : ℚ) - 1)) -
     (((nonZero.filter (fun t : ZMod r => D (psRerandomize t (psSign bg sk m u2)) = true)).card : ℚ) /
        ((r : ℚ) - 1))| = 0 := by
  let nonZero := Finset.univ.filter (fun t : ZMod r => t ≠ 0)
  have hrerand : ∀ u t : ZMod r,
      psRerandomize t (psSign bg sk m u) = psSign bg sk m (t * u) := by
    intro u t
    unfold psRerandomize psSign
    dsimp only
    rw [← ecMul_mul bg.P1 bg.hord1 t u, ← ecMul_mul bg.P1 bg.hord1 t (u * psMsgComb sk m), ← mul_assoc]
  have hcard :
      (nonZero.filter (fun t : ZMod r => D (psRerandomize t (psSign bg sk m u1)) = true)).card =
      (nonZero.filter (fun t : ZMod r => D (psRerandomize t (psSign bg sk m u2)) = true)).card := by
    refine Finset.card_bij (fun t _ => t * u1 * u2⁻¹) ?_ ?_ ?_
    · intro t ht
      rcases Finset.mem_filter.mp ht with ⟨htnz, hDt⟩
      rcases Finset.mem_filter.mp htnz with ⟨_, ht0⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · exact mul_ne_zero (mul_ne_zero ht0 hu1) (inv_ne_zero hu2)
      · rw [hrerand u2, mul_assoc (t * u1) u2⁻¹ u2, inv_mul_cancel₀ hu2, mul_one, ← hrerand u1]
        exact hDt
    · intro a _ b _ hab
      have h1 : a * u1 = b * u1 := by
        have := congrArg (fun z => z * u2) hab
        rwa [mul_assoc (a * u1), inv_mul_cancel₀ hu2, mul_one,
             mul_assoc (b * u1), inv_mul_cancel₀ hu2, mul_one] at this
      have := congrArg (fun z => z * u1⁻¹) h1
      rwa [mul_assoc a, mul_inv_cancel₀ hu1, mul_one,
           mul_assoc b, mul_inv_cancel₀ hu1, mul_one] at this
    · intro t' ht'
      rcases Finset.mem_filter.mp ht' with ⟨ht'nz, hDt'⟩
      rcases Finset.mem_filter.mp ht'nz with ⟨_, ht'0⟩
      refine ⟨t' * u2 * u1⁻¹, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩, ?_⟩
      · exact mul_ne_zero (mul_ne_zero ht'0 hu2) (inv_ne_zero hu1)
      · rw [hrerand u1, mul_assoc (t' * u2) u1⁻¹ u1, inv_mul_cancel₀ hu1, mul_one, ← hrerand u2]
        exact hDt'
      · rw [mul_assoc (t' * u2) u1⁻¹ u1, inv_mul_cancel₀ hu1, mul_one,
            mul_assoc t' u2 u2⁻¹, mul_inv_cancel₀ hu2, mul_one]
  dsimp only
  rw [hcard, sub_self, abs_zero]

end PointchevalSanders

-- ============================================================================
-- Section 3: Blind Issuance & Exact Zero-TVD Commitment Hiding
-- ============================================================================

section BlindIssuance

variable {r : ℕ} [Fact r.Prime]
variable {G1 G2 GT : Type*} [AddCommGroup G1] [AddCommGroup G2] [AddCommGroup GT]

/-- Pedersen-style PS attribute commitment `C = [o]P1 + ∑_i [m_i]([y_i]P1)`. -/
def psBlindCommit {L : ℕ} (bg : Type3BilinearGroup r G1 G2 GT)
    (sk : PSSecretKey r L) (m : Fin L → ZMod r) (o : ZMod r) : G1 :=
  ecMul o bg.P1 + ∑ i : Fin L, ecMul (m i) (ecMul (sk.y i) bg.P1)

/-- Helper: `psBlindCommit` collapses to `[o + ∑ y_i * m_i]P1`. -/
theorem psBlindCommit_eq {L : ℕ} (bg : Type3BilinearGroup r G1 G2 GT)
    (sk : PSSecretKey r L) (m : Fin L → ZMod r) (o : ZMod r) :
    psBlindCommit bg sk m o = ecMul (o + ∑ i : Fin L, sk.y i * m i) bg.P1 := by
  unfold psBlindCommit
  rw [ecMul_add bg.P1 bg.hord1, ecMul_sum Finset.univ _ bg.P1 bg.hord1]
  congr 1
  refine Finset.sum_congr rfl ?_
  intro i _
  rw [← ecMul_mul bg.P1 bg.hord1 (m i) (sk.y i), mul_comm]

/-- **Exact Zero-TVD Perfect Hiding of Blind-Issuance Commitment**:
    For ANY two message vectors `m0, m1 : Fin L → ZMod r` and ANY distinguisher `D : G1 → Bool`,
    the blinding scalar `o ∈ ZMod r` hides `m` with `TVD = 0` in `ℚ`! -/
theorem ps_blind_commitment_zero_tvd_hiding {L : ℕ} (bg : Type3BilinearGroup r G1 G2 GT)
    (sk : PSSecretKey r L) (m0 m1 : Fin L → ZMod r) (D : G1 → Bool) :
    |(((Finset.univ.filter (fun o : ZMod r => D (psBlindCommit bg sk m0 o) = true)).card : ℚ) / (r : ℚ)) -
     (((Finset.univ.filter (fun o : ZMod r => D (psBlindCommit bg sk m1 o) = true)).card : ℚ) / (r : ℚ))| = 0 := by
  let shift : ZMod r := (∑ i : Fin L, sk.y i * m0 i) - (∑ i : Fin L, sk.y i * m1 i)
  have hcard :
      (Finset.univ.filter (fun o : ZMod r => D (psBlindCommit bg sk m0 o) = true)).card =
      (Finset.univ.filter (fun o : ZMod r => D (psBlindCommit bg sk m1 o) = true)).card := by
    refine Finset.card_bij (fun o _ => o + shift) ?_ ?_ ?_
    · intro o ho
      rcases Finset.mem_filter.mp ho with ⟨_, hDo⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [psBlindCommit_eq bg sk m1 (o + shift)]
      rw [psBlindCommit_eq bg sk m0 o] at hDo
      have harg : o + shift + ∑ i : Fin L, sk.y i * m1 i = o + ∑ i : Fin L, sk.y i * m0 i := by
        dsimp only [shift]; ring
      rw [harg]
      exact hDo
    · intro a _ b _ hab
      exact add_right_cancel hab
    · intro o' ho'
      rcases Finset.mem_filter.mp ho' with ⟨_, hDo'⟩
      refine ⟨o' - shift, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by ring⟩
      rw [psBlindCommit_eq bg sk m0 (o' - shift)]
      rw [psBlindCommit_eq bg sk m1 o'] at hDo'
      have harg : o' - shift + ∑ i : Fin L, sk.y i * m0 i = o' + ∑ i : Fin L, sk.y i * m1 i := by
        dsimp only [shift]; ring
      rw [harg]
      exact hDo'
  rw [hcard, sub_self, abs_zero]

/-- Blind PS issuance on commitment `C`: issuer outputs `([u]P1, [u]([x]P1 + C))`. -/
def psBlindSign {L : ℕ} (bg : Type3BilinearGroup r G1 G2 GT)
    (sk : PSSecretKey r L) (C : G1) (u : ZMod r) : G1 × G1 :=
  (ecMul u bg.P1, ecMul u (ecMul sk.x bg.P1 + C))

/-- User unblinding: `(sigma1, sigma2_blind - [o]sigma1)`. -/
def psUnblind (o : ZMod r) (bsig : G1 × G1) : G1 × G1 :=
  (bsig.1, bsig.2 - ecMul o bsig.1)

/-- **Blind Issuance & Unblinding Completeness**:
    Unblinding a blind PS signature on `C = psBlindCommit sk m o` recovers the EXACT honest
    signature `psSign sk m u` and satisfies `psVerify`! -/
theorem ps_blind_issuance_unblind_completeness {L : ℕ} (bg : Type3BilinearGroup r G1 G2 GT)
    (sk : PSSecretKey r L) (m : Fin L → ZMod r) (o u : ZMod r) (hu : u ≠ 0) :
    let bsig := psBlindSign bg sk (psBlindCommit bg sk m o) u
    psUnblind o bsig = psSign bg sk m u ∧ psVerify bg sk m (psUnblind o bsig) := by
  have heq : psUnblind o (psBlindSign bg sk (psBlindCommit bg sk m o) u) = psSign bg sk m u := by
    unfold psUnblind psBlindSign psSign psMsgComb
    dsimp only
    rw [psBlindCommit_eq bg sk m o, ← ecMul_add bg.P1 bg.hord1,
        ← ecMul_mul bg.P1 bg.hord1 u, ← ecMul_mul bg.P1 bg.hord1 o u,
        ← ecMul_sub bg.P1 bg.hord1]
    congr 1
    congr 1
    ring
  exact ⟨heq, heq ▸ ps_verify_completeness bg sk m u hu⟩

end BlindIssuance

-- ============================================================================
-- Section 4: Coconut (t, n) Threshold PS Issuance & Batch Verification
-- ============================================================================

section CoconutThresholdAndBatch

variable {r : ℕ} [Fact r.Prime]
variable {G1 G2 GT : Type*} [AddCommGroup G1] [AddCommGroup G2] [AddCommGroup GT]

/-- Lagrange basis polynomial `L_{S, i}(X) = ∏_{j ∈ S \ {i}} (X - id_j) / (id_i - id_j)`. -/
noncomputable def lagrangeBasis {ι : Type*} (S : Finset ι) (id : ι → ZMod r) (i : ι) :
    Polynomial (ZMod r) :=
  ∏ j ∈ S.erase i, Polynomial.C ((id i - id j)⁻¹) * (Polynomial.X - Polynomial.C (id j))

/-- Lagrange coefficient at `0`: `λ_{S, i}(0) = L_{S, i}(0)`. -/
noncomputable def lagrangeCoeffZero {ι : Type*} (S : Finset ι) (id : ι → ZMod r) (i : ι) : ZMod r :=
  (lagrangeBasis S id i).eval 0

private theorem eval_finset_prod_aux {ι : Type*} (s : Finset ι) (g : ι → Polynomial (ZMod r)) (x : ZMod r) :
    (∏ j ∈ s, g j).eval x = ∏ j ∈ s, (g j).eval x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Polynomial.eval_mul, ih]

private theorem eval_finset_sum_aux {ι : Type*} (s : Finset ι) (g : ι → Polynomial (ZMod r)) (x : ZMod r) :
    (∑ j ∈ s, g j).eval x = ∑ j ∈ s, (g j).eval x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.eval_add, ih]

private theorem natDegree_prod_le_card_aux {ι : Type*} (s : Finset ι) (g : ι → Polynomial (ZMod r))
    (h1 : ∀ j ∈ s, (g j).natDegree ≤ 1) :
    (∏ j ∈ s, g j).natDegree ≤ s.card := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha]
    have ha1 : (g a).natDegree ≤ 1 := h1 a (Finset.mem_insert_self a s)
    have hs : (∏ j ∈ s, g j).natDegree ≤ s.card :=
      ih (fun j hj => h1 j (Finset.mem_insert_of_mem hj))
    exact (Polynomial.natDegree_mul_le).trans (by omega)

/-- Exact Shamir-Lagrange reconstruction at `0` for any polynomial `f` with `f.natDegree < S.card`. -/
theorem lagrange_reconstruct_zero {ι : Type*} (S : Finset ι) (id : ι → ZMod r)
    (hinj : ∀ i ∈ S, ∀ j ∈ S, id i = id j → i = j)
    (f : Polynomial (ZMod r)) (hdeg : f.natDegree < S.card) :
    ∑ i ∈ S, lagrangeCoeffZero S id i * f.eval (id i) = f.eval 0 := by
  let P : Polynomial (ZMod r) := ∑ i ∈ S, Polynomial.C (f.eval (id i)) * lagrangeBasis S id i
  have hP_eval : ∀ k ∈ S, P.eval (id k) = f.eval (id k) := by
    intro k hk
    dsimp only [P]
    rw [eval_finset_sum_aux]
    have hterm : ∀ i ∈ S, (Polynomial.C (f.eval (id i)) * lagrangeBasis S id i).eval (id k) =
        if i = k then f.eval (id k) else 0 := by
      intro i hi
      rw [Polynomial.eval_mul, Polynomial.eval_C]
      unfold lagrangeBasis
      rw [eval_finset_prod_aux]
      by_cases hik : i = k
      · subst hik
        simp only [↓reduceIte]
        have hprod : (∏ j ∈ S.erase i, (Polynomial.C (id i - id j)⁻¹ * (Polynomial.X - Polynomial.C (id j))).eval (id i)) = 1 := by
          refine Finset.prod_eq_one ?_
          intro j hj
          have hne_ji : j ≠ i := (Finset.mem_erase.mp hj).1
          have hjS : j ∈ S := (Finset.mem_erase.mp hj).2
          have hdiff : id i - id j ≠ 0 := by
            intro h0
            exact hne_ji (hinj j hjS i hi (sub_eq_zero.mp h0).symm)
          simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X]
          exact inv_mul_cancel₀ hdiff
        rw [hprod, mul_one]
      · simp only [hik, ↓reduceIte]
        have hk_er : k ∈ S.erase i := Finset.mem_erase.mpr ⟨Ne.symm hik, hk⟩
        have hzero : (∏ j ∈ S.erase i, (Polynomial.C (id i - id j)⁻¹ * (Polynomial.X - Polynomial.C (id j))).eval (id k)) = 0 :=
          Finset.prod_eq_zero hk_er (by simp)
        rw [hzero, mul_zero]
    rw [Finset.sum_congr rfl hterm]
    simp [hk]
  have hP_deg : P.natDegree < S.card := by
    have hSpos : 0 < S.card := by omega
    have hle : P.natDegree ≤ S.card - 1 := by
      refine Polynomial.natDegree_sum_le_of_forall_le S _ (fun i hi => ?_)
      refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      unfold lagrangeBasis
      have hcard_er : (S.erase i).card = S.card - 1 := Finset.card_erase_of_mem hi
      rw [← hcard_er]
      refine natDegree_prod_le_card_aux (S.erase i) _ (fun j _ => ?_)
      exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
    omega
  have hPf : P = f := by
    by_contra hne
    have hdiff_ne : P - f ≠ 0 := sub_ne_zero.mpr hne
    have hdiff_deg : (P - f).natDegree < S.card :=
      lt_of_le_of_lt (Polynomial.natDegree_sub_le P f) (max_lt hP_deg hdeg)
    have hroots_sub : S.image id ⊆ (P - f).roots.toFinset := by
      rw [Finset.subset_iff]
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨k, hk, rfl⟩
      rw [Multiset.mem_toFinset, Polynomial.mem_roots hdiff_ne, Polynomial.IsRoot.def,
          Polynomial.eval_sub, hP_eval k hk, sub_self]
    have hcard_img : (S.image id).card = S.card :=
      Finset.card_image_of_injOn (fun a ha b hb hab => hinj a ha b hb hab)
    have hcard_le : S.card ≤ (P - f).natDegree := by
      calc S.card = (S.image id).card := hcard_img.symm
        _ ≤ (P - f).roots.toFinset.card := Finset.card_le_card hroots_sub
        _ ≤ (P - f).roots.card := Multiset.toFinset_card_le _
        _ ≤ (P - f).natDegree := Polynomial.card_roots' _
    omega
  have hev0 := congrArg (Polynomial.eval 0) hPf
  dsimp only [P] at hev0
  rw [eval_finset_sum_aux] at hev0
  have hrew :
      ∑ i ∈ S, lagrangeCoeffZero S id i * f.eval (id i) =
      ∑ i ∈ S, (Polynomial.C (f.eval (id i)) * lagrangeBasis S id i).eval 0 := by
    refine Finset.sum_congr rfl ?_
    intro i _
    unfold lagrangeCoeffZero
    rw [Polynomial.eval_mul, Polynomial.eval_C, mul_comm]
  rw [hrew, hev0]

/-- Coconut threshold secret-key sharing: polynomial `fx` (with `fx.eval 0 = x`) and
    attribute polynomials `fy i` (with `(fy i).eval 0 = y i`). -/
structure CoconutSharing (r L : ℕ) where
  fx : Polynomial (ZMod r)
  fy : Fin L → Polynomial (ZMod r)

/-- Master PS secret key at `0` from a Coconut sharing. -/
def coconutMasterSK {L : ℕ} (sh : CoconutSharing r L) : PSSecretKey r L where
  x := sh.fx.eval 0
  y := fun i => (sh.fy i).eval 0

/-- Authority `id_k`'s secret share `(fx(id_k), fy_i(id_k))`. -/
def coconutShareSK {L : ℕ} (sh : CoconutSharing r L) (xk : ZMod r) : PSSecretKey r L where
  x := sh.fx.eval xk
  y := fun i => (sh.fy i).eval xk

/-- **Coconut Partial-Signature Verification Completeness**:
    Each threshold authority's partial signature `psSign (coconutShareSK sh (id k)) m u`
    passes individual pairing verification against its public verification key share. -/
theorem coconut_partial_sig_completeness {L : ℕ} (bg : Type3BilinearGroup r G1 G2 GT)
    (sh : CoconutSharing r L) (xk : ZMod r) (m : Fin L → ZMod r) (u : ZMod r) (hu : u ≠ 0) :
    psVerify bg (coconutShareSK sh xk) m (psSign bg (coconutShareSK sh xk) m u) :=
  ps_verify_completeness bg (coconutShareSK sh xk) m u hu

/-- **Coconut Partial-Signature Soundness (Zero Extra NIZK)**:
    Pairing non-degeneracy forces ANY partial signature `([u]P1, [v_k]P1)` passing authority `k`'s
    verification check to carry the EXACT share exponent `v_k = u * psMsgComb (share k) m`! -/
theorem coconut_partial_sig_soundness {L : ℕ} (bg : Type3BilinearGroup r G1 G2 GT)
    (sh : CoconutSharing r L) (xk : ZMod r) (m : Fin L → ZMod r) (u v : ZMod r)
    (hver : psVerify bg (coconutShareSK sh xk) m (ecMul u bg.P1, ecMul v bg.P1)) :
    u ≠ 0 ∧ v = u * psMsgComb (coconutShareSK sh xk) m :=
  ps_signature_exact_uniqueness bg (coconutShareSK sh xk) m u v hver

/-- **Coconut `(t, n)` Threshold Lagrange Aggregation Completeness**:
    Combining verified partial signatures from ANY coalition `S` exceeding all sharing degrees
    via `sigma2 = ∑ k ∈ S, [λ_{S, k}(0)] sigma_{2, k}` yields the EXACT master PS signature
    and passes full `psVerify` under the master verification key! -/
theorem coconut_threshold_aggregation_completeness {ι : Type*} {L : ℕ}
    (bg : Type3BilinearGroup r G1 G2 GT) (sh : CoconutSharing r L)
    (S : Finset ι) (id : ι → ZMod r)
    (hinj : ∀ i ∈ S, ∀ j ∈ S, id i = id j → i = j)
    (hdegx : sh.fx.natDegree < S.card)
    (hdegy : ∀ l : Fin L, (sh.fy l).natDegree < S.card)
    (m : Fin L → ZMod r) (u : ZMod r) (hu : u ≠ 0) :
    let aggSig : G1 × G1 :=
      (ecMul u bg.P1, ∑ k ∈ S, ecMul (lagrangeCoeffZero S id k) (psSign bg (coconutShareSK sh (id k)) m u).2)
    aggSig = psSign bg (coconutMasterSK sh) m u ∧ psVerify bg (coconutMasterSK sh) m aggSig := by
  have heq :
      (ecMul u bg.P1, ∑ k ∈ S, ecMul (lagrangeCoeffZero S id k) (psSign bg (coconutShareSK sh (id k)) m u).2) =
      psSign bg (coconutMasterSK sh) m u := by
    unfold psSign
    dsimp only
    congr 1
    have hsum1 :
        (∑ k ∈ S, ecMul (lagrangeCoeffZero S id k) (ecMul (u * psMsgComb (coconutShareSK sh (id k)) m) bg.P1)) =
        ecMul (∑ k ∈ S, lagrangeCoeffZero S id k * (u * psMsgComb (coconutShareSK sh (id k)) m)) bg.P1 := by
      rw [ecMul_sum S _ bg.P1 bg.hord1]
      refine Finset.sum_congr rfl ?_
      intro k _
      exact (ecMul_mul bg.P1 bg.hord1 _ _).symm
    rw [hsum1]
    congr 1
    have hfactor :
        (∑ k ∈ S, lagrangeCoeffZero S id k * (u * psMsgComb (coconutShareSK sh (id k)) m)) =
        u * (∑ k ∈ S, lagrangeCoeffZero S id k * psMsgComb (coconutShareSK sh (id k)) m) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro k _
      ring
    rw [hfactor]
    congr 1
    unfold psMsgComb coconutShareSK coconutMasterSK
    dsimp only
    have hsplit :
        (∑ k ∈ S, lagrangeCoeffZero S id k * (sh.fx.eval (id k) + ∑ l : Fin L, (sh.fy l).eval (id k) * m l)) =
        (∑ k ∈ S, lagrangeCoeffZero S id k * sh.fx.eval (id k)) +
        ∑ l : Fin L, (∑ k ∈ S, lagrangeCoeffZero S id k * (sh.fy l).eval (id k)) * m l := by
      simp_rw [mul_add, Finset.sum_add_distrib]
      congr 1
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl ?_
      intro l _
      refine Finset.sum_congr rfl ?_
      intro k _
      ring
    rw [hsplit, lagrange_reconstruct_zero S id hinj sh.fx hdegx]
    congr 1
    refine Finset.sum_congr rfl ?_
    intro l _
    rw [lagrange_reconstruct_zero S id hinj (sh.fy l) (hdegy l)]
  exact ⟨heq, heq ▸ ps_verify_completeness bg (coconutMasterSK sh) m u hu⟩

/-- **Randomized 2-Signature Batch Verification Completeness**:
    Two valid PS signatures `sigA, sigB` on messages `mA, mB` pass the randomized batch check
    `e(sigA.1, vk(mA)) + [rho]e(sigB.1, vk(mB)) = e(sigA.2 + [rho]sigB.2, P2)` for EVERY `rho`. -/
theorem ps_batch_verify_completeness {L : ℕ} (bg : Type3BilinearGroup r G1 G2 GT)
    (sk : PSSecretKey r L) (mA mB : Fin L → ZMod r) (sigA sigB : G1 × G1)
    (hA : psVerify bg sk mA sigA) (hB : psVerify bg sk mB sigB) (rho : ZMod r) :
    bg.e sigA.1 (psVerifyKeyPoint bg sk mA) + ecMul rho (bg.e sigB.1 (psVerifyKeyPoint bg sk mB)) =
    bg.e (sigA.2 + ecMul rho sigB.2) bg.P2 := by
  rw [bg.e_add_left, e_ecMul_left, hA.2, hB.2]

/-- **Randomized Batch Verification Soundness (`<= 1/r` False Acceptance)**:
    If signature `sigB = ([uB]P1, [vB]P1)` is forged (`vB ≠ uB * psMsgComb sk mB`), then
    across uniform random batching scalar `rho ∈ ZMod r`, the probability of passing the batch
    pairing check is `≤ 1 / r` in `ℚ`! -/
theorem ps_batch_verify_soundness_le_inv_r {L : ℕ} (bg : Type3BilinearGroup r G1 G2 GT)
    (sk : PSSecretKey r L) (mA mB : Fin L → ZMod r) (uA vA uB vB : ZMod r)
    (hforgeB : vB ≠ uB * psMsgComb sk mB) :
    ((Finset.univ.filter (fun rho : ZMod r =>
      bg.e (ecMul uA bg.P1) (psVerifyKeyPoint bg sk mA) +
        ecMul rho (bg.e (ecMul uB bg.P1) (psVerifyKeyPoint bg sk mB)) =
      bg.e (ecMul vA bg.P1 + ecMul rho (ecMul vB bg.P1)) bg.P2)).card : ℚ) / (r : ℚ) ≤
    1 / (r : ℚ) := by
  have hr_pos : (0 : ℚ) < (r : ℚ) := Nat.cast_pos.mpr (Fact.out : r.Prime).pos
  let dA : ZMod r := uA * psMsgComb sk mA - vA
  let dB : ZMod r := uB * psMsgComb sk mB - vB
  have hdB : dB ≠ 0 := by
    intro h0
    exact hforgeB (sub_eq_zero.mp h0).symm
  let rho0 : ZMod r := -dA * dB⁻¹
  have hsub :
      Finset.univ.filter (fun rho : ZMod r =>
        bg.e (ecMul uA bg.P1) (psVerifyKeyPoint bg sk mA) +
          ecMul rho (bg.e (ecMul uB bg.P1) (psVerifyKeyPoint bg sk mB)) =
        bg.e (ecMul vA bg.P1 + ecMul rho (ecMul vB bg.P1)) bg.P2) ⊆ {rho0} := by
    rw [Finset.subset_iff]
    intro rho hrho
    rcases Finset.mem_filter.mp hrho with ⟨_, heq⟩
    rw [Finset.mem_singleton]
    rw [psVerifyKeyPoint_eq bg sk mA, psVerifyKeyPoint_eq bg sk mB,
        e_ecMul_both, e_ecMul_both, ← ecMul_mul _ (e_order_T bg),
        ← ecMul_add _ (e_order_T bg), bg.e_add_left, e_ecMul_left, e_ecMul_left,
        e_ecMul_left, ← ecMul_mul _ (e_order_T bg), ← ecMul_add _ (e_order_T bg)] at heq
    have hsc := e_target_injective bg heq
    have hlin : rho * dB = -dA := by
      dsimp only [dA, dB]
      linear_combination hsc
    calc rho = rho * dB * dB⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ hdB, mul_one]
      _ = -dA * dB⁻¹ := by rw [hlin]
  have hcard :
      ((Finset.univ.filter (fun rho : ZMod r =>
        bg.e (ecMul uA bg.P1) (psVerifyKeyPoint bg sk mA) +
          ecMul rho (bg.e (ecMul uB bg.P1) (psVerifyKeyPoint bg sk mB)) =
        bg.e (ecMul vA bg.P1 + ecMul rho (ecMul vB bg.P1)) bg.P2)).card : ℚ) ≤ 1 := by
    exact_mod_cast (Finset.card_le_card hsub).trans (by simp)
  exact div_le_div_of_nonneg_right hcard (le_of_lt hr_pos)

end CoconutThresholdAndBatch

end PointchevalSandersCoconut
