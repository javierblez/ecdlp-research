import Mathlib

/-!
# T-2460: ECDSA Completeness, Nonce-Reuse Key Recovery, Forked-Transcript Extraction, and AGM ECDSA-to-ECDLP Reduction

Standalone Lean 4 + Mathlib formalization over any prime-order elliptic-curve group
`[AddCommGroup G]` with generator `G_gen : G` satisfying `n • G_gen = 0` and `G_gen ≠ 0`
(prime `n`):

1. **Prime-order group arithmetic**: `ZMod n` scalar multiplication `ecMul`, algebraic laws,
   trivial kernel (`ecMul_eq_zero_iff`), injectivity (`ecMul_injective`), and prime-order linear
   inversion (`ecMul_solve_of_ord`, explicitly requiring `n • Q = 0`).
2. **ECDSA completeness & malleability**: verification predicate `ecdsaVerify`, signing-point
   identity (`ecdsa_signing_point_eq`), signing/verification completeness (`ecdsa_completeness`),
   and sign-malleability (`ecdsa_malleability` when `xCoord (-R) = xCoord R`).
3. **Exact nonce-reuse & two-signature key recovery (including degenerate cases)**:
   - Same-nonce (`k₁ = k₂`) impossibility of `s₁ = s₂` when `z₁ ≠ z₂` (`ecdsa_nonce_reuse_s_ne`),
     exact nonce recovery `k = (z₁ - z₂) / (s₁ - s₂)` (`ecdsa_nonce_reuse_k_recovery`), and
     exact private-key recovery `x = (s₁ * z₂ - s₂ * z₁) / (r * (s₂ - s₁))`
     (`ecdsa_nonce_reuse_key_recovery`).
   - Direct point-level two-signature extraction (`ecdsa_two_sig_point_extract`) requiring only
     `n • Q = 0`, plus point-level degenerate impossibility (`ecdsa_two_sig_same_point_s_ne`).
   - Negated-nonce (`k₂ = -k₁`, same `r` via `xCoord (-R) = xCoord R`) recovery
     (`ecdsa_negated_nonce_key_recovery`), including the exact **`s₁ = s₂` degenerate case**
     for odd prime `n` (`ecdsa_negated_nonce_degenerate_s_eq`: `x = -(z₁ + z₂) / (2 * r)`),
     and the combined same-`r` dichotomy (`ecdsa_same_r_two_sig_dichotomy`).
   - Forked-transcript extraction (`ecdsa_forked_transcript_extract`).
4. **AGM ECDSA-to-ECDLP reduction (`degree ≤ 2`, `≤ 2` roots)**:
   - General multi-oracle AGM linear-combination collapse (`agm_linear_comb_collapse`).
   - Quadratic AGM polynomial `agmPoly c₂ c₁ c₀ = C c₂ * X^2 + C c₁ * X + C c₀`:
     `agmPoly_natDegree_le_two`, `agmPoly_ne_zero`, multiset root bound `≤ 2`
     (`agmPoly_roots_card_le_two`), finite-set root bound `≤ 2`
     (`agmPoly_finset_roots_card_le_two`), exact rational root density `≤ 2 / n`
     (`agmPoly_root_prob_le_two_div_n`), and unique ECDLP candidate filtering
     (`agm_ecdsa_candidate_extract`).
   - Direct AGM ECDSA linear reduction (`agm_ecdsa_linear_poly`, `agm_ecdsa_linear_extract`)
     and quadratic AGM ECDSA coupling reduction (`agm_ecdsa_quadratic_poly`,
     `agm_ecdsa_quadratic_root_bound`, `agm_ecdsa_quadratic_extract`).

Strictly standard axioms only (`propext`, `Classical.choice`, `Quot.sound`); zero `sorry`.
-/

namespace ECDSANonceReuseAGMECDLP

open Finset Polynomial
open scoped Classical

/-! ## 1. Prime-Order Group Arithmetic over `[AddCommGroup G]` -/

section PrimeOrderGroup

variable {n : ℕ} [Fact (Nat.Prime n)]
variable {G : Type*} [AddCommGroup G]

/-- Scalar multiplication by `a : ZMod n` in an additive group `G`, defined as `a.val • P`. -/
def ecMul (a : ZMod n) (P : G) : G :=
  a.val • P

theorem ecMul_zero (P : G) : ecMul (0 : ZMod n) P = 0 := by
  unfold ecMul
  rw [ZMod.val_zero, zero_nsmul]

theorem ecMul_one (P : G) : ecMul (1 : ZMod n) P = P := by
  have hn : 1 < n := (Fact.out : Nat.Prime n).one_lt
  unfold ecMul
  rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hn, one_nsmul]

omit [Fact (Nat.Prime n)] in
theorem nsmul_mod_eq (P : G) (hord : n • P = 0) (m : ℕ) : (m % n) • P = m • P := by
  conv_rhs => rw [← Nat.div_add_mod m n]
  rw [add_nsmul, mul_nsmul, hord, nsmul_zero, zero_add]

theorem ecMul_add (P : G) (hord : n • P = 0) (a b : ZMod n) :
    ecMul (a + b) P = ecMul a P + ecMul b P := by
  unfold ecMul
  rw [ZMod.val_add, nsmul_mod_eq P hord (a.val + b.val), add_nsmul]

theorem ecMul_mul (P : G) (hord : n • P = 0) (a b : ZMod n) :
    ecMul (a * b) P = ecMul a (ecMul b P) := by
  unfold ecMul
  rw [ZMod.val_mul, nsmul_mod_eq P hord (a.val * b.val), mul_comm a.val b.val, mul_nsmul]

theorem ecMul_neg (P : G) (hord : n • P = 0) (a : ZMod n) :
    ecMul (-a) P = -(ecMul a P) := by
  apply eq_neg_of_add_eq_zero_left
  rw [← ecMul_add P hord (-a) a, neg_add_cancel, ecMul_zero]

theorem ecMul_sub (P : G) (hord : n • P = 0) (a b : ZMod n) :
    ecMul (a - b) P = ecMul a P - ecMul b P := by
  rw [sub_eq_add_neg, ecMul_add P hord a (-b), ecMul_neg P hord b, ← sub_eq_add_neg]

theorem ecMul_sum {ι : Type*} (s : Finset ι) (P : G) (hord : n • P = 0) (f : ι → ZMod n) :
    ecMul (∑ i ∈ s, f i) P = ∑ i ∈ s, ecMul (f i) P := by
  induction s using Finset.induction_on with
  | empty => simp [ecMul_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ecMul_add P hord, ih]

omit [Fact (Nat.Prime n)] in
theorem ord_ecMul (P : G) (hord : n • P = 0) (a : ZMod n) :
    n • ecMul a P = 0 := by
  unfold ecMul
  rw [← mul_nsmul, mul_comm a.val n, mul_nsmul, hord, nsmul_zero]

/-- **Trivial kernel**: for prime-order generator `G_gen ≠ 0` (`n • G_gen = 0`),
`[a]G_gen = 0 ↔ a = 0`. -/
theorem ecMul_eq_zero_iff (G_gen : G) (hord : n • G_gen = 0) (hG : G_gen ≠ 0) (a : ZMod n) :
    ecMul a G_gen = 0 ↔ a = 0 := by
  constructor
  · intro ha
    by_contra hne
    have h1 : ecMul (1 : ZMod n) G_gen = 0 := by
      rw [← inv_mul_cancel₀ hne, ecMul_mul G_gen hord a⁻¹ a, ha]
      unfold ecMul
      exact nsmul_zero _
    rw [ecMul_one] at h1
    exact hG h1
  · intro ha
    rw [ha, ecMul_zero]

/-- **Prime-order injectivity**: `a ↦ [a]G_gen` is injective on `ZMod n`. -/
theorem ecMul_injective (G_gen : G) (hord : n • G_gen = 0) (hG : G_gen ≠ 0) :
    Function.Injective (fun a : ZMod n => ecMul a G_gen) := by
  intro a b hab
  dsimp only at hab
  have hsub : ecMul (a - b) G_gen = 0 := by
    rw [ecMul_sub G_gen hord, hab, sub_self]
  exact sub_eq_zero.mp ((ecMul_eq_zero_iff G_gen hord hG (a - b)).mp hsub)

theorem ecMul_eq_iff (G_gen : G) (hord : n • G_gen = 0) (hG : G_gen ≠ 0) (a b : ZMod n) :
    ecMul a G_gen = ecMul b G_gen ↔ a = b :=
  ⟨fun h => ecMul_injective G_gen hord hG h, fun h => by rw [h]⟩

/-- **Prime-order linear inversion**: from `[d]Q = [c]G_gen` with `d ≠ 0` and BOTH
`n • G_gen = 0` and `n • Q = 0`, we constructively recover `[c / d]G_gen = Q`. -/
theorem ecMul_solve_of_ord (G_gen Q : G) (hordG : n • G_gen = 0) (hordQ : n • Q = 0)
    (c d : ZMod n) (hd : d ≠ 0) (heq : ecMul d Q = ecMul c G_gen) :
    ecMul (c / d) G_gen = Q := by
  have h1 : ecMul d⁻¹ (ecMul d Q) = ecMul d⁻¹ (ecMul c G_gen) := congrArg (ecMul d⁻¹) heq
  rw [← ecMul_mul Q hordQ, inv_mul_cancel₀ hd, ecMul_one] at h1
  rw [← ecMul_mul G_gen hordG, mul_comm d⁻¹ c, ← div_eq_mul_inv] at h1
  exact h1.symm

end PrimeOrderGroup

/-! ## 2. ECDSA Signing, Verification Completeness, and Sign Malleability -/

section ECDSACore

variable {n : ℕ} [Fact (Nat.Prime n)]
variable {G : Type*} [AddCommGroup G]

/-- **ECDSA verification point**: `R_ver = [z * s⁻¹]G_gen + [r * s⁻¹]Q`. -/
def ecdsaVerPoint (G_gen Q : G) (z r s : ZMod n) : G :=
  ecMul (z * s⁻¹) G_gen + ecMul (r * s⁻¹) Q

/-- **ECDSA verification predicate** over `ZMod n` with `x`-coordinate map `xCoord : G → ZMod n`:
`r ≠ 0`, `s ≠ 0`, and `xCoord ([z * s⁻¹]G_gen + [r * s⁻¹]Q) = r`. -/
def ecdsaVerify (G_gen : G) (xCoord : G → ZMod n) (Q : G) (z r s : ZMod n) : Prop :=
  r ≠ 0 ∧ s ≠ 0 ∧ xCoord (ecdsaVerPoint G_gen Q z r s) = r

/-- **Signing-point identity**: for `Q = [x]G_gen`, nonce `k ≠ 0`, and `s = k⁻¹ * (z + r * x) ≠ 0`,
the verifier's recomputed point `ecdsaVerPoint G_gen Q z r s` equals `[k]G_gen` identically. -/
theorem ecdsa_signing_point_eq (G_gen : G) (hordG : n • G_gen = 0)
    (x k z r : ZMod n) (hk : k ≠ 0) (hs : k⁻¹ * (z + r * x) ≠ 0) :
    ecdsaVerPoint G_gen (ecMul x G_gen) z r (k⁻¹ * (z + r * x)) = ecMul k G_gen := by
  unfold ecdsaVerPoint
  rw [← ecMul_mul G_gen hordG, ← ecMul_add G_gen hordG]
  have hsc : z * (k⁻¹ * (z + r * x))⁻¹ + r * (k⁻¹ * (z + r * x))⁻¹ * x = k := by
    have hzx : z + r * x ≠ 0 := by
      intro h0
      apply hs
      rw [h0, mul_zero]
    field_simp [hk, hzx]
  rw [hsc]

/-- **ECDSA completeness**: honest signing `(r, s)` with `r = xCoord ([k]G_gen) ≠ 0` and
`s = k⁻¹ * (z + r * x) ≠ 0` always passes `ecdsaVerify`. -/
theorem ecdsa_completeness (G_gen : G) (hordG : n • G_gen = 0) (xCoord : G → ZMod n)
    (x k z : ZMod n) (hk : k ≠ 0)
    (hr : xCoord (ecMul k G_gen) ≠ 0)
    (hs : k⁻¹ * (z + xCoord (ecMul k G_gen) * x) ≠ 0) :
    ecdsaVerify G_gen xCoord (ecMul x G_gen) z
      (xCoord (ecMul k G_gen)) (k⁻¹ * (z + xCoord (ecMul k G_gen) * x)) := by
  refine ⟨hr, hs, ?_⟩
  rw [ecdsa_signing_point_eq G_gen hordG x k z (xCoord (ecMul k G_gen)) hk hs]

/-- **ECDSA `s`-malleability**: when `xCoord (-P) = xCoord P` for all curve points `P`,
any valid signature `(r, s)` implies `(r, -s)` is also valid on the same `(Q, z)` because its
verification point is `-ecdsaVerPoint G_gen Q z r s`. -/
theorem ecdsa_verPoint_neg_s (G_gen Q : G) (hordG : n • G_gen = 0) (hordQ : n • Q = 0)
    (z r s : ZMod n) :
    ecdsaVerPoint G_gen Q z r (-s) = -(ecdsaVerPoint G_gen Q z r s) := by
  unfold ecdsaVerPoint
  rw [inv_neg, mul_neg, mul_neg, ecMul_neg G_gen hordG, ecMul_neg Q hordQ, neg_add]

theorem ecdsa_malleability (G_gen Q : G) (hordG : n • G_gen = 0) (hordQ : n • Q = 0)
    (xCoord : G → ZMod n) (hxneg : ∀ P : G, xCoord (-P) = xCoord P)
    (z r s : ZMod n) (hv : ecdsaVerify G_gen xCoord Q z r s) :
    ecdsaVerify G_gen xCoord Q z r (-s) := by
  refine ⟨hv.1, neg_ne_zero.mpr hv.2.1, ?_⟩
  rw [ecdsa_verPoint_neg_s G_gen Q hordG hordQ, hxneg, hv.2.2]

end ECDSACore

/-! ## 3. Exact Nonce-Reuse Key Recovery, Degenerate Cases, and Two-Signature Extraction -/

section NonceReuseAndExtraction

variable {n : ℕ} [Fact (Nat.Prime n)]
variable {G : Type*} [AddCommGroup G]

/-- **Degenerate case under identical nonce `k`**: for the same nonzero nonce `k` and distinct
message hashes `z₁ ≠ z₂`, `s₁ = s₂` is impossible (`s₁ ≠ s₂`). -/
theorem ecdsa_nonce_reuse_s_ne (x k r z₁ z₂ : ZMod n) (hk : k ≠ 0) (hz : z₁ ≠ z₂) :
    k⁻¹ * (z₁ + r * x) ≠ k⁻¹ * (z₂ + r * x) := by
  intro heq
  have h1 : k * (k⁻¹ * (z₁ + r * x)) = k * (k⁻¹ * (z₂ + r * x)) := congrArg (k * ·) heq
  rw [← mul_assoc, ← mul_assoc, mul_inv_cancel₀ hk, one_mul, one_mul] at h1
  exact hz (add_right_cancel h1)

/-- **Exact nonce recovery** from two ECDSA signatures sharing the same nonce `k ≠ 0` on
distinct messages `z₁ ≠ z₂`: `k = (z₁ - z₂) / (s₁ - s₂)`. -/
theorem ecdsa_nonce_reuse_k_recovery (x k r z₁ z₂ s₁ s₂ : ZMod n)
    (hk : k ≠ 0) (hs₁ : s₁ = k⁻¹ * (z₁ + r * x)) (hs₂ : s₂ = k⁻¹ * (z₂ + r * x))
    (hsne : s₁ ≠ s₂) :
    (z₁ - z₂) / (s₁ - s₂) = k := by
  have hden : s₁ - s₂ ≠ 0 := sub_ne_zero.mpr hsne
  have h1 : k * s₁ = z₁ + r * x := by
    rw [hs₁, ← mul_assoc, mul_inv_cancel₀ hk, one_mul]
  have h2 : k * s₂ = z₂ + r * x := by
    rw [hs₂, ← mul_assoc, mul_inv_cancel₀ hk, one_mul]
  have hdiff : k * (s₁ - s₂) = z₁ - z₂ := by linear_combination h1 - h2
  exact (eq_div_of_mul_eq hden hdiff).symm

/-- **Exact private-key recovery under nonce reuse**: two ECDSA signatures `(r, s₁)` on `z₁`
and `(r, s₂)` on `z₂` sharing nonce `k ≠ 0` (`r ≠ 0`, `s₁ ≠ s₂`) recover the private key exactly:
`x = (s₁ * z₂ - s₂ * z₁) / (r * (s₂ - s₁))`. -/
theorem ecdsa_nonce_reuse_key_recovery (x k r z₁ z₂ s₁ s₂ : ZMod n)
    (hk : k ≠ 0) (hr : r ≠ 0)
    (hs₁ : s₁ = k⁻¹ * (z₁ + r * x)) (hs₂ : s₂ = k⁻¹ * (z₂ + r * x))
    (hsne : s₁ ≠ s₂) :
    (s₁ * z₂ - s₂ * z₁) / (r * (s₂ - s₁)) = x := by
  have hden : r * (s₂ - s₁) ≠ 0 := mul_ne_zero hr (sub_ne_zero.mpr hsne.symm)
  have h1 : k * s₁ = z₁ + r * x := by
    rw [hs₁, ← mul_assoc, mul_inv_cancel₀ hk, one_mul]
  have h2 : k * s₂ = z₂ + r * x := by
    rw [hs₂, ← mul_assoc, mul_inv_cancel₀ hk, one_mul]
  have hlin : x * (r * (s₂ - s₁)) = s₁ * z₂ - s₂ * z₁ := by
    linear_combination s₁ * h2 - s₂ * h1
  exact (eq_div_of_mul_eq hden hlin).symm

/-- **Combined same-nonce recovery theorem**: from `k ≠ 0`, `r ≠ 0`, `z₁ ≠ z₂`, and the two
signing equations, automatically deduces `s₁ ≠ s₂` and recovers BOTH `k` and `x`. -/
theorem ecdsa_nonce_reuse_full (x k r z₁ z₂ s₁ s₂ : ZMod n)
    (hk : k ≠ 0) (hr : r ≠ 0) (hz : z₁ ≠ z₂)
    (hs₁ : s₁ = k⁻¹ * (z₁ + r * x)) (hs₂ : s₂ = k⁻¹ * (z₂ + r * x)) :
    s₁ ≠ s₂ ∧
    (z₁ - z₂) / (s₁ - s₂) = k ∧
    (s₁ * z₂ - s₂ * z₁) / (r * (s₂ - s₁)) = x := by
  have hsne : s₁ ≠ s₂ := by
    rw [hs₁, hs₂]
    exact ecdsa_nonce_reuse_s_ne x k r z₁ z₂ hk hz
  exact ⟨hsne,
    ecdsa_nonce_reuse_k_recovery x k r z₁ z₂ s₁ s₂ hk hs₁ hs₂ hsne,
    ecdsa_nonce_reuse_key_recovery x k r z₁ z₂ s₁ s₂ hk hr hs₁ hs₂ hsne⟩

/-- **Point-level degenerate impossibility**: if two verification points coincide
(`ecdsaVerPoint G_gen Q z₁ r s₁ = ecdsaVerPoint G_gen Q z₂ r s₂`) with `s₁ = s₂ ≠ 0`, then
`z₁ = z₂` (so `s₁ = s₂` with `z₁ ≠ z₂` is impossible for identical verification point `R`). -/
theorem ecdsa_two_sig_same_point_s_ne (G_gen Q : G) (hordG : n • G_gen = 0) (hG : G_gen ≠ 0)
    (r z₁ z₂ s₁ s₂ : ZMod n) (hs₁ : s₁ ≠ 0) (hz : z₁ ≠ z₂)
    (hpt : ecdsaVerPoint G_gen Q z₁ r s₁ = ecdsaVerPoint G_gen Q z₂ r s₂) :
    s₁ ≠ s₂ := by
  intro hseq
  subst hseq
  unfold ecdsaVerPoint at hpt
  have hGeq : ecMul (z₁ * s₁⁻¹) G_gen = ecMul (z₂ * s₁⁻¹) G_gen := add_right_cancel hpt
  have hmul : z₁ * s₁⁻¹ = z₂ * s₁⁻¹ := ecMul_injective G_gen hordG hG hGeq
  exact hz (mul_right_cancel₀ (inv_ne_zero hs₁) hmul)

/-- **Exact point-level two-signature ECDLP extraction (general forked transcripts)**:
if two verification points coincide (`ecdsaVerPoint G_gen Q z₁ r₁ s₁ = ecdsaVerPoint G_gen Q z₂ r₂ s₂`)
with `n • G_gen = 0`, `n • Q = 0`, `s₁ ≠ 0`, `s₂ ≠ 0`, and `r₁ * s₂ ≠ r₂ * s₁`, then
`x* = (s₁ * z₂ - s₂ * z₁) / (r₁ * s₂ - r₂ * s₁)` satisfies `[x*]G_gen = Q`.
Specializes at `r₁ = r₂ = r` directly to `(s₁ * z₂ - s₂ * z₁) / (r * (s₂ - s₁))`. -/
theorem ecdsa_two_sig_point_extract (G_gen Q : G) (hordG : n • G_gen = 0) (hordQ : n • Q = 0)
    (z₁ r₁ s₁ z₂ r₂ s₂ : ZMod n) (hs₁ : s₁ ≠ 0) (hs₂ : s₂ ≠ 0)
    (hdet : r₁ * s₂ ≠ r₂ * s₁)
    (hpt : ecdsaVerPoint G_gen Q z₁ r₁ s₁ = ecdsaVerPoint G_gen Q z₂ r₂ s₂) :
    ecMul ((s₁ * z₂ - s₂ * z₁) / (r₁ * s₂ - r₂ * s₁)) G_gen = Q := by
  unfold ecdsaVerPoint at hpt
  -- Subtract the two verification equations: [r₁*s₁⁻¹ - r₂*s₂⁻¹]Q = [z₂*s₂⁻¹ - z₁*s₁⁻¹]G_gen
  have hsub : ecMul (r₁ * s₁⁻¹ - r₂ * s₂⁻¹) Q = ecMul (z₂ * s₂⁻¹ - z₁ * s₁⁻¹) G_gen := by
    rw [ecMul_sub Q hordQ, ecMul_sub G_gen hordG]
    calc ecMul (r₁ * s₁⁻¹) Q - ecMul (r₂ * s₂⁻¹) Q
        = (ecMul (z₂ * s₂⁻¹) G_gen - ecMul (z₁ * s₁⁻¹) G_gen) +
          ((ecMul (z₁ * s₁⁻¹) G_gen + ecMul (r₁ * s₁⁻¹) Q) -
           (ecMul (z₂ * s₂⁻¹) G_gen + ecMul (r₂ * s₂⁻¹) Q)) := by abel
      _ = ecMul (z₂ * s₂⁻¹) G_gen - ecMul (z₁ * s₁⁻¹) G_gen := by rw [hpt, sub_self, add_zero]
  have hd : r₁ * s₁⁻¹ - r₂ * s₂⁻¹ ≠ 0 := by
    intro h0
    apply hdet
    have hmul : (r₁ * s₁⁻¹ - r₂ * s₂⁻¹) * (s₁ * s₂) = 0 := by rw [h0, zero_mul]
    have h1 : r₁ * s₂ - r₂ * s₁ = 0 := by
      have : (r₁ * s₁⁻¹ - r₂ * s₂⁻¹) * (s₁ * s₂) = r₁ * s₂ - r₂ * s₁ := by
        field_simp [hs₁, hs₂]
      rw [← this]
      exact hmul
    exact sub_eq_zero.mp h1
  have hsol := ecMul_solve_of_ord G_gen Q hordG hordQ
    (z₂ * s₂⁻¹ - z₁ * s₁⁻¹) (r₁ * s₁⁻¹ - r₂ * s₂⁻¹) hd hsub
  have hratio : (z₂ * s₂⁻¹ - z₁ * s₁⁻¹) / (r₁ * s₁⁻¹ - r₂ * s₂⁻¹) =
      (s₁ * z₂ - s₂ * z₁) / (r₁ * s₂ - r₂ * s₁) := by
    have hdet' : r₁ * s₂ - r₂ * s₁ ≠ 0 := sub_ne_zero.mpr hdet
    field_simp [hs₁, hs₂, hd, hdet']
  rw [hratio] at hsol
  exact hsol

/-- **Forked-transcript extraction at shared `r` (`z₁ ≠ z₂`)**: if two signatures share the same
verification point `R` and the same `r ≠ 0` on distinct forked digests `z₁ ≠ z₂`, then `s₁ ≠ s₂`
automatically and `x* = (s₁ * z₂ - s₂ * z₁) / (r * (s₂ - s₁))` solves `[x*]G_gen = Q`. -/
theorem ecdsa_forked_transcript_extract (G_gen Q : G) (hordG : n • G_gen = 0) (hG : G_gen ≠ 0)
    (hordQ : n • Q = 0) (r z₁ s₁ z₂ s₂ : ZMod n)
    (hr : r ≠ 0) (hs₁ : s₁ ≠ 0) (hs₂ : s₂ ≠ 0) (hz : z₁ ≠ z₂)
    (hpt : ecdsaVerPoint G_gen Q z₁ r s₁ = ecdsaVerPoint G_gen Q z₂ r s₂) :
    s₁ ≠ s₂ ∧ ecMul ((s₁ * z₂ - s₂ * z₁) / (r * (s₂ - s₁))) G_gen = Q := by
  have hsne : s₁ ≠ s₂ := ecdsa_two_sig_same_point_s_ne G_gen Q hordG hG r z₁ z₂ s₁ s₂ hs₁ hz hpt
  have hdet : r * s₂ ≠ r * s₁ := fun h => hsne (mul_left_cancel₀ hr h).symm
  have hex := ecdsa_two_sig_point_extract G_gen Q hordG hordQ z₁ r s₁ z₂ r s₂ hs₁ hs₂ hdet hpt
  have hrew : r * s₂ - r * s₁ = r * (s₂ - s₁) := by ring
  rw [hrew] at hex
  exact ⟨hsne, hex⟩

/-- **Negated-nonce (`k₂ = -k₁`, same `r` via `x(-R) = x(R)`) key recovery**: when two signatures
have opposite verification points `R₂ = -R₁` (equivalently `s₁ = k⁻¹*(z₁ + r*x)` and
`s₂ = (-k)⁻¹*(z₂ + r*x)`), `s₁ + s₂ ≠ 0` holds whenever `z₁ ≠ z₂`, and we recover
`x = -(s₁ * z₂ + s₂ * z₁) / (r * (s₁ + s₂))`. This explicitly handles the **`s₁ = s₂` degenerate
case** (when `2 ≠ 0` in `ZMod n`), simplifying to `x = -(z₁ + z₂) / (2 * r)`! -/
theorem ecdsa_negated_nonce_point_extract (G_gen Q : G) (hordG : n • G_gen = 0) (hG : G_gen ≠ 0)
    (hordQ : n • Q = 0) (r z₁ s₁ z₂ s₂ : ZMod n)
    (hr : r ≠ 0) (hs₁ : s₁ ≠ 0) (hs₂ : s₂ ≠ 0) (hz : z₁ ≠ z₂)
    (hneg : ecdsaVerPoint G_gen Q z₁ r s₁ = -(ecdsaVerPoint G_gen Q z₂ r s₂)) :
    s₁ + s₂ ≠ 0 ∧ ecMul (-(s₁ * z₂ + s₂ * z₁) / (r * (s₁ + s₂))) G_gen = Q := by
  have hpt : ecdsaVerPoint G_gen Q z₁ r s₁ = ecdsaVerPoint G_gen Q z₂ r (-s₂) := by
    rw [ecdsa_verPoint_neg_s G_gen Q hordG hordQ, hneg]
  have hsne_neg : s₁ ≠ -s₂ :=
    ecdsa_two_sig_same_point_s_ne G_gen Q hordG hG r z₁ z₂ s₁ (-s₂) hs₁ hz hpt
  have hsum_ne : s₁ + s₂ ≠ 0 := by
    intro h0
    exact hsne_neg (eq_neg_of_add_eq_zero_left h0)
  have hdet : r * (-s₂) ≠ r * s₁ := by
    intro h
    have h1 : -s₂ = s₁ := mul_left_cancel₀ hr h
    exact hsne_neg h1.symm
  have hex := ecdsa_two_sig_point_extract G_gen Q hordG hordQ z₁ r s₁ z₂ r (-s₂)
    hs₁ (neg_ne_zero.mpr hs₂) hdet hpt
  have hsimp : (s₁ * z₂ - (-s₂) * z₁) / (r * (-s₂) - r * s₁) =
      -(s₁ * z₂ + s₂ * z₁) / (r * (s₁ + s₂)) := by
    have h1 : r * (-s₂) - r * s₁ ≠ 0 := sub_ne_zero.mpr hdet
    have h2 : r * (s₁ + s₂) ≠ 0 := mul_ne_zero hr hsum_ne
    field_simp [h1, h2]
    ring
  rw [hsimp] at hex
  exact ⟨hsum_ne, hex⟩

/-- **Exact `s₁ = s₂` degenerate case under negated nonce (`R₂ = -R₁`)**: for any odd prime `n`
(`(2 : ZMod n) ≠ 0`), two valid signatures `(r, s)` on `z₁` and `(r, s)` on `z₂` (`z₁ ≠ z₂`)
with opposite verification points `R₁ = -R₂` recover the private key cleanly as
`x = -(z₁ + z₂) / (2 * r)`. -/
theorem ecdsa_negated_nonce_degenerate_s_eq (G_gen Q : G) (hordG : n • G_gen = 0) (hG : G_gen ≠ 0)
    (hordQ : n • Q = 0) (h2 : (2 : ZMod n) ≠ 0) (r z₁ z₂ s : ZMod n)
    (hr : r ≠ 0) (hs : s ≠ 0) (hz : z₁ ≠ z₂)
    (hneg : ecdsaVerPoint G_gen Q z₁ r s = -(ecdsaVerPoint G_gen Q z₂ r s)) :
    ecMul (-(z₁ + z₂) / (2 * r)) G_gen = Q := by
  have hex := (ecdsa_negated_nonce_point_extract G_gen Q hordG hG hordQ r z₁ s z₂ s hr hs hs hz hneg).2
  have hsimp : -(s * z₂ + s * z₁) / (r * (s + s)) = -(z₁ + z₂) / (2 * r) := by
    have hss : s + s = 2 * s := by ring
    rw [hss]
    field_simp [hs, hr, h2]
    ring
  rw [hsimp] at hex
  exact hex

/-- **Complete same-`r` two-signature dichotomy**: whenever two signatures `(r, s₁)` on `z₁` and
`(r, s₂)` on `z₂` (`z₁ ≠ z₂`) share an `x`-coordinate on an elliptic curve (`R₁ = R₂ ∨ R₁ = -R₂`),
either the same-nonce formula or the negated-nonce formula extracts the exact private key `Q`. -/
theorem ecdsa_same_r_two_sig_dichotomy (G_gen Q : G) (hordG : n • G_gen = 0) (hG : G_gen ≠ 0)
    (hordQ : n • Q = 0) (r z₁ s₁ z₂ s₂ : ZMod n)
    (hr : r ≠ 0) (hs₁ : s₁ ≠ 0) (hs₂ : s₂ ≠ 0) (hz : z₁ ≠ z₂)
    (hsameX : ecdsaVerPoint G_gen Q z₁ r s₁ = ecdsaVerPoint G_gen Q z₂ r s₂ ∨
              ecdsaVerPoint G_gen Q z₁ r s₁ = -(ecdsaVerPoint G_gen Q z₂ r s₂)) :
    (s₁ ≠ s₂ ∧ ecMul ((s₁ * z₂ - s₂ * z₁) / (r * (s₂ - s₁))) G_gen = Q) ∨
    (s₁ + s₂ ≠ 0 ∧ ecMul (-(s₁ * z₂ + s₂ * z₁) / (r * (s₁ + s₂))) G_gen = Q) := by
  rcases hsameX with hpos | hneg
  · exact Or.inl (ecdsa_forked_transcript_extract G_gen Q hordG hG hordQ r z₁ s₁ z₂ s₂ hr hs₁ hs₂ hz hpos)
  · exact Or.inr (ecdsa_negated_nonce_point_extract G_gen Q hordG hG hordQ r z₁ s₁ z₂ s₂ hr hs₁ hs₂ hz hneg)

end NonceReuseAndExtraction

/-! ## 4. AGM ECDSA-to-ECDLP Reduction: Degree `≤ 2` Polynomial & Exact `≤ 2` Root Bound -/

section AGMECDLPReduction

variable {n : ℕ} [Fact (Nat.Prime n)]
variable {G : Type*} [AddCommGroup G]

/-- **Multi-oracle AGM linear-combination collapse**: any group element `R` output by an algebraic
adversary as a linear combination of `G_gen`, `Q = [x]G_gen`, and `m` oracle points
`H i = [u i]G_gen + [v i]Q` collapses to `[α]G_gen + [β]Q` with explicitly computable scalars
`α = c_G + ∑ c_H i * u i` and `β = c_Q + ∑ c_H i * v i`. -/
theorem agm_linear_comb_collapse {m : ℕ} (G_gen : G) (hordG : n • G_gen = 0)
    (x c_G c_Q : ZMod n) (u v c_H : Fin m → ZMod n) :
    ecMul c_G G_gen + ecMul c_Q (ecMul x G_gen) +
      ∑ i : Fin m, ecMul (c_H i) (ecMul (u i) G_gen + ecMul (v i) (ecMul x G_gen)) =
    ecMul ((c_G + ∑ i : Fin m, c_H i * u i) + (c_Q + ∑ i : Fin m, c_H i * v i) * x) G_gen := by
  have hterm : ∀ i : Fin m,
      ecMul (c_H i) (ecMul (u i) G_gen + ecMul (v i) (ecMul x G_gen)) =
      ecMul (c_H i * u i + c_H i * v i * x) G_gen := by
    intro i
    rw [← ecMul_mul G_gen hordG, ← ecMul_add G_gen hordG, ← ecMul_mul G_gen hordG]
    congr 1
    ring
  simp_rw [hterm]
  rw [← ecMul_sum Finset.univ G_gen hordG, ← ecMul_mul G_gen hordG,
      ← ecMul_add G_gen hordG, ← ecMul_add G_gen hordG]
  congr 1
  rw [Finset.sum_add_distrib, ← Finset.sum_mul]
  ring

/-- Quadratic AGM polynomial `c₂ X² + c₁ X + c₀` over `ZMod n`. -/
noncomputable def agmPoly (c₂ c₁ c₀ : ZMod n) : Polynomial (ZMod n) :=
  C c₂ * X ^ 2 + C c₁ * X + C c₀

theorem agmPoly_eval (c₂ c₁ c₀ x : ZMod n) :
    (agmPoly c₂ c₁ c₀).eval x = c₂ * x ^ 2 + c₁ * x + c₀ := by
  simp [agmPoly]

theorem agmPoly_coeff_zero (c₂ c₁ c₀ : ZMod n) : (agmPoly c₂ c₁ c₀).coeff 0 = c₀ := by
  simp [agmPoly, coeff_X]

theorem agmPoly_coeff_one (c₂ c₁ c₀ : ZMod n) : (agmPoly c₂ c₁ c₀).coeff 1 = c₁ := by
  simp [agmPoly]

theorem agmPoly_coeff_two (c₂ c₁ c₀ : ZMod n) : (agmPoly c₂ c₁ c₀).coeff 2 = c₂ := by
  simp [agmPoly]

/-- **Degree bound `≤ 2`** for `agmPoly c₂ c₁ c₀`. -/
theorem agmPoly_natDegree_le_two (c₂ c₁ c₀ : ZMod n) :
    (agmPoly c₂ c₁ c₀).natDegree ≤ 2 := by
  unfold agmPoly
  refine le_trans (Polynomial.natDegree_add_le _ _) ?_
  refine max_le ?_ (by simp)
  refine le_trans (Polynomial.natDegree_add_le _ _) ?_
  refine max_le ?_ ?_
  · exact le_trans (Polynomial.natDegree_mul_le) (by simp)
  · exact le_trans (Polynomial.natDegree_mul_le) (by simp)

/-- **Nonzero criterion**: if at least one of `c₂, c₁, c₀` is nonzero, then `agmPoly c₂ c₁ c₀ ≠ 0`. -/
theorem agmPoly_ne_zero (c₂ c₁ c₀ : ZMod n) (h : c₂ ≠ 0 ∨ c₁ ≠ 0 ∨ c₀ ≠ 0) :
    agmPoly c₂ c₁ c₀ ≠ 0 := by
  intro h0
  rcases h with h2 | h1 | h0'
  · exact h2 (by rw [← agmPoly_coeff_two c₂ c₁ c₀, h0, coeff_zero])
  · exact h1 (by rw [← agmPoly_coeff_one c₂ c₁ c₀, h0, coeff_zero])
  · exact h0' (by rw [← agmPoly_coeff_zero c₂ c₁ c₀, h0, coeff_zero])

/-- **Multiset root bound (`≤ 2` roots)** for any nonzero `agmPoly c₂ c₁ c₀`. -/
theorem agmPoly_roots_card_le_two (c₂ c₁ c₀ : ZMod n) :
    (agmPoly c₂ c₁ c₀).roots.card ≤ 2 :=
  le_trans (Polynomial.card_roots' _) (agmPoly_natDegree_le_two c₂ c₁ c₀)

/-- **Finite-set root count bound (`≤ 2` roots in `ZMod n`)**: whenever `agmPoly c₂ c₁ c₀ ≠ 0`,
at most `2` field elements `x ∈ ZMod n` satisfy `c₂ * x² + c₁ * x + c₀ = 0`. -/
theorem agmPoly_finset_roots_card_le_two (c₂ c₁ c₀ : ZMod n)
    (hnz : c₂ ≠ 0 ∨ c₁ ≠ 0 ∨ c₀ ≠ 0) :
    (Finset.univ.filter (fun x : ZMod n => c₂ * x ^ 2 + c₁ * x + c₀ = 0)).card ≤ 2 := by
  have hp : agmPoly c₂ c₁ c₀ ≠ 0 := agmPoly_ne_zero c₂ c₁ c₀ hnz
  have hsub : Finset.univ.filter (fun x : ZMod n => c₂ * x ^ 2 + c₁ * x + c₀ = 0) ⊆
      (agmPoly c₂ c₁ c₀).roots.toFinset := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hp, Polynomial.IsRoot.def, agmPoly_eval]
    exact hx
  exact le_trans (Finset.card_le_card hsub)
    (le_trans (Multiset.toFinset_card_le _) (agmPoly_roots_card_le_two c₂ c₁ c₀))

/-- **Exact rational root-density bound (`≤ 2 / n`)** over uniform `x ∈ ZMod n`. -/
theorem agmPoly_root_prob_le_two_div_n (c₂ c₁ c₀ : ZMod n)
    (hnz : c₂ ≠ 0 ∨ c₁ ≠ 0 ∨ c₀ ≠ 0) :
    ((Finset.univ.filter (fun x : ZMod n => c₂ * x ^ 2 + c₁ * x + c₀ = 0)).card : ℚ) / (n : ℚ) ≤
      2 / (n : ℚ) := by
  have hnpos : (0 : ℚ) < (n : ℚ) := Nat.cast_pos.mpr (Fact.out : Nat.Prime n).pos
  have hle : ((Finset.univ.filter (fun x : ZMod n => c₂ * x ^ 2 + c₁ * x + c₀ = 0)).card : ℚ) ≤ 2 := by
    exact_mod_cast agmPoly_finset_roots_card_le_two c₂ c₁ c₀ hnz
  exact div_le_div_of_nonneg_right hle (le_of_lt hnpos)

/-- **Unique ECDLP candidate filtering from the `≤ 2` polynomial roots**: if the target secret `x`
is a root of a nonzero `agmPoly c₂ c₁ c₀`, then the candidate set `S = (agmPoly c₂ c₁ c₀).roots.toFinset`
has `S.card ≤ 2`, contains `x`, and `[y]G_gen = [x]G_gen ↔ y = x` uniquely pins down `x`. -/
theorem agm_ecdsa_candidate_extract (G_gen : G) (hordG : n • G_gen = 0) (hG : G_gen ≠ 0)
    (c₂ c₁ c₀ x : ZMod n) (hnz : c₂ ≠ 0 ∨ c₁ ≠ 0 ∨ c₀ ≠ 0)
    (hroot : c₂ * x ^ 2 + c₁ * x + c₀ = 0) :
    let S := (agmPoly c₂ c₁ c₀).roots.toFinset
    S.card ≤ 2 ∧ x ∈ S ∧ (∀ y ∈ S, ecMul y G_gen = ecMul x G_gen ↔ y = x) := by
  intro S
  have hp : agmPoly c₂ c₁ c₀ ≠ 0 := agmPoly_ne_zero c₂ c₁ c₀ hnz
  refine ⟨le_trans (Multiset.toFinset_card_le _) (agmPoly_roots_card_le_two c₂ c₁ c₀), ?_, ?_⟩
  · rw [Multiset.mem_toFinset, Polynomial.mem_roots hp, Polynomial.IsRoot.def, agmPoly_eval]
    exact hroot
  · intro y _
    exact ecMul_eq_iff G_gen hordG hG y x

/-- **Direct AGM ECDSA linear reduction (`degree ≤ 1 ≤ 2`)**: if an algebraic forger outputs
`(r, s)` with verification point `R = [α]G_gen + [β]Q` (`Q = [x]G_gen`), then `x` is a root of
`agmPoly 0 (β * s - r) (α * s - z)`. When `β * s ≠ r`, the polynomial is nonzero and extracts
`x = (z - α * s) / (β * s - r)` directly. -/
theorem agm_ecdsa_linear_poly (G_gen : G) (hordG : n • G_gen = 0) (hG : G_gen ≠ 0)
    (x z r s α β : ZMod n) (hs : s ≠ 0)
    (hrep : ecdsaVerPoint G_gen (ecMul x G_gen) z r s = ecMul α G_gen + ecMul β (ecMul x G_gen)) :
    (agmPoly 0 (β * s - r) (α * s - z)).eval x = 0 := by
  unfold ecdsaVerPoint at hrep
  rw [← ecMul_mul G_gen hordG, ← ecMul_add G_gen hordG,
      ← ecMul_mul G_gen hordG, ← ecMul_add G_gen hordG] at hrep
  have hsc : z * s⁻¹ + r * s⁻¹ * x = α + β * x := ecMul_injective G_gen hordG hG hrep
  have hmul : (z * s⁻¹ + r * s⁻¹ * x) * s = (α + β * x) * s := congrArg (· * s) hsc
  have hlhs : (z * s⁻¹ + r * s⁻¹ * x) * s = z + r * x := by field_simp [hs]
  rw [hlhs] at hmul
  rw [agmPoly_eval]
  linear_combination -hmul

theorem agm_ecdsa_linear_extract (G_gen : G) (hordG : n • G_gen = 0) (hG : G_gen ≠ 0)
    (x z r s α β : ZMod n) (hs : s ≠ 0) (hnd : β * s - r ≠ 0)
    (hrep : ecdsaVerPoint G_gen (ecMul x G_gen) z r s = ecMul α G_gen + ecMul β (ecMul x G_gen)) :
    (z - α * s) / (β * s - r) = x := by
  have hev := agm_ecdsa_linear_poly G_gen hordG hG x z r s α β hs hrep
  rw [agmPoly_eval] at hev
  have hlin : x * (β * s - r) = z - α * s := by linear_combination hev
  exact (eq_div_of_mul_eq hnd hlin).symm

/-- **Quadratic AGM ECDSA reduction (`degree ≤ 2`, `≤ 2` roots)**: when an algebraic forger's
nonce `R = [α + β * x]G_gen` (collapsed from `G_gen, Q`, and hash/signing oracle points via
`agm_linear_comb_collapse`) satisfies a bilinear/quadratic ECDSA coupling
`[s_eff]R = [z]G_gen + [r]Q` with linear effective response `s_eff = γ + δ * x`, the ECDLP secret
`x` is a root of `agmPoly (β * δ) (α * δ + β * γ - r) (α * γ - z)`, of degree `≤ 2` with at most
`2` roots in `ZMod n`, from which `[y]G_gen = Q` uniquely extracts `x`. -/
theorem agm_ecdsa_quadratic_poly (G_gen : G) (hordG : n • G_gen = 0) (hG : G_gen ≠ 0)
    (x z r α β γ δ : ZMod n)
    (hrel : ecMul (γ + δ * x) (ecMul α G_gen + ecMul β (ecMul x G_gen)) =
            ecMul z G_gen + ecMul r (ecMul x G_gen)) :
    (agmPoly (β * δ) (α * δ + β * γ - r) (α * γ - z)).eval x = 0 := by
  rw [← ecMul_mul G_gen hordG, ← ecMul_add G_gen hordG, ← ecMul_mul G_gen hordG,
      ← ecMul_mul G_gen hordG, ← ecMul_add G_gen hordG] at hrel
  have hsc : (γ + δ * x) * (α + β * x) = z + r * x := ecMul_injective G_gen hordG hG hrel
  rw [agmPoly_eval]
  linear_combination hsc

theorem agm_ecdsa_quadratic_extract (G_gen : G) (hordG : n • G_gen = 0) (hG : G_gen ≠ 0)
    (x z r α β γ δ : ZMod n)
    (hnz : β * δ ≠ 0 ∨ α * δ + β * γ - r ≠ 0 ∨ α * γ - z ≠ 0)
    (hrel : ecMul (γ + δ * x) (ecMul α G_gen + ecMul β (ecMul x G_gen)) =
            ecMul z G_gen + ecMul r (ecMul x G_gen)) :
    let p := agmPoly (β * δ) (α * δ + β * γ - r) (α * γ - z)
    p.natDegree ≤ 2 ∧
    p.roots.toFinset.card ≤ 2 ∧
    x ∈ p.roots.toFinset ∧
    (∀ y ∈ p.roots.toFinset, ecMul y G_gen = ecMul x G_gen ↔ y = x) := by
  have hev := agm_ecdsa_quadratic_poly G_gen hordG hG x z r α β γ δ hrel
  rw [agmPoly_eval] at hev
  have hcand := agm_ecdsa_candidate_extract G_gen hordG hG
    (β * δ) (α * δ + β * γ - r) (α * γ - z) x hnz hev
  exact ⟨agmPoly_natDegree_le_two _ _ _, hcand.1, hcand.2.1, hcand.2.2⟩

end AGMECDLPReduction

end ECDSANonceReuseAGMECDLP
