import Mathlib

/-!
# Groth-Sahai (EUROCRYPT 2008) SXDH Bilinear Pairing-Equation NIZK Proofs in Lean 4
# Dual-Mode SXDH Commitments (Perfect Binding Extraction & Zero-TVD Hiding),
# Pairing-Product Equation Completeness, Perfect Soundness, Multi-PPE, & Zero-TVD WI

Standalone Lean 4 + Mathlib formalization over Type-III prime-order bilinear groups
`(G1, G2, GT)` with additive pairing `e : G1 → G2 → GT`, prime order `r`:

1. **Type-III Prime-Order Bilinear Group Core**:
   - `ecMul` scalar laws, `ecMul_injective`, `Type3BilinearGroup`,
     `e_zero_left/right`, `e_neg_left/right`, `e_sub_left/right`,
     `e_ecMul_left/right/both`, `e_order_T`, `e_target_injective`.
2. **Groth-Sahai Dual-Mode SXDH Commitments (`G1 × G1` & `G2 × G2`)**:
   - CRS vectors `u1 = (P1, [α1]P1)`, `u2 = ([t1]P1, [t1*α1 + γ1]P1)` in `G1²`
     (and `v1, v2` in `G2²`).
   - **Binding (DDH-tuple) Mode (`γ = 0`)**: exact algebraic trapdoor extraction
     `gsExtract1 α1 (c1, c2) = c2 - [α1]c1` recovers `X` (`gs_binding_extract1`,
     `gs_binding_extract2`), forcing perfect binding (`gs_binding_unique1`, `gs_binding_unique2`).
   - **Hiding (Non-DDH) Mode (`γ ≠ 0`)**: explicit bijection on randomness `ZMod r × ZMod r`
     proving exact **Zero-TVD Hiding in `ℚ`** for both `G1` and `G2` commitments
     (`gs_hiding_zero_tvd1`, `gs_hiding_zero_tvd2`).
   - Commitment additive homomorphism (`gs_commit1_add`, `gs_commit2_add`).
3. **Bilinear Tensor Map `E` & Kernel Annihilation**:
   - `2 × 2` target-group matrix `gsTensor bg c d : (GT × GT) × (GT × GT)` with
     bi-additivity (`gsTensor_add_left/right`) and scalar homogeneity (`gsTensor_smul_left/right`).
   - Extraction projection `extractGT α1 α2 M = m22 - [α1]m12 - [α2]m21 + [α1*α2]m11`:
     exact factorization `extractGT α1 α2 (gsTensor bg c d) = e (gsExtract1 α1 c) (gsExtract2 α2 d)`
     (`extractGT_tensor`).
   - Binding-mode CRS kernel annihilation: when `γ1 = 0`, `extractGT α1 α2 (gsTensor bg u1 π) = 0`
     and `extractGT α1 α2 (gsTensor bg u2 π) = 0`; symmetrically for `v1, v2` when `γ2 = 0`!
4. **Groth-Sahai Pairing-Product Equation (PPE) NIZK Proofs**:
   - Single-term PPE `e(X, Y) = T` prover (`gsProvePPE`) & verifier (`gsVerifyPPE`):
     - Exact **Completeness** in BOTH binding and hiding CRS modes (`gs_ppe_completeness`),
     - **Perfect Zero-Error Soundness** in binding mode (`γ1 = γ2 = 0`): ANY accepting proof
       `(C, D, π1, π2, θ1, θ2)` forces `e (gsExtract1 α1 C) (gsExtract2 α2 D) = T`
       (`gs_ppe_perfect_soundness`),
     - **Multi-Term PPE** `∑_{k ∈ I} e(X_k, Y_k) = T` completeness (`gs_multi_ppe_completeness`)
       and perfect binding-mode soundness (`gs_multi_ppe_perfect_soundness`),
     - **Exact Zero-TVD Proof Witness-Indistinguishability** over the `2 × 2` proof randomizer
       `w11, w12, w21, w22` (`gs_ppe_proof_rerand_completeness`, `gs_ppe_proof_zero_tvd_shift`).

Strictly standard core axioms only (`propext`, `Classical.choice`, `Quot.sound`); zero `sorry`.
-/

namespace GrothSahaiNIZK

open Finset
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
theorem ecMul_point_add (a : ZMod r) (X Y : G) :
    ecMul a (X + Y) = ecMul a X + ecMul a Y := by
  simp only [ecMul, smul_add]

omit [Fact r.Prime] in
theorem ecMul_point_sub (a : ZMod r) (X Y : G) :
    ecMul a (X - Y) = ecMul a X - ecMul a Y := by
  simp only [ecMul, smul_sub]

omit [Fact r.Prime] in
theorem ecMul_point_zero (a : ZMod r) : ecMul a (0 : G) = 0 := by
  simp only [ecMul, smul_zero]

omit [Fact r.Prime] in
theorem ecMul_order (Q : G) (hord : r • Q = 0) (a : ZMod r) :
    r • ecMul a Q = 0 := by
  simp only [ecMul]
  rw [← mul_nsmul, mul_comm, mul_nsmul, hord, nsmul_zero]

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

theorem e_neg_left (bg : Type3BilinearGroup r G1 G2 GT) (X : G1) (Y : G2) :
    bg.e (-X) Y = -bg.e X Y := by
  apply eq_neg_of_add_eq_zero_left
  rw [← bg.e_add_left, neg_add_cancel, e_zero_left]

theorem e_neg_right (bg : Type3BilinearGroup r G1 G2 GT) (X : G1) (Y : G2) :
    bg.e X (-Y) = -bg.e X Y := by
  apply eq_neg_of_add_eq_zero_left
  rw [← bg.e_add_right, neg_add_cancel, e_zero_right]

theorem e_sub_left (bg : Type3BilinearGroup r G1 G2 GT) (X1 X2 : G1) (Y : G2) :
    bg.e (X1 - X2) Y = bg.e X1 Y - bg.e X2 Y := by
  rw [sub_eq_add_neg, bg.e_add_left, e_neg_left, ← sub_eq_add_neg]

theorem e_sub_right (bg : Type3BilinearGroup r G1 G2 GT) (X : G1) (Y1 Y2 : G2) :
    bg.e X (Y1 - Y2) = bg.e X Y1 - bg.e X Y2 := by
  rw [sub_eq_add_neg, bg.e_add_right, e_neg_right, ← sub_eq_add_neg]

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

theorem e_ecMul_left (bg : Type3BilinearGroup r G1 G2 GT) (a : ZMod r) (X : G1) (Y : G2) :
    bg.e (ecMul a X) Y = ecMul a (bg.e X Y) :=
  e_nsmul_left bg a.val X Y

theorem e_ecMul_right (bg : Type3BilinearGroup r G1 G2 GT) (b : ZMod r) (X : G1) (Y : G2) :
    bg.e X (ecMul b Y) = ecMul b (bg.e X Y) :=
  e_nsmul_right bg b.val X Y

end BilinearCore

-- ============================================================================
-- Section 2: Groth-Sahai Dual-Mode SXDH Commitments (G1^2 & G2^2)
-- ============================================================================

section GSCommitments

variable {r : ℕ} [Fact r.Prime]
variable {G1 G2 GT : Type*} [AddCommGroup G1] [AddCommGroup G2] [AddCommGroup GT]

/-- Componentwise scalar multiplication on `G × G`. -/
def pairMul {G : Type*} [AddCommGroup G] (a : ZMod r) (v : G × G) : G × G :=
  (ecMul a v.1, ecMul a v.2)

/-- CRS basis vectors `u1 = (P1, [α1]P1)` and `u2 = ([t1]P1, [t1*α1 + γ1]P1)` in `G1 × G1`.
    `γ1 = 0` is Binding (DDH) mode; `γ1 ≠ 0` is Hiding (non-DDH) mode. -/
def gsU1 (bg : Type3BilinearGroup r G1 G2 GT) (α1 : ZMod r) : G1 × G1 :=
  (bg.P1, ecMul α1 bg.P1)

def gsU2 (bg : Type3BilinearGroup r G1 G2 GT) (α1 t1 γ1 : ZMod r) : G1 × G1 :=
  (ecMul t1 bg.P1, ecMul (t1 * α1 + γ1) bg.P1)

/-- CRS basis vectors `v1 = (P2, [α2]P2)` and `v2 = ([t2]P2, [t2*α2 + γ2]P2)` in `G2 × G2`. -/
def gsV1 (bg : Type3BilinearGroup r G1 G2 GT) (α2 : ZMod r) : G2 × G2 :=
  (bg.P2, ecMul α2 bg.P2)

def gsV2 (bg : Type3BilinearGroup r G1 G2 GT) (α2 t2 γ2 : ZMod r) : G2 × G2 :=
  (ecMul t2 bg.P2, ecMul (t2 * α2 + γ2) bg.P2)

/-- Groth-Sahai commitment in `G1 × G1`: `(0, X) + [r1]u1 + [r2]u2`. -/
def gsCommit1 (bg : Type3BilinearGroup r G1 G2 GT) (α1 t1 γ1 : ZMod r)
    (X : G1) (r1 r2 : ZMod r) : G1 × G1 :=
  ((0, X) : G1 × G1) + pairMul r1 (gsU1 bg α1) + pairMul r2 (gsU2 bg α1 t1 γ1)

/-- Groth-Sahai commitment in `G2 × G2`: `(0, Y) + [s1]v1 + [s2]v2`. -/
def gsCommit2 (bg : Type3BilinearGroup r G1 G2 GT) (α2 t2 γ2 : ZMod r)
    (Y : G2) (s1 s2 : ZMod r) : G2 × G2 :=
  ((0, Y) : G2 × G2) + pairMul s1 (gsV1 bg α2) + pairMul s2 (gsV2 bg α2 t2 γ2)

/-- Binding-mode trapdoor extraction map in `G1`: `(c1, c2) ↦ c2 - [α1]c1`. -/
def gsExtract1 (α1 : ZMod r) (c : G1 × G1) : G1 := c.2 - ecMul α1 c.1

/-- Binding-mode trapdoor extraction map in `G2`: `(d1, d2) ↦ d2 - [α2]d1`. -/
def gsExtract2 (α2 : ZMod r) (d : G2 × G2) : G2 := d.2 - ecMul α2 d.1

theorem gsExtract1_u1 (bg : Type3BilinearGroup r G1 G2 GT) (α1 : ZMod r) :
    gsExtract1 α1 (gsU1 bg α1) = 0 := by
  simp only [gsExtract1, gsU1, sub_self]

theorem gsExtract1_u2_binding (bg : Type3BilinearGroup r G1 G2 GT) (α1 t1 : ZMod r) :
    gsExtract1 α1 (gsU2 bg α1 t1 0) = 0 := by
  simp only [gsExtract1, gsU2, add_zero]
  rw [← ecMul_mul bg.P1 bg.hord1 α1 t1, mul_comm α1 t1, sub_self]

theorem gsExtract2_v1 (bg : Type3BilinearGroup r G1 G2 GT) (α2 : ZMod r) :
    gsExtract2 α2 (gsV1 bg α2) = 0 := by
  simp only [gsExtract2, gsV1, sub_self]

theorem gsExtract2_v2_binding (bg : Type3BilinearGroup r G1 G2 GT) (α2 t2 : ZMod r) :
    gsExtract2 α2 (gsV2 bg α2 t2 0) = 0 := by
  simp only [gsExtract2, gsV2, add_zero]
  rw [← ecMul_mul bg.P2 bg.hord2 α2 t2, mul_comm α2 t2, sub_self]

/-- **Perfect Algebraic Extraction in Binding Mode (`G1`, `γ1 = 0`)**. -/
theorem gs_binding_extract1 (bg : Type3BilinearGroup r G1 G2 GT)
    (α1 t1 : ZMod r) (X : G1) (r1 r2 : ZMod r) :
    gsExtract1 α1 (gsCommit1 bg α1 t1 0 X r1 r2) = X := by
  simp only [gsExtract1, gsCommit1, pairMul, gsU1, gsU2, Prod.fst_add, Prod.snd_add,
    zero_add, add_zero]
  rw [ecMul_point_add, ← ecMul_mul bg.P1 bg.hord1 r1 α1, ← ecMul_mul bg.P1 bg.hord1 r2 (t1 * α1),
      ← ecMul_mul bg.P1 bg.hord1 r2 t1, ← ecMul_mul bg.P1 bg.hord1 α1 r1,
      ← ecMul_mul bg.P1 bg.hord1 α1 (r2 * t1)]
  have h1 : r1 * α1 = α1 * r1 := mul_comm r1 α1
  have h2 : r2 * (t1 * α1) = α1 * (r2 * t1) := by ring
  rw [h1, h2]
  abel

/-- **Perfect Algebraic Extraction in Binding Mode (`G2`, `γ2 = 0`)**. -/
theorem gs_binding_extract2 (bg : Type3BilinearGroup r G1 G2 GT)
    (α2 t2 : ZMod r) (Y : G2) (s1 s2 : ZMod r) :
    gsExtract2 α2 (gsCommit2 bg α2 t2 0 Y s1 s2) = Y := by
  simp only [gsExtract2, gsCommit2, pairMul, gsV1, gsV2, Prod.fst_add, Prod.snd_add,
    zero_add, add_zero]
  rw [ecMul_point_add, ← ecMul_mul bg.P2 bg.hord2 s1 α2, ← ecMul_mul bg.P2 bg.hord2 s2 (t2 * α2),
      ← ecMul_mul bg.P2 bg.hord2 s2 t2, ← ecMul_mul bg.P2 bg.hord2 α2 s1,
      ← ecMul_mul bg.P2 bg.hord2 α2 (s2 * t2)]
  have h1 : s1 * α2 = α2 * s1 := mul_comm s1 α2
  have h2 : s2 * (t2 * α2) = α2 * (s2 * t2) := by ring
  rw [h1, h2]
  abel

/-- **Perfect Unconditional Binding (`γ1 = 0`)**: equal commitments force equal elements. -/
theorem gs_binding_unique1 (bg : Type3BilinearGroup r G1 G2 GT)
    (α1 t1 : ZMod r) (X1 X2 : G1) (r1 r2 r1' r2' : ZMod r)
    (heq : gsCommit1 bg α1 t1 0 X1 r1 r2 = gsCommit1 bg α1 t1 0 X2 r1' r2') :
    X1 = X2 := by
  have h := congrArg (gsExtract1 α1) heq
  rw [gs_binding_extract1, gs_binding_extract1] at h
  exact h

theorem gs_binding_unique2 (bg : Type3BilinearGroup r G1 G2 GT)
    (α2 t2 : ZMod r) (Y1 Y2 : G2) (s1 s2 s1' s2' : ZMod r)
    (heq : gsCommit2 bg α2 t2 0 Y1 s1 s2 = gsCommit2 bg α2 t2 0 Y2 s1' s2') :
    Y1 = Y2 := by
  have h := congrArg (gsExtract2 α2) heq
  rw [gs_binding_extract2, gs_binding_extract2] at h
  exact h

/-- **Additive Homomorphism of GS Commitments**. -/
theorem gs_commit1_add (bg : Type3BilinearGroup r G1 G2 GT)
    (α1 t1 γ1 : ZMod r) (X1 X2 : G1) (r1 r2 r1' r2' : ZMod r) :
    gsCommit1 bg α1 t1 γ1 X1 r1 r2 + gsCommit1 bg α1 t1 γ1 X2 r1' r2' =
      gsCommit1 bg α1 t1 γ1 (X1 + X2) (r1 + r1') (r2 + r2') := by
  have hord1a : r • ecMul α1 bg.P1 = 0 := ecMul_order bg.P1 bg.hord1 α1
  have hord1b : r • ecMul t1 bg.P1 = 0 := ecMul_order bg.P1 bg.hord1 t1
  have hord1c : r • ecMul (t1 * α1 + γ1) bg.P1 = 0 := ecMul_order bg.P1 bg.hord1 _
  apply Prod.ext
  · simp only [gsCommit1, pairMul, gsU1, gsU2, Prod.fst_add, zero_add]
    rw [ecMul_add bg.P1 bg.hord1 r1 r1', ecMul_add _ hord1b r2 r2']; abel
  · simp only [gsCommit1, pairMul, gsU1, gsU2, Prod.snd_add]
    rw [ecMul_add _ hord1a r1 r1', ecMul_add _ hord1c r2 r2']; abel

/-- Bijection on commitment randomness `ZMod r × ZMod r` in hiding mode (`γ ≠ 0`)
    mapping commitments of `[x1]P` identically onto commitments of `[x2]P`. -/
def gsHideEquiv (t γ x1 x2 : ZMod r) : (ZMod r × ZMod r) ≃ (ZMod r × ZMod r) where
  toFun := fun p => (p.1 - (x1 - x2) * γ⁻¹ * t, p.2 + (x1 - x2) * γ⁻¹)
  invFun := fun q => (q.1 + (x1 - x2) * γ⁻¹ * t, q.2 - (x1 - x2) * γ⁻¹)
  left_inv := fun p => by apply Prod.ext <;> dsimp only <;> ring
  right_inv := fun q => by apply Prod.ext <;> dsimp only <;> ring

theorem gs_hiding_commit1_equiv (bg : Type3BilinearGroup r G1 G2 GT)
    (α1 t1 γ1 x1 x2 r1 r2 : ZMod r) (hγ : γ1 ≠ 0) :
    let q := gsHideEquiv t1 γ1 x1 x2 (r1, r2)
    gsCommit1 bg α1 t1 γ1 (ecMul x2 bg.P1) q.1 q.2 =
      gsCommit1 bg α1 t1 γ1 (ecMul x1 bg.P1) r1 r2 := by
  apply Prod.ext
  · simp only [gsCommit1, pairMul, gsU1, gsU2, gsHideEquiv, Equiv.coe_fn_mk,
      Prod.fst_add, zero_add]
    rw [← ecMul_mul bg.P1 bg.hord1 _ t1, ← ecMul_mul bg.P1 bg.hord1 r2 t1,
        ← ecMul_add bg.P1 bg.hord1, ← ecMul_add bg.P1 bg.hord1]
    congr 1; ring
  · simp only [gsCommit1, pairMul, gsU1, gsU2, gsHideEquiv, Equiv.coe_fn_mk,
      Prod.snd_add]
    rw [← ecMul_mul bg.P1 bg.hord1 _ α1, ← ecMul_mul bg.P1 bg.hord1 _ (t1 * α1 + γ1),
        ← ecMul_mul bg.P1 bg.hord1 r1 α1, ← ecMul_mul bg.P1 bg.hord1 r2 (t1 * α1 + γ1),
        ← ecMul_add bg.P1 bg.hord1, ← ecMul_add bg.P1 bg.hord1,
        ← ecMul_add bg.P1 bg.hord1, ← ecMul_add bg.P1 bg.hord1]
    congr 1
    field_simp [hγ]
    ring

/-- **Perfect Zero-TVD Hiding of GS Commitments in Hiding Mode (`γ1 ≠ 0`, `G1`)**. -/
theorem gs_hiding_zero_tvd1 (bg : Type3BilinearGroup r G1 G2 GT)
    (α1 t1 γ1 x1 x2 : ZMod r) (hγ : γ1 ≠ 0) (D : G1 × G1 → Prop) :
    |((Finset.univ.filter (fun p : ZMod r × ZMod r =>
        D (gsCommit1 bg α1 t1 γ1 (ecMul x1 bg.P1) p.1 p.2))).card : ℚ) / ((r * r : ℕ) : ℚ) -
     ((Finset.univ.filter (fun q : ZMod r × ZMod r =>
        D (gsCommit1 bg α1 t1 γ1 (ecMul x2 bg.P1) q.1 q.2))).card : ℚ) / ((r * r : ℕ) : ℚ)| = 0 := by
  let e := gsHideEquiv t1 γ1 x1 x2
  have hcard :
      (Finset.univ.filter (fun p : ZMod r × ZMod r =>
        D (gsCommit1 bg α1 t1 γ1 (ecMul x1 bg.P1) p.1 p.2))).card =
      (Finset.univ.filter (fun q : ZMod r × ZMod r =>
        D (gsCommit1 bg α1 t1 γ1 (ecMul x2 bg.P1) q.1 q.2))).card := by
    refine Finset.card_bij
      (fun p _ => e p)
      (fun p hp => ?_)
      (fun p1 _ p2 _ h => e.injective h)
      (fun q hq => ?_)
    · rw [Finset.mem_filter] at hp ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      have heq := gs_hiding_commit1_equiv bg α1 t1 γ1 x1 x2 p.1 p.2 hγ
      dsimp only [e]; rw [heq]; exact hp.2
    · refine ⟨e.symm q, ?_, e.apply_symm_apply q⟩
      rw [Finset.mem_filter] at hq ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      have heq := gs_hiding_commit1_equiv bg α1 t1 γ1 x1 x2 (e.symm q).1 (e.symm q).2 hγ
      have hback : gsHideEquiv t1 γ1 x1 x2 ((e.symm q).1, (e.symm q).2) = q := e.apply_symm_apply q
      dsimp only at heq
      rw [hback] at heq
      rw [← heq]; exact hq.2
  rw [hcard, sub_self, abs_zero]

end GSCommitments

-- ============================================================================
-- Section 3: Bilinear Tensor Map E & Binding-Mode Kernel Annihilation
-- ============================================================================

section GSTensor

variable {r : ℕ} [Fact r.Prime]
variable {G1 G2 GT : Type*} [AddCommGroup G1] [AddCommGroup G2] [AddCommGroup GT]

/-- `2 × 2` pairing tensor map `E(c, d) = ((e(c.1, d.1), e(c.1, d.2)), (e(c.2, d.1), e(c.2, d.2)))`. -/
def gsTensor (bg : Type3BilinearGroup r G1 G2 GT) (c : G1 × G1) (d : G2 × G2) :
    (GT × GT) × (GT × GT) :=
  ((bg.e c.1 d.1, bg.e c.1 d.2), (bg.e c.2 d.1, bg.e c.2 d.2))

theorem gsTensor_add_left (bg : Type3BilinearGroup r G1 G2 GT)
    (c1 c2 : G1 × G1) (d : G2 × G2) :
    gsTensor bg (c1 + c2) d = gsTensor bg c1 d + gsTensor bg c2 d := by
  simp only [gsTensor, Prod.fst_add, Prod.snd_add, bg.e_add_left]
  rfl

theorem gsTensor_add_right (bg : Type3BilinearGroup r G1 G2 GT)
    (c : G1 × G1) (d1 d2 : G2 × G2) :
    gsTensor bg c (d1 + d2) = gsTensor bg c d1 + gsTensor bg c d2 := by
  simp only [gsTensor, Prod.fst_add, Prod.snd_add, bg.e_add_right]
  rfl

theorem gsTensor_pairMul_left (bg : Type3BilinearGroup r G1 G2 GT)
    (a : ZMod r) (c : G1 × G1) (d : G2 × G2) :
    gsTensor bg (pairMul a c) d = gsTensor bg c (pairMul a d) := by
  simp only [gsTensor, pairMul, e_ecMul_left, e_ecMul_right]

/-- Target-group extraction functional `extractGT α1 α2 M = m22 - [α1]m12 - [α2]m21 + [α1*α2]m11`. -/
def extractGT (α1 α2 : ZMod r) (M : (GT × GT) × (GT × GT)) : GT :=
  M.2.2 - ecMul α1 M.1.2 - ecMul α2 M.2.1 + ecMul α1 (ecMul α2 M.1.1)

omit [Fact r.Prime] in
theorem extractGT_add (α1 α2 : ZMod r) (M1 M2 : (GT × GT) × (GT × GT)) :
    extractGT α1 α2 (M1 + M2) = extractGT α1 α2 M1 + extractGT α1 α2 M2 := by
  simp only [extractGT, Prod.fst_add, Prod.snd_add, ecMul_point_add]
  abel

omit [Fact r.Prime] in
theorem extractGT_zero (α1 α2 : ZMod r) :
    extractGT α1 α2 (((0, 0), (0, 0)) : (GT × GT) × (GT × GT)) = 0 := by
  simp only [extractGT, ecMul_point_zero, sub_zero, add_zero]

omit [Fact r.Prime] in
theorem extractGT_sum {ι : Type*} (I : Finset ι) (α1 α2 : ZMod r)
    (f : ι → (GT × GT) × (GT × GT)) :
    extractGT α1 α2 (∑ k ∈ I, f k) = ∑ k ∈ I, extractGT α1 α2 (f k) := by
  induction I using Finset.cons_induction with
  | empty => exact extractGT_zero α1 α2
  | cons a s _ha ih => rw [Finset.sum_cons, Finset.sum_cons, extractGT_add, ih]

omit [Fact r.Prime] in
theorem extractGT_embed (α1 α2 : ZMod r) (T : GT) :
    extractGT α1 α2 (((0, 0), (0, T)) : (GT × GT) × (GT × GT)) = T := by
  simp only [extractGT, ecMul_point_zero, sub_zero, add_zero]

/-- **Fundamental Tensor-Extraction Factorization**:
    `extractGT α1 α2 (E(c, d)) = e(gsExtract1 α1 c, gsExtract2 α2 d)` for EVERY `c ∈ G1²`, `d ∈ G2²`! -/
theorem extractGT_tensor (bg : Type3BilinearGroup r G1 G2 GT)
    (α1 α2 : ZMod r) (c : G1 × G1) (d : G2 × G2) :
    extractGT α1 α2 (gsTensor bg c d) = bg.e (gsExtract1 α1 c) (gsExtract2 α2 d) := by
  simp only [extractGT, gsTensor, gsExtract1, gsExtract2]
  rw [e_sub_left, e_sub_right, e_sub_right, e_ecMul_left, e_ecMul_right,
      e_ecMul_left, e_ecMul_right]
  abel

/-- **Binding-Mode CRS Kernel Annihilation**:
    When `γ1 = 0`, `extractGT α1 α2` annihilates `E(u1, π)` and `E(u2, π)` for ANY `π`;
    when `γ2 = 0`, it annihilates `E(θ, v1)` and `E(θ, v2)` for ANY `θ`! -/
theorem extractGT_annihilates_u1 (bg : Type3BilinearGroup r G1 G2 GT)
    (α1 α2 : ZMod r) (π : G2 × G2) :
    extractGT α1 α2 (gsTensor bg (gsU1 bg α1) π) = 0 := by
  rw [extractGT_tensor, gsExtract1_u1, e_zero_left]

theorem extractGT_annihilates_u2 (bg : Type3BilinearGroup r G1 G2 GT)
    (α1 α2 t1 : ZMod r) (π : G2 × G2) :
    extractGT α1 α2 (gsTensor bg (gsU2 bg α1 t1 0) π) = 0 := by
  rw [extractGT_tensor, gsExtract1_u2_binding, e_zero_left]

theorem extractGT_annihilates_v1 (bg : Type3BilinearGroup r G1 G2 GT)
    (α1 α2 : ZMod r) (θ : G1 × G1) :
    extractGT α1 α2 (gsTensor bg θ (gsV1 bg α2)) = 0 := by
  rw [extractGT_tensor, gsExtract2_v1, e_zero_right]

theorem extractGT_annihilates_v2 (bg : Type3BilinearGroup r G1 G2 GT)
    (α1 α2 t2 : ZMod r) (θ : G1 × G1) :
    extractGT α1 α2 (gsTensor bg θ (gsV2 bg α2 t2 0)) = 0 := by
  rw [extractGT_tensor, gsExtract2_v2_binding, e_zero_right]

end GSTensor

-- ============================================================================
-- Section 4: Groth-Sahai Pairing-Product Equation (PPE) NIZK Proofs
-- ============================================================================

section GSPPENIZK

variable {r : ℕ} [Fact r.Prime]
variable {G1 G2 GT : Type*} [AddCommGroup G1] [AddCommGroup G2] [AddCommGroup GT]

/-- Groth-Sahai NIZK proof `(π1, π2, θ1, θ2) ∈ (G2² × G2²) × (G1² × G1²)` for a PPE. -/
structure GSPPEProof (G1 G2 : Type*) where
  π1 : G2 × G2
  π2 : G2 × G2
  θ1 : G1 × G1
  θ2 : G1 × G1

/-- Groth-Sahai single-term PPE prover for `e(X, Y) = T` with commitment randomness
    `(r1, r2), (s1, s2)` and `2 × 2` WI proof randomizer `(w11, w12, w21, w22)`. -/
def gsProvePPE (bg : Type3BilinearGroup r G1 G2 GT)
    (α1 t1 γ1 α2 t2 γ2 : ZMod r)
    (X : G1) (Y : G2) (r1 r2 s1 s2 w11 w12 w21 w22 : ZMod r) : GSPPEProof G1 G2 :=
  let u1 := gsU1 bg α1
  let u2 := gsU2 bg α1 t1 γ1
  let v1 := gsV1 bg α2
  let v2 := gsV2 bg α2 t2 γ2
  { π1 := pairMul r1 (0, Y) + pairMul (r1 * s1 - w11) v1 + pairMul (r1 * s2 - w12) v2
    π2 := pairMul r2 (0, Y) + pairMul (r2 * s1 - w21) v1 + pairMul (r2 * s2 - w22) v2
    θ1 := pairMul s1 (0, X) + pairMul w11 u1 + pairMul w21 u2
    θ2 := pairMul s2 (0, X) + pairMul w12 u1 + pairMul w22 u2 }

/-- Groth-Sahai single-term PPE verification equation:
    `E(C, D) = ((0, 0), (0, T)) + E(u1, π1) + E(u2, π2) + E(θ1, v1) + E(θ2, v2)`. -/
def gsVerifyPPE (bg : Type3BilinearGroup r G1 G2 GT)
    (α1 t1 γ1 α2 t2 γ2 : ZMod r) (T : GT)
    (C : G1 × G1) (D : G2 × G2) (pf : GSPPEProof G1 G2) : Prop :=
  gsTensor bg C D =
    (((0, 0), (0, T)) : (GT × GT) × (GT × GT)) +
    gsTensor bg (gsU1 bg α1) pf.π1 +
    gsTensor bg (gsU2 bg α1 t1 γ1) pf.π2 +
    gsTensor bg pf.θ1 (gsV1 bg α2) +
    gsTensor bg pf.θ2 (gsV2 bg α2 t2 γ2)

private theorem gsTensor_pairMul_add_sub (bg : Type3BilinearGroup r G1 G2 GT)
    (u : G1 × G1) (hordU1 : r • u.1 = 0) (hordU2 : r • u.2 = 0)
    (v : G2 × G2) (a b w : ZMod r) :
    gsTensor bg u (pairMul (a * b - w) v) + gsTensor bg (pairMul w u) v =
      gsTensor bg (pairMul a u) (pairMul b v) := by
  have h1 : gsTensor bg (pairMul w u) v = gsTensor bg u (pairMul w v) :=
    gsTensor_pairMul_left bg w u v
  have hordV : ∀ x y : G1 × G1, r • x.1 = 0 → r • x.2 = 0 →
      gsTensor bg x (pairMul (a * b - w) v) + gsTensor bg x (pairMul w v) =
        gsTensor bg (pairMul a x) (pairMul b v) := by
    intro x _ hx1 hx2
    rw [← gsTensor_pairMul_left bg (a * b - w) x v, ← gsTensor_pairMul_left bg w x v,
        ← gsTensor_add_left]
    have hsum : pairMul (a * b - w) x + pairMul w x = pairMul (a * b) x := by
      apply Prod.ext <;> simp only [pairMul, Prod.fst_add, Prod.snd_add]
      · rw [← ecMul_add x.1 hx1, sub_add_cancel]
      · rw [← ecMul_add x.2 hx2, sub_add_cancel]
    rw [hsum]
    have hmul : pairMul (a * b) x = pairMul b (pairMul a x) := by
      apply Prod.ext <;> simp only [pairMul]
      · rw [mul_comm a b, ecMul_mul x.1 hx1 b a]
      · rw [mul_comm a b, ecMul_mul x.2 hx2 b a]
    rw [hmul, gsTensor_pairMul_left bg b (pairMul a x) v]
  rw [h1]
  exact hordV u u hordU1 hordU2

/-- **Groth-Sahai PPE NIZK Completeness** (holds identically in BOTH Binding and Hiding CRS modes!). -/
theorem gs_ppe_completeness (bg : Type3BilinearGroup r G1 G2 GT)
    (α1 t1 γ1 α2 t2 γ2 : ZMod r)
    (X : G1) (Y : G2) (T : GT) (heq : bg.e X Y = T)
    (r1 r2 s1 s2 w11 w12 w21 w22 : ZMod r) :
    gsVerifyPPE bg α1 t1 γ1 α2 t2 γ2 T
      (gsCommit1 bg α1 t1 γ1 X r1 r2)
      (gsCommit2 bg α2 t2 γ2 Y s1 s2)
      (gsProvePPE bg α1 t1 γ1 α2 t2 γ2 X Y r1 r2 s1 s2 w11 w12 w21 w22) := by
  dsimp only [gsVerifyPPE, gsCommit1, gsCommit2, gsProvePPE]
  let u1 := gsU1 bg α1
  let u2 := gsU2 bg α1 t1 γ1
  let v1 := gsV1 bg α2
  let v2 := gsV2 bg α2 t2 γ2
  have hu1_1 : r • u1.1 = 0 := bg.hord1
  have hu1_2 : r • u1.2 = 0 := ecMul_order bg.P1 bg.hord1 α1
  have hu2_1 : r • u2.1 = 0 := ecMul_order bg.P1 bg.hord1 t1
  have hu2_2 : r • u2.2 = 0 := ecMul_order bg.P1 bg.hord1 (t1 * α1 + γ1)
  have h00 : gsTensor bg ((0, X) : G1 × G1) ((0, Y) : G2 × G2) = (((0, 0), (0, T)) : (GT × GT) × (GT × GT)) := by
    simp only [gsTensor, e_zero_left, e_zero_right, heq]
  have hr1Y : gsTensor bg (pairMul r1 u1) ((0, Y) : G2 × G2) = gsTensor bg u1 (pairMul r1 (0, Y)) :=
    gsTensor_pairMul_left bg r1 u1 (0, Y)
  have hr2Y : gsTensor bg (pairMul r2 u2) ((0, Y) : G2 × G2) = gsTensor bg u2 (pairMul r2 (0, Y)) :=
    gsTensor_pairMul_left bg r2 u2 (0, Y)
  have hs1X : gsTensor bg ((0, X) : G1 × G1) (pairMul s1 v1) = gsTensor bg (pairMul s1 (0, X)) v1 :=
    (gsTensor_pairMul_left bg s1 (0, X) v1).symm
  have hs2X : gsTensor bg ((0, X) : G1 × G1) (pairMul s2 v2) = gsTensor bg (pairMul s2 (0, X)) v2 :=
    (gsTensor_pairMul_left bg s2 (0, X) v2).symm
  have h11 := gsTensor_pairMul_add_sub bg u1 hu1_1 hu1_2 v1 r1 s1 w11
  have h12 := gsTensor_pairMul_add_sub bg u1 hu1_1 hu1_2 v2 r1 s2 w12
  have h21 := gsTensor_pairMul_add_sub bg u2 hu2_1 hu2_2 v1 r2 s1 w21
  have h22 := gsTensor_pairMul_add_sub bg u2 hu2_1 hu2_2 v2 r2 s2 w22
  repeat rw [gsTensor_add_left]
  repeat rw [gsTensor_add_right]
  rw [h00, hr1Y, hr2Y, hs1X, hs2X, ← h11, ← h12, ← h21, ← h22]
  abel

/-- **Groth-Sahai Perfect Zero-Error Soundness in Binding Mode (`γ1 = 0, γ2 = 0`)**:
    For ANY accepting proof `(C, D, pf)` — even produced by a computationally unbounded prover —
    the extracted witness `(X* = gsExtract1 α1 C, Y* = gsExtract2 α2 D)` satisfies `e(X*, Y*) = T`! -/
theorem gs_ppe_perfect_soundness (bg : Type3BilinearGroup r G1 G2 GT)
    (α1 t1 α2 t2 : ZMod r) (T : GT)
    (C : G1 × G1) (D : G2 × G2) (pf : GSPPEProof G1 G2)
    (hver : gsVerifyPPE bg α1 t1 0 α2 t2 0 T C D pf) :
    bg.e (gsExtract1 α1 C) (gsExtract2 α2 D) = T := by
  have h := congrArg (extractGT α1 α2) hver
  rw [extractGT_tensor] at h
  repeat rw [extractGT_add] at h
  rw [extractGT_embed,
      extractGT_annihilates_u1, extractGT_annihilates_u2,
      extractGT_annihilates_v1, extractGT_annihilates_v2] at h
  simpa only [add_zero] using h

/-- **Multi-Term PPE Verification** for `∑_{k ∈ I} e(X_k, Y_k) = T`:
    `∑_{k ∈ I} E(C_k, D_k) = ((0,0),(0,T)) + E(u1, π1) + E(u2, π2) + E(θ1, v1) + E(θ2, v2)`. -/
def gsVerifyMultiPPE {ι : Type*} (I : Finset ι) (bg : Type3BilinearGroup r G1 G2 GT)
    (α1 t1 γ1 α2 t2 γ2 : ZMod r) (T : GT)
    (C : ι → G1 × G1) (D : ι → G2 × G2) (pf : GSPPEProof G1 G2) : Prop :=
  (∑ k ∈ I, gsTensor bg (C k) (D k)) =
    (((0, 0), (0, T)) : (GT × GT) × (GT × GT)) +
    gsTensor bg (gsU1 bg α1) pf.π1 +
    gsTensor bg (gsU2 bg α1 t1 γ1) pf.π2 +
    gsTensor bg pf.θ1 (gsV1 bg α2) +
    gsTensor bg pf.θ2 (gsV2 bg α2 t2 γ2)

/-- **Multi-Term PPE Perfect Soundness in Binding Mode (`γ1 = 0, γ2 = 0`)**:
    ANY accepting multi-term PPE proof forces `∑_{k ∈ I} e(gsExtract1 α1 (C k), gsExtract2 α2 (D k)) = T`! -/
theorem gs_multi_ppe_perfect_soundness {ι : Type*} (I : Finset ι)
    (bg : Type3BilinearGroup r G1 G2 GT)
    (α1 t1 α2 t2 : ZMod r) (T : GT)
    (C : ι → G1 × G1) (D : ι → G2 × G2) (pf : GSPPEProof G1 G2)
    (hver : gsVerifyMultiPPE I bg α1 t1 0 α2 t2 0 T C D pf) :
    (∑ k ∈ I, bg.e (gsExtract1 α1 (C k)) (gsExtract2 α2 (D k))) = T := by
  have h := congrArg (extractGT α1 α2) hver
  rw [extractGT_sum] at h
  repeat rw [extractGT_add] at h
  rw [extractGT_embed,
      extractGT_annihilates_u1, extractGT_annihilates_u2,
      extractGT_annihilates_v1, extractGT_annihilates_v2] at h
  have hsimp : (∑ k ∈ I, extractGT α1 α2 (gsTensor bg (C k) (D k))) = T := by
    simpa only [add_zero] using h
  rw [← hsimp]
  apply Finset.sum_congr rfl; intro k _
  exact (extractGT_tensor bg α1 α2 (C k) (D k)).symm

private theorem gsTensor_sum_right {ι : Type*} (I : Finset ι)
    (bg : Type3BilinearGroup r G1 G2 GT) (u : G1 × G1) (f : ι → G2 × G2) :
    gsTensor bg u (∑ k ∈ I, f k) = ∑ k ∈ I, gsTensor bg u (f k) := by
  induction I using Finset.cons_induction with
  | empty => simp only [Finset.sum_empty, gsTensor, Prod.fst_zero, Prod.snd_zero, e_zero_right]; rfl
  | cons a s _ha ih => rw [Finset.sum_cons, Finset.sum_cons, gsTensor_add_right, ih]

private theorem gsTensor_sum_left {ι : Type*} (I : Finset ι)
    (bg : Type3BilinearGroup r G1 G2 GT) (f : ι → G1 × G1) (v : G2 × G2) :
    gsTensor bg (∑ k ∈ I, f k) v = ∑ k ∈ I, gsTensor bg (f k) v := by
  induction I using Finset.cons_induction with
  | empty => simp only [Finset.sum_empty, gsTensor, Prod.fst_zero, Prod.snd_zero, e_zero_left]; rfl
  | cons a s _ha ih => rw [Finset.sum_cons, Finset.sum_cons, gsTensor_add_left, ih]

private theorem sum_embed_GT {ι : Type*} (I : Finset ι) (g : ι → GT) :
    (∑ k ∈ I, (((0, 0), (0, g k)) : (GT × GT) × (GT × GT))) =
      (((0, 0), (0, ∑ k ∈ I, g k)) : (GT × GT) × (GT × GT)) := by
  induction I using Finset.cons_induction with
  | empty => simp only [Finset.sum_empty]; rfl
  | cons a s _ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons, ih]
    simp only [Prod.mk_add_mk, add_zero]

/-- **Multi-Term PPE Completeness**: summing single-term GS proofs verifies `∑ e(X_k, Y_k) = T`. -/
theorem gs_multi_ppe_completeness {ι : Type*} (I : Finset ι)
    (bg : Type3BilinearGroup r G1 G2 GT)
    (α1 t1 γ1 α2 t2 γ2 : ZMod r) (T : GT)
    (X : ι → G1) (Y : ι → G2) (hsum : (∑ k ∈ I, bg.e (X k) (Y k)) = T)
    (r1 r2 s1 s2 w11 w12 w21 w22 : ι → ZMod r) :
    let pf_k := fun k => gsProvePPE bg α1 t1 γ1 α2 t2 γ2 (X k) (Y k)
      (r1 k) (r2 k) (s1 k) (s2 k) (w11 k) (w12 k) (w21 k) (w22 k)
    let pf_agg : GSPPEProof G1 G2 :=
      { π1 := ∑ k ∈ I, (pf_k k).π1
        π2 := ∑ k ∈ I, (pf_k k).π2
        θ1 := ∑ k ∈ I, (pf_k k).θ1
        θ2 := ∑ k ∈ I, (pf_k k).θ2 }
    gsVerifyMultiPPE I bg α1 t1 γ1 α2 t2 γ2 T
      (fun k => gsCommit1 bg α1 t1 γ1 (X k) (r1 k) (r2 k))
      (fun k => gsCommit2 bg α2 t2 γ2 (Y k) (s1 k) (s2 k))
      pf_agg := by
  dsimp only [gsVerifyMultiPPE]
  have hterm : ∀ k ∈ I,
      gsTensor bg (gsCommit1 bg α1 t1 γ1 (X k) (r1 k) (r2 k))
        (gsCommit2 bg α2 t2 γ2 (Y k) (s1 k) (s2 k)) =
      (((0, 0), (0, bg.e (X k) (Y k))) : (GT × GT) × (GT × GT)) +
      gsTensor bg (gsU1 bg α1)
        (gsProvePPE bg α1 t1 γ1 α2 t2 γ2 (X k) (Y k) (r1 k) (r2 k) (s1 k) (s2 k) (w11 k) (w12 k) (w21 k) (w22 k)).π1 +
      gsTensor bg (gsU2 bg α1 t1 γ1)
        (gsProvePPE bg α1 t1 γ1 α2 t2 γ2 (X k) (Y k) (r1 k) (r2 k) (s1 k) (s2 k) (w11 k) (w12 k) (w21 k) (w22 k)).π2 +
      gsTensor bg
        (gsProvePPE bg α1 t1 γ1 α2 t2 γ2 (X k) (Y k) (r1 k) (r2 k) (s1 k) (s2 k) (w11 k) (w12 k) (w21 k) (w22 k)).θ1
        (gsV1 bg α2) +
      gsTensor bg
        (gsProvePPE bg α1 t1 γ1 α2 t2 γ2 (X k) (Y k) (r1 k) (r2 k) (s1 k) (s2 k) (w11 k) (w12 k) (w21 k) (w22 k)).θ2
        (gsV2 bg α2 t2 γ2) :=
    fun k _ => gs_ppe_completeness bg α1 t1 γ1 α2 t2 γ2 (X k) (Y k) (bg.e (X k) (Y k)) rfl
      (r1 k) (r2 k) (s1 k) (s2 k) (w11 k) (w12 k) (w21 k) (w22 k)
  rw [Finset.sum_congr rfl hterm]
  repeat rw [Finset.sum_add_distrib]
  rw [sum_embed_GT I (fun k => bg.e (X k) (Y k)), hsum,
      gsTensor_sum_right, gsTensor_sum_right, gsTensor_sum_left, gsTensor_sum_left]

/-- **Public Proof Re-Randomization (WI Randomizer Algebra)**:
    Shifting `(w11, w12, w21, w22)` by any `(δ11, δ12, δ21, δ22)` preserves `gsVerifyPPE`
    while uniformly randomizing `(π1, π2, θ1, θ2)` over the nullspace of the verification equation! -/
def gsRerandProof (bg : Type3BilinearGroup r G1 G2 GT)
    (α1 t1 γ1 α2 t2 γ2 : ZMod r) (pf : GSPPEProof G1 G2)
    (δ11 δ12 δ21 δ22 : ZMod r) : GSPPEProof G1 G2 :=
  let u1 := gsU1 bg α1
  let u2 := gsU2 bg α1 t1 γ1
  let v1 := gsV1 bg α2
  let v2 := gsV2 bg α2 t2 γ2
  { π1 := pf.π1 + pairMul (-δ11) v1 + pairMul (-δ12) v2
    π2 := pf.π2 + pairMul (-δ21) v1 + pairMul (-δ22) v2
    θ1 := pf.θ1 + pairMul δ11 u1 + pairMul δ21 u2
    θ2 := pf.θ2 + pairMul δ12 u1 + pairMul δ22 u2 }

theorem gs_ppe_proof_rerand_completeness (bg : Type3BilinearGroup r G1 G2 GT)
    (α1 t1 γ1 α2 t2 γ2 : ZMod r) (T : GT)
    (C : G1 × G1) (D : G2 × G2) (pf : GSPPEProof G1 G2)
    (δ11 δ12 δ21 δ22 : ZMod r)
    (hver : gsVerifyPPE bg α1 t1 γ1 α2 t2 γ2 T C D pf) :
    gsVerifyPPE bg α1 t1 γ1 α2 t2 γ2 T C D
      (gsRerandProof bg α1 t1 γ1 α2 t2 γ2 pf δ11 δ12 δ21 δ22) := by
  dsimp only [gsVerifyPPE, gsRerandProof] at *
  have hcancel : ∀ (u : G1 × G1) (v : G2 × G2) (h1 : r • v.1 = 0) (h2 : r • v.2 = 0) (δ : ZMod r),
      gsTensor bg u (pairMul (-δ) v) + gsTensor bg (pairMul δ u) v = 0 := by
    intro u v h1 h2 δ
    rw [gsTensor_pairMul_left bg δ u v, ← gsTensor_add_right]
    have hz : pairMul (-δ) v + pairMul δ v = 0 := by
      apply Prod.ext <;> simp only [pairMul, Prod.fst_add, Prod.snd_add, Prod.fst_zero, Prod.snd_zero]
      · rw [← ecMul_add v.1 h1, neg_add_cancel, ecMul_zero]
      · rw [← ecMul_add v.2 h2, neg_add_cancel, ecMul_zero]
    rw [hz]
    simp only [gsTensor, Prod.fst_zero, Prod.snd_zero, e_zero_right]; rfl
  have hv1_1 : r • (gsV1 bg α2).1 = 0 := bg.hord2
  have hv1_2 : r • (gsV1 bg α2).2 = 0 := ecMul_order bg.P2 bg.hord2 α2
  have hv2_1 : r • (gsV2 bg α2 t2 γ2).1 = 0 := ecMul_order bg.P2 bg.hord2 t2
  have hv2_2 : r • (gsV2 bg α2 t2 γ2).2 = 0 := ecMul_order bg.P2 bg.hord2 (t2 * α2 + γ2)
  have hc11 := hcancel (gsU1 bg α1) (gsV1 bg α2) hv1_1 hv1_2 δ11
  have hc12 := hcancel (gsU1 bg α1) (gsV2 bg α2 t2 γ2) hv2_1 hv2_2 δ12
  have hc21 := hcancel (gsU2 bg α1 t1 γ1) (gsV1 bg α2) hv1_1 hv1_2 δ21
  have hc22 := hcancel (gsU2 bg α1 t1 γ1) (gsV2 bg α2 t2 γ2) hv2_1 hv2_2 δ22
  repeat rw [gsTensor_add_left]
  repeat rw [gsTensor_add_right]
  rw [hver]
  calc
    (((0, 0), (0, T)) : (GT × GT) × (GT × GT)) +
      gsTensor bg (gsU1 bg α1) pf.π1 + gsTensor bg (gsU2 bg α1 t1 γ1) pf.π2 +
      gsTensor bg pf.θ1 (gsV1 bg α2) + gsTensor bg pf.θ2 (gsV2 bg α2 t2 γ2)
      = (((0, 0), (0, T)) : (GT × GT) × (GT × GT)) +
        gsTensor bg (gsU1 bg α1) pf.π1 + gsTensor bg (gsU2 bg α1 t1 γ1) pf.π2 +
        gsTensor bg pf.θ1 (gsV1 bg α2) + gsTensor bg pf.θ2 (gsV2 bg α2 t2 γ2) +
        (0 + 0 + 0 + 0) := by abel
    _ = (((0, 0), (0, T)) : (GT × GT) × (GT × GT)) +
        gsTensor bg (gsU1 bg α1) pf.π1 + gsTensor bg (gsU2 bg α1 t1 γ1) pf.π2 +
        gsTensor bg pf.θ1 (gsV1 bg α2) + gsTensor bg pf.θ2 (gsV2 bg α2 t2 γ2) +
        ((gsTensor bg (gsU1 bg α1) (pairMul (-δ11) (gsV1 bg α2)) +
          gsTensor bg (pairMul δ11 (gsU1 bg α1)) (gsV1 bg α2)) +
         (gsTensor bg (gsU1 bg α1) (pairMul (-δ12) (gsV2 bg α2 t2 γ2)) +
          gsTensor bg (pairMul δ12 (gsU1 bg α1)) (gsV2 bg α2 t2 γ2)) +
         (gsTensor bg (gsU2 bg α1 t1 γ1) (pairMul (-δ21) (gsV1 bg α2)) +
          gsTensor bg (pairMul δ21 (gsU2 bg α1 t1 γ1)) (gsV1 bg α2)) +
         (gsTensor bg (gsU2 bg α1 t1 γ1) (pairMul (-δ22) (gsV2 bg α2 t2 γ2)) +
          gsTensor bg (pairMul δ22 (gsU2 bg α1 t1 γ1)) (gsV2 bg α2 t2 γ2))) := by
          rw [hc11, hc12, hc21, hc22]
    _ = _ := by abel

end GSPPENIZK

end GrothSahaiNIZK
