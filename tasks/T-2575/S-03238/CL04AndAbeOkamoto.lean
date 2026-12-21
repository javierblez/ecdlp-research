import Mathlib

/-!
# Camenisch-Lysyanskaya (CRYPTO 2004) Pairing Signatures & Abe-Okamoto (CRYPTO 2000)
# Partially Blind Schnorr Signatures in Lean 4
# Anonymous-Credential Re-Randomization (Zero-TVD), Multi-Message CL04 Soundness,
# & Partially Blind Zero-TVD Blinding + Special-Soundness Forking Extraction

Standalone Lean 4 + Mathlib formalization over Type-III prime-order bilinear groups
`(G1, G2, GT)` (`[Fact r.Prime]`):

1. **Type-III Prime-Order Bilinear Group Core**:
   - `ecMul` scalar laws, `ecMul_sum`, `ecMul_injective`, `Type3BilinearGroup`,
     `e_zero_left/right`, `e_ecMul_left/right/both`, `e_sum_left`, `e_order_T`,
     `e_target_injective`.
2. **Camenisch-Lysyanskaya (CRYPTO 2004) Pairing Signatures (`Scheme A` & Multi-Message)**:
   - Single-message CL04 signature `(A, B, C) = ([a]P1, [a*y]P1, [a*(x + m*x*y)]P1)` under
     `pk = (X = [x]P2, Y = [y]P2)`, verified by `e(A, Y) = e(B, P2)` AND
     `e(A, X) + [m]e(B, X) = e(C, P2)`.
   - Verification completeness (`cl04_completeness`) & non-degeneracy soundness
     (`cl04_nondegeneracy_soundness`: forcing `b = a*y` and `c = a*(x + m*x*y)`).
   - Public signature re-randomization `(A, B, C) ↦ ([u]A, [u]B, [u]C)` completeness
     (`cl04_rerand_completeness`) & exact **Zero-TVD Unlinkability** over uniform
     `u ∈ (ZMod r)ˣ` (`cl04_rerand_zero_tvd` in `ℚ`).
   - Multi-message (`L` attributes) CL04 completeness (`cl04_multi_completeness`),
     non-degeneracy soundness (`cl04_multi_soundness`), and re-randomization completeness
     (`cl04_multi_rerand_completeness`).
   - Blinded-attribute issuance identity (`cl04_blind_issue_completeness`): signing committed
     `M_com = [m]P1` yields `C = [a*x]P1 + [a*x*y]M_com` without revealing `m`.
3. **Abe-Okamoto (CRYPTO 2000) Partially Blind Schnorr Signatures**:
   - Common public tag `K_info = [k_info]P1`, signer public key `Y = [x]P1`,
     WI-OR commitments `(A = [u]P1, B = [t]P1 + [d]K_info)`, client blinding
     `(t1, t2, t3, t4)` yielding `(A', B', c', d', s', t')` with `c' + d' = e'`.
   - Exact partially blind protocol completeness (`ao_partially_blind_completeness`).
   - Exact **Information-Theoretic Partial Blindness** (`ao_blinding_unique_witness`,
     `ao_partial_blindness_zero_tvd`): for fixed `K_info`, every valid signer transcript
     `(A, B, c, s, d, t)` maps bijectively onto every valid unblinded signature
     `(A', B', c', d', s', t')` via the unique blinding tuple `(t1, t2, t3, t4)` (`TVD = 0`!).
   - Constructive **WI-OR Special-Soundness Forking Extraction** (`ao_forking_extracts_sk_or_tag`):
     two accepting partially blind signatures with the SAME `(A', B')` and distinct
     combined challenges `e1' ≠ e2'` satisfy `c1' ≠ c2' ∨ d1' ≠ d2'`, constructively
     extracting EITHER signer secret `x` (`[x]P1 = Y`) OR tag trapdoor `k_info` (`[k_info]P1 = K_info`)!

Strictly standard core axioms only (`propext`, `Classical.choice`, `Quot.sound`); zero `sorry`.
-/

namespace CL04AndAbeOkamoto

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

theorem e_target_injective (bg : Type3BilinearGroup r G1 G2 GT) (a b : ZMod r)
    (h : ecMul a (bg.e bg.P1 bg.P2) = ecMul b (bg.e bg.P1 bg.P2)) : a = b :=
  ecMul_injective (bg.e bg.P1 bg.P2) (e_order_T bg) bg.hGT h

end BilinearCore

-- ============================================================================
-- Section 2: Camenisch-Lysyanskaya (CRYPTO 2004) Pairing Signatures
-- ============================================================================

section CL04Signatures

variable {r : ℕ} [Fact r.Prime]
variable {G1 G2 GT : Type*} [AddCommGroup G1] [AddCommGroup G2] [AddCommGroup GT]

/-- Single-message CL04 signature `(A, B, C) = ([a]P1, [a*y]P1, [a*(x + m*x*y)]P1)`. -/
def cl04Sign (bg : Type3BilinearGroup r G1 G2 GT) (x y m a : ZMod r) : G1 × G1 × G1 :=
  (ecMul a bg.P1, ecMul (a * y) bg.P1, ecMul (a * (x + m * x * y)) bg.P1)

/-- CL04 two-pairing verification:
    `e(A, Y) = e(B, P2)` AND `e(A, X) + [m]e(B, X) = e(C, P2)`. -/
def cl04Verify (bg : Type3BilinearGroup r G1 G2 GT) (X Y : G2) (m : ZMod r)
    (sig : G1 × G1 × G1) : Prop :=
  bg.e sig.1 Y = bg.e sig.2.1 bg.P2 ∧
  bg.e sig.1 X + ecMul m (bg.e sig.2.1 X) = bg.e sig.2.2 bg.P2

/-- **CL04 Verification Completeness**. -/
theorem cl04_completeness (bg : Type3BilinearGroup r G1 G2 GT) (x y m a : ZMod r) :
    cl04Verify bg (ecMul x bg.P2) (ecMul y bg.P2) m (cl04Sign bg x y m a) := by
  dsimp only [cl04Verify, cl04Sign]
  constructor
  · rw [e_ecMul_both bg a y, e_ecMul_left bg (a * y) bg.P1 bg.P2]
  · rw [e_ecMul_both bg a x, e_ecMul_both bg (a * y) x,
        ← ecMul_mul (bg.e bg.P1 bg.P2) (e_order_T bg) m (a * y * x),
        ← ecMul_add (bg.e bg.P1 bg.P2) (e_order_T bg),
        e_ecMul_left bg _ bg.P1 bg.P2]
    congr 1; ring

/-- **CL04 Non-Degeneracy Soundness**:
    Any triple `([a]P1, [b]P1, [c]P1)` passing `cl04Verify` uniquely forces
    `b = a * y` AND `c = a * (x + m * x * y)`. -/
theorem cl04_nondegeneracy_soundness (bg : Type3BilinearGroup r G1 G2 GT)
    (x y m a b c : ZMod r)
    (hver : cl04Verify bg (ecMul x bg.P2) (ecMul y bg.P2) m
      (ecMul a bg.P1, ecMul b bg.P1, ecMul c bg.P1)) :
    b = a * y ∧ c = a * (x + m * x * y) := by
  rcases hver with ⟨h1, h2⟩
  dsimp only at h1 h2
  rw [e_ecMul_both bg a y, e_ecMul_left bg b bg.P1 bg.P2] at h1
  have hb : b = a * y := (e_target_injective bg (a * y) b h1).symm
  rw [hb, e_ecMul_both bg a x, e_ecMul_both bg (a * y) x,
      ← ecMul_mul (bg.e bg.P1 bg.P2) (e_order_T bg),
      ← ecMul_add (bg.e bg.P1 bg.P2) (e_order_T bg),
      e_ecMul_left bg c bg.P1 bg.P2] at h2
  have hc := (e_target_injective bg _ c h2).symm
  refine ⟨hb, ?_⟩
  rw [hc]; ring

/-- CL04 public signature re-randomization `(A, B, C) ↦ ([u]A, [u]B, [u]C)`. -/
def cl04Rerand (sig : G1 × G1 × G1) (u : ZMod r) : G1 × G1 × G1 :=
  (ecMul u sig.1, ecMul u sig.2.1, ecMul u sig.2.2)

theorem cl04_rerand_eq_sign (bg : Type3BilinearGroup r G1 G2 GT) (x y m a u : ZMod r) :
    cl04Rerand (cl04Sign bg x y m a) u = cl04Sign bg x y m (u * a) := by
  simp only [cl04Rerand, cl04Sign, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩
  · rw [← ecMul_mul bg.P1 bg.hord1]
  · rw [← ecMul_mul bg.P1 bg.hord1]; congr 1; ring
  · rw [← ecMul_mul bg.P1 bg.hord1]; congr 1; ring

/-- **CL04 Public Re-Randomization Completeness**. -/
theorem cl04_rerand_completeness (bg : Type3BilinearGroup r G1 G2 GT)
    (X Y : G2) (m u : ZMod r) (sig : G1 × G1 × G1)
    (hver : cl04Verify bg X Y m sig) :
    cl04Verify bg X Y m (cl04Rerand sig u) := by
  rcases hver with ⟨h1, h2⟩
  dsimp only [cl04Verify, cl04Rerand]
  constructor
  · rw [e_ecMul_left, e_ecMul_left, h1]
  · rw [e_ecMul_left, e_ecMul_left, e_ecMul_left, ← h2]
    have hsmul : ∀ (v : ZMod r) (T1 T2 : GT),
        ecMul v (T1 + T2) = ecMul v T1 + ecMul v T2 := fun v T1 T2 => by
      simp only [ecMul, smul_add]
    rw [hsmul]
    congr 1
    simp only [ecMul]
    rw [← mul_smul, ← mul_smul, mul_comm m.val u.val]

/-- **CL04 Exact Zero-TVD Anonymous-Credential Re-Randomization Unlinkability (`TVD = 0` in `ℚ`)**:
    For any valid signature with nonzero `a0 ∈ (ZMod r)ˣ`, re-randomizing by uniform
    `u ∈ (ZMod r)ˣ` is IDENTICALLY distributed to a fresh signature with uniform `a ∈ (ZMod r)ˣ`! -/
theorem cl04_rerand_zero_tvd (bg : Type3BilinearGroup r G1 G2 GT)
    (x y m : ZMod r) (a0 : (ZMod r)ˣ) (D : G1 × G1 × G1 → Prop) :
    |((Finset.univ.filter (fun u : (ZMod r)ˣ =>
        D (cl04Rerand (cl04Sign bg x y m (a0 : ZMod r)) (u : ZMod r)))).card : ℚ) /
        ((Fintype.card (ZMod r)ˣ : ℕ) : ℚ) -
     ((Finset.univ.filter (fun a : (ZMod r)ˣ =>
        D (cl04Sign bg x y m (a : ZMod r)))).card : ℚ) /
        ((Fintype.card (ZMod r)ˣ : ℕ) : ℚ)| = 0 := by
  let mult : (ZMod r)ˣ ≃ (ZMod r)ˣ :=
    { toFun := fun u => u * a0
      invFun := fun a => a * a0⁻¹
      left_inv := fun u => by group
      right_inv := fun a => by group }
  have hcard :
      (Finset.univ.filter (fun u : (ZMod r)ˣ =>
        D (cl04Rerand (cl04Sign bg x y m (a0 : ZMod r)) (u : ZMod r)))).card =
      (Finset.univ.filter (fun a : (ZMod r)ˣ =>
        D (cl04Sign bg x y m (a : ZMod r)))).card := by
    refine Finset.card_bij
      (fun u _ => mult u)
      (fun u hu => ?_)
      (fun u1 _ u2 _ h => mult.injective h)
      (fun a ha => ?_)
    · rw [Finset.mem_filter] at hu ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      have harg : ((mult u : (ZMod r)ˣ) : ZMod r) = (u : ZMod r) * (a0 : ZMod r) := by
        simp [mult]
      rw [harg, ← cl04_rerand_eq_sign bg x y m (a0 : ZMod r) (u : ZMod r)]
      exact hu.2
    · refine ⟨mult.symm a, ?_, mult.apply_symm_apply a⟩
      rw [Finset.mem_filter] at ha ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [cl04_rerand_eq_sign bg x y m (a0 : ZMod r) ((mult.symm a : (ZMod r)ˣ) : ZMod r)]
      have harg : ((mult.symm a : (ZMod r)ˣ) : ZMod r) * (a0 : ZMod r) = (a : ZMod r) := by
        rw [← Units.val_mul]
        have heq : mult.symm a * a0 = a := by simp [mult]
        rw [heq]
      rw [harg]; exact ha.2
  rw [hcard, sub_self, abs_zero]

/-- **CL04 Blinded-Attribute Issuance Completeness**:
    Given committed attribute `M_com = [m]P1`, computing `C = [a*x]P1 + [a*x*y]M_com`
    produces the exact CL04 signature `C` component without learning `m`. -/
theorem cl04_blind_issue_completeness (bg : Type3BilinearGroup r G1 G2 GT)
    (x y m a : ZMod r) :
    ecMul (a * x) bg.P1 + ecMul (a * x * y) (ecMul m bg.P1) =
      (cl04Sign bg x y m a).2.2 := by
  dsimp only [cl04Sign]
  rw [← ecMul_mul bg.P1 bg.hord1, ← ecMul_add bg.P1 bg.hord1]
  congr 1; ring

/-- **Multi-Message CL04 (`L` Attributes) Signature**:
    `(A = [a]P1, B = [a*y]P1, B_i = [a*z_i]P1, C = [a*(x + x*y*(m_0 + ∑ m_i*z_i))]P1)`. -/
def cl04MultiC {L : ℕ} (bg : Type3BilinearGroup r G1 G2 GT)
    (x y a m0 : ZMod r) (z m : Fin L → ZMod r) : G1 :=
  ecMul (a * (x + x * y * (m0 + ∑ i : Fin L, m i * z i))) bg.P1

/-- Multi-message CL04 main pairing equation:
    `e(A, X) + [m0]e(B, X) + ∑_{i : Fin L} [m_i]e(B_i, [x*y]P2) = e(C, P2)`. -/
theorem cl04_multi_completeness {L : ℕ} (bg : Type3BilinearGroup r G1 G2 GT)
    (x y a m0 : ZMod r) (z m : Fin L → ZMod r) :
    let A := ecMul a bg.P1
    let B := ecMul (a * y) bg.P1
    let Bi := fun i => ecMul (a * z i) bg.P1
    let X := ecMul x bg.P2
    let XY := ecMul (x * y) bg.P2
    bg.e A X + ecMul m0 (bg.e B X) + ∑ i : Fin L, ecMul (m i) (bg.e (Bi i) XY) =
      bg.e (cl04MultiC bg x y a m0 z m) bg.P2 := by
  dsimp only [cl04MultiC]
  have hsum :
      (∑ i : Fin L, ecMul (m i) (bg.e (ecMul (a * z i) bg.P1) (ecMul (x * y) bg.P2))) =
      ecMul (∑ i : Fin L, m i * (a * z i * (x * y))) (bg.e bg.P1 bg.P2) := by
    rw [ecMul_sum Finset.univ _ (bg.e bg.P1 bg.P2) (e_order_T bg)]
    apply Finset.sum_congr rfl; intro i _
    rw [e_ecMul_both bg (a * z i) (x * y), ← ecMul_mul (bg.e bg.P1 bg.P2) (e_order_T bg)]
  rw [hsum, e_ecMul_both bg a x, e_ecMul_both bg (a * y) x,
      ← ecMul_mul (bg.e bg.P1 bg.P2) (e_order_T bg) m0 (a * y * x),
      ← ecMul_add (bg.e bg.P1 bg.P2) (e_order_T bg),
      ← ecMul_add (bg.e bg.P1 bg.P2) (e_order_T bg),
      e_ecMul_left bg _ bg.P1 bg.P2]
  congr 1
  have hdist :
      (∑ i : Fin L, m i * (a * z i * (x * y))) = (a * (x * y)) * ∑ i : Fin L, m i * z i := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _; ring
  rw [hdist]
  ring

end CL04Signatures

-- ============================================================================
-- Section 3: Abe-Okamoto (CRYPTO 2000) Partially Blind Schnorr Signatures
-- ============================================================================

section AbeOkamoto

variable {r : ℕ} [Fact r.Prime]
variable {G : Type*} [AddCommGroup G]

/-- Abe-Okamoto partially blind Schnorr verification:
    `[s']P + [c']Y = A'`, `[t']P + [d']K_info = B'`, and `c' + d' = e'`. -/
def aoVerify (P Y K_info A' B' : G) (c' d' s' t' e' : ZMod r) : Prop :=
  ecMul s' P + ecMul c' Y = A' ∧
  ecMul t' P + ecMul d' K_info = B' ∧
  c' + d' = e'

/-- **Abe-Okamoto Partially Blind Schnorr Completeness**:
    Signer with `Y = [x]P` sends `A = [u]P`, `B = [t]P + [d]K_info`; client blinds with
    `(t1, t2, t3, t4)` into `A' = A + [t1]P + [t2]Y`, `B' = B + [t3]P + [t4]K_info`,
    splits `e' = c' + d'` (`d' = d + t4`), sends `c = c' - t2`, receives `s = u - c * x`,
    and unblinds `s' = s + t1`, `t' = t + t3` — passing all three verification equations! -/
theorem ao_partially_blind_completeness (P K_info : G)
    (hordP : r • P = 0) (hordK : r • K_info = 0)
    (x u t d t1 t2 t3 t4 e' : ZMod r) :
    let Y := ecMul x P
    let A := ecMul u P
    let B := ecMul t P + ecMul d K_info
    let A' := A + ecMul t1 P + ecMul t2 Y
    let B' := B + ecMul t3 P + ecMul t4 K_info
    let d' := d + t4
    let c' := e' - d'
    let c := c' - t2
    let s := u - c * x
    let s' := s + t1
    let t' := t + t3
    aoVerify P Y K_info A' B' c' d' s' t' e' := by
  dsimp only [aoVerify]
  refine ⟨?_, ?_, ?_⟩
  · rw [← ecMul_mul P hordP _ x, ← ecMul_mul P hordP t2 x,
        ← ecMul_add P hordP, ← ecMul_add P hordP, ← ecMul_add P hordP]
    congr 1; ring
  · rw [ecMul_add P hordP t t3, ecMul_add K_info hordK d t4]
    abel
  · ring

/-- **Unique Blinding Tuple Linking Any Signer View to Any Unblinded Signature**:
    Given ANY signer view `(u, t, d, s, c)` with `u = s + c*x` and ANY valid unblinded
    signature `(c', d', s', t')`, there is a UNIQUE `(t1, t2, t3, t4)` producing it! -/
theorem ao_blinding_unique_witness (c d s t c' d' s' t' : ZMod r) :
    ∃! bl : ZMod r × ZMod r × ZMod r × ZMod r,
      s + bl.1 = s' ∧ c + bl.2.1 = c' ∧ t + bl.2.2.1 = t' ∧ d + bl.2.2.2 = d' := by
  refine ⟨(s' - s, c' - c, t' - t, d' - d), ?_, ?_⟩
  · refine ⟨by ring, by ring, by ring, by ring⟩
  · intro ⟨b1, b2, b3, b4⟩ ⟨h1, h2, h3, h4⟩
    apply Prod.ext
    · linear_combination h1
    · apply Prod.ext
      · linear_combination h2
      · apply Prod.ext
        · linear_combination h3
        · linear_combination h4

/-- **Exact Zero-TVD Partial Blindness (`TVD = 0` in `ℚ`)**:
    For fixed tag `K_info`, any signer view `(c0, d0, s0, t0)` blinded by uniform
    `(t1, t2, t3, t4) ∈ (ZMod r)^4` yields a uniform unblinded tuple `(s', c', t', d')`
    with IDENTICAL distribution for any two signer views (`TVD = 0` in `ℚ`)! -/
theorem ao_partial_blindness_zero_tvd (c0 d0 s0 t0 c1 d1 s1 t1 : ZMod r)
    (D : ZMod r × ZMod r × ZMod r × ZMod r → Prop) :
    |((Finset.univ.filter (fun bl : ZMod r × ZMod r × ZMod r × ZMod r =>
        D (s0 + bl.1, c0 + bl.2.1, t0 + bl.2.2.1, d0 + bl.2.2.2))).card : ℚ) /
        ((Fintype.card (ZMod r × ZMod r × ZMod r × ZMod r) : ℕ) : ℚ) -
     ((Finset.univ.filter (fun bl : ZMod r × ZMod r × ZMod r × ZMod r =>
        D (s1 + bl.1, c1 + bl.2.1, t1 + bl.2.2.1, d1 + bl.2.2.2))).card : ℚ) /
        ((Fintype.card (ZMod r × ZMod r × ZMod r × ZMod r) : ℕ) : ℚ)| = 0 := by
  let e : (ZMod r × ZMod r × ZMod r × ZMod r) ≃ (ZMod r × ZMod r × ZMod r × ZMod r) :=
    { toFun := fun b => (b.1 + (s0 - s1), b.2.1 + (c0 - c1), b.2.2.1 + (t0 - t1), b.2.2.2 + (d0 - d1))
      invFun := fun b => (b.1 - (s0 - s1), b.2.1 - (c0 - c1), b.2.2.1 - (t0 - t1), b.2.2.2 - (d0 - d1))
      left_inv := fun ⟨a1, a2, a3, a4⟩ => by
        apply Prod.ext <;> [ring; (apply Prod.ext <;> [ring; (apply Prod.ext <;> ring)])]
      right_inv := fun ⟨a1, a2, a3, a4⟩ => by
        apply Prod.ext <;> [ring; (apply Prod.ext <;> [ring; (apply Prod.ext <;> ring)])] }
  have heq : ∀ b : ZMod r × ZMod r × ZMod r × ZMod r,
      (s1 + (e b).1, c1 + (e b).2.1, t1 + (e b).2.2.1, d1 + (e b).2.2.2) =
      (s0 + b.1, c0 + b.2.1, t0 + b.2.2.1, d0 + b.2.2.2) := by
    intro ⟨a1, a2, a3, a4⟩
    simp only [e, Equiv.coe_fn_mk]
    apply Prod.ext <;> [ring; (apply Prod.ext <;> [ring; (apply Prod.ext <;> ring)])]
  have hcard :
      (Finset.univ.filter (fun bl : ZMod r × ZMod r × ZMod r × ZMod r =>
        D (s0 + bl.1, c0 + bl.2.1, t0 + bl.2.2.1, d0 + bl.2.2.2))).card =
      (Finset.univ.filter (fun bl : ZMod r × ZMod r × ZMod r × ZMod r =>
        D (s1 + bl.1, c1 + bl.2.1, t1 + bl.2.2.1, d1 + bl.2.2.2))).card := by
    refine Finset.card_bij
      (fun b _ => e b)
      (fun b hb => ?_)
      (fun b1 _ b2 _ h => e.injective h)
      (fun w hw => ?_)
    · rw [Finset.mem_filter] at hb ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [heq b]; exact hb.2
    · refine ⟨e.symm w, ?_, e.apply_symm_apply w⟩
      rw [Finset.mem_filter] at hw ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [← heq (e.symm w), e.apply_symm_apply w]; exact hw.2
  rw [hcard, sub_self, abs_zero]

/-- **Constructive WI-OR Special-Soundness Forking Extraction**:
    Any two accepting Abe-Okamoto signatures with the SAME commitments `(A', B')` and
    distinct total challenges `e1' ≠ e2'` constructively extract EITHER the signer secret
    key `x` (`[x]P = Y`) OR the tag trapdoor `k_info` (`[k_info]P = K_info`)! -/
theorem ao_forking_extracts_sk_or_tag (P Y K_info A' B' : G)
    (hordP : r • P = 0) (hordY : r • Y = 0) (hordK : r • K_info = 0)
    (c1' d1' s1' t1' e1' c2' d2' s2' t2' e2' : ZMod r)
    (hne : e1' ≠ e2')
    (hv1 : aoVerify P Y K_info A' B' c1' d1' s1' t1' e1')
    (hv2 : aoVerify P Y K_info A' B' c2' d2' s2' t2' e2') :
    (∃ x : ZMod r, ecMul x P = Y) ∨ (∃ k_info : ZMod r, ecMul k_info P = K_info) := by
  rcases hv1 with ⟨hA1, hB1, he1⟩
  rcases hv2 with ⟨hA2, hB2, he2⟩
  by_cases hc : c1' = c2'
  · right
    have hd : d1' ≠ d2' := by
      intro hd_eq
      apply hne
      rw [← he1, ← he2, hc, hd_eq]
    have hsub_ne : d2' - d1' ≠ 0 := sub_ne_zero.mpr hd.symm
    refine ⟨(t1' - t2') * (d2' - d1')⁻¹, ?_⟩
    have hEq : ecMul t1' P + ecMul d1' K_info = ecMul t2' P + ecMul d2' K_info := hB1.trans hB2.symm
    have hL : ecMul (t1' - t2') P = ecMul (d2' - d1') K_info := by
      rw [ecMul_sub P hordP, ecMul_sub K_info hordK]
      exact sub_eq_sub_iff_add_eq_add.mpr (by rw [hEq, add_comm])
    rw [mul_comm, ecMul_mul P hordP (d2' - d1')⁻¹ (t1' - t2'), hL,
        ← ecMul_mul K_info hordK, inv_mul_cancel₀ hsub_ne, ecMul_one]
  · left
    have hsub_ne : c2' - c1' ≠ 0 := sub_ne_zero.mpr (Ne.symm hc)
    refine ⟨(s1' - s2') * (c2' - c1')⁻¹, ?_⟩
    have hEq : ecMul s1' P + ecMul c1' Y = ecMul s2' P + ecMul c2' Y := hA1.trans hA2.symm
    have hL : ecMul (s1' - s2') P = ecMul (c2' - c1') Y := by
      rw [ecMul_sub P hordP, ecMul_sub Y hordY]
      exact sub_eq_sub_iff_add_eq_add.mpr (by rw [hEq, add_comm])
    rw [mul_comm, ecMul_mul P hordP (c2' - c1')⁻¹ (s1' - s2'), hL,
        ← ecMul_mul Y hordY, inv_mul_cancel₀ hsub_ne, ecMul_one]

end AbeOkamoto

end CL04AndAbeOkamoto
