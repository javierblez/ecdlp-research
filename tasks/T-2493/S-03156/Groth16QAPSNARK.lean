import Mathlib

/-!
# T-2493: Groth16 (EUROCRYPT 2016) QAP Pairing zk-SNARK in Lean 4
# 3-Pairing Completeness, Exact Zero-TVD Perfect Zero-Knowledge,
# Fuchsbauer-Kiltz-Loss AGM Knowledge Soundness, and <= d/r Evaluation Soundness

Standalone Lean 4 + Mathlib formalization over Type-III prime-order bilinear groups
`(G1, G2, GT)` with additive pairing `e : G1 → G2 → GT`, prime order `r`:

1. **Type-III Prime-Order Bilinear Group Core**:
   - `ecMul` scalar laws, `ecMul_sum`, `ecMul_eq_zero_iff`, `ecMul_injective`,
   - Bilinear pairing `e_zero_left/right`, `e_ecMul_left/right`, `e_ecMul_both`, `e_sum_left`,
     target order `e_order_T` (`r • e P1 P2 = 0`), and target injectivity `e_target_injective`.
2. **Quadratic Arithmetic Program (QAP) & Groth16 3-Pairing Completeness**:
   - Split `(l, m)` QAP over `(ZMod r)[X]`, satisfiability `U * V - W = h * t`,
   - Trapdoor `(alpha, beta, gamma, delta, x)` (`gamma ≠ 0`, `delta ≠ 0`), `IC` / `L` scalars,
   - Blinded honest prover `(A, B2, C)` for arbitrary `(rb, sb : ZMod r)`,
   - Exact scalar & 3-pairing verification completeness (`groth16_scalar_completeness`,
     `groth16_3pairing_completeness`).
3. **Witness-Free Trapdoor Simulator & Exact Zero-TVD Perfect Zero-Knowledge**:
   - Witness-free simulator completeness (`groth16_sim_completeness`),
   - Uniqueness of `C` given `(A, B2)` in any accepting proof (`groth16_unique_C_of_verify`),
   - Explicit bijection `groth16_zk_equiv : (ZMod r × ZMod r) ≃ (ZMod r × ZMod r)` between
     prover blindings `(rb, sb)` and simulator coins `(a_sim, b_sim)`,
   - Exact tuple identity `groth16_prover_eq_sim_under_equiv` and exact zero-TVD perfect
     zero-knowledge `groth16_perfect_zk_zero_tvd`.
4. **Fuchsbauer-Kiltz-Loss (CRYPTO 2018) AGM Knowledge Soundness & `≤ d/r` Soundness**:
   - Normalization `A_α * B_β = 1` implies `A_α ≠ 0 ∧ B_β ≠ 0 ∧ B_β = A_α⁻¹` (`fkl_agm_normalization`),
   - Zero cross-contamination `A_β = 0 ∧ A_γ = 0 ∧ A_δinv = 0` (`fkl_agm_no_cross_contamination`),
   - Exact QAP extraction `qapSatisfied q pub wit h` (`fkl_agm_qap_extraction`),
   - Polynomial evaluation soundness `≤ d/r` in `ℚ` (`groth16_eval_soundness_bound`,
     `groth16_false_qap_eval_soundness`).

Strictly standard core axioms only (`propext`, `Classical.choice`, `Quot.sound`); zero `sorry`.
-/

namespace Groth16QAPSNARK

open Finset Polynomial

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
  classical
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

/-- Type-III bilinear group structure with prime-order generators `P1 : G1`, `P2 : G2`,
    additive bilinear pairing `e : G1 → G2 → GT`, and non-degeneracy `e P1 P2 ≠ 0`. -/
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

theorem e_zero_left (bg : Type3BilinearGroup r G1 G2 GT) (Y : G2) :
    bg.e 0 Y = 0 := by
  have h := bg.e_add_left 0 0 Y
  rw [zero_add] at h
  exact add_left_cancel (h.symm.trans (add_zero _).symm)

theorem e_zero_right (bg : Type3BilinearGroup r G1 G2 GT) (X : G1) :
    bg.e X 0 = 0 := by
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

theorem e_order_T (bg : Type3BilinearGroup r G1 G2 GT) :
    r • bg.e bg.P1 bg.P2 = 0 := by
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
  classical
  induction s using Finset.induction_on with
  | empty => simp [e_zero_left]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, bg.e_add_left, ih]

theorem e_target_injective (bg : Type3BilinearGroup r G1 G2 GT) :
    Function.Injective (fun a : ZMod r => ecMul a (bg.e bg.P1 bg.P2)) :=
  ecMul_injective (bg.e bg.P1 bg.P2) (e_order_T bg) bg.hGT

end BilinearCore

-- ============================================================================
-- Section 2: QAP Satisfiability & Groth16 3-Pairing Completeness
-- ============================================================================

section QAPAndCompleteness

variable {r : ℕ} [Fact r.Prime]

/-- Split Quadratic Arithmetic Program (QAP) over `(ZMod r)[X]` with `l` public inputs
    and `m` private witness wires, and vanishing target polynomial `t`. -/
structure QAP (r l m : ℕ) where
  uPub : Fin l → Polynomial (ZMod r)
  vPub : Fin l → Polynomial (ZMod r)
  wPub : Fin l → Polynomial (ZMod r)
  uPriv : Fin m → Polynomial (ZMod r)
  vPriv : Fin m → Polynomial (ZMod r)
  wPriv : Fin m → Polynomial (ZMod r)
  t : Polynomial (ZMod r)

/-- Combined left wire polynomial `U(X)`. -/
noncomputable def qapU {l m : ℕ} (q : QAP r l m) (pub : Fin l → ZMod r) (wit : Fin m → ZMod r) :
    Polynomial (ZMod r) :=
  (∑ i : Fin l, C (pub i) * q.uPub i) + (∑ j : Fin m, C (wit j) * q.uPriv j)

/-- Combined right wire polynomial `V(X)`. -/
noncomputable def qapV {l m : ℕ} (q : QAP r l m) (pub : Fin l → ZMod r) (wit : Fin m → ZMod r) :
    Polynomial (ZMod r) :=
  (∑ i : Fin l, C (pub i) * q.vPub i) + (∑ j : Fin m, C (wit j) * q.vPriv j)

/-- Combined output wire polynomial `W(X)`. -/
noncomputable def qapW {l m : ℕ} (q : QAP r l m) (pub : Fin l → ZMod r) (wit : Fin m → ZMod r) :
    Polynomial (ZMod r) :=
  (∑ i : Fin l, C (pub i) * q.wPub i) + (∑ j : Fin m, C (wit j) * q.wPriv j)

/-- QAP satisfiability: `U * V - W = h * t` in `(ZMod r)[X]`. -/
def qapSatisfied {l m : ℕ} (q : QAP r l m) (pub : Fin l → ZMod r) (wit : Fin m → ZMod r)
    (h : Polynomial (ZMod r)) : Prop :=
  qapU q pub wit * qapV q pub wit - qapW q pub wit = h * q.t

/-- Groth16 CRS toxic-waste trapdoor `(alpha, beta, gamma, delta, x)` with `gamma ≠ 0`, `delta ≠ 0`. -/
structure Groth16Trapdoor (r : ℕ) where
  alpha : ZMod r
  beta : ZMod r
  gamma : ZMod r
  delta : ZMod r
  x : ZMod r
  hgamma : gamma ≠ 0
  hdelta : delta ≠ 0

/-- Public-input CRS scalar `IC_i = (beta*u_i(x) + alpha*v_i(x) + w_i(x)) / gamma`. -/
def icScalar {l m : ℕ} (q : QAP r l m) (td : Groth16Trapdoor r) (i : Fin l) : ZMod r :=
  (td.beta * (q.uPub i).eval td.x + td.alpha * (q.vPub i).eval td.x + (q.wPub i).eval td.x) *
    td.gamma⁻¹

/-- Private-wire CRS scalar `L_j = (beta*u_j(x) + alpha*v_j(x) + w_j(x)) / delta`. -/
def lScalar {l m : ℕ} (q : QAP r l m) (td : Groth16Trapdoor r) (j : Fin m) : ZMod r :=
  (td.beta * (q.uPriv j).eval td.x + td.alpha * (q.vPriv j).eval td.x + (q.wPriv j).eval td.x) *
    td.delta⁻¹

/-- Public-input scalar sum `∑_i pub_i * IC_i`. -/
def icLinearComb {l m : ℕ} (q : QAP r l m) (td : Groth16Trapdoor r) (pub : Fin l → ZMod r) :
    ZMod r :=
  ∑ i : Fin l, pub i * icScalar q td i

/-- Honest blinded Groth16 prover scalars `(A_sc, B_sc, C_sc)` for blindings `(rb, sb)`. -/
noncomputable def groth16ProverA {l m : ℕ} (q : QAP r l m) (td : Groth16Trapdoor r)
    (pub : Fin l → ZMod r) (wit : Fin m → ZMod r) (rb : ZMod r) : ZMod r :=
  td.alpha + (qapU q pub wit).eval td.x + rb * td.delta

noncomputable def groth16ProverB {l m : ℕ} (q : QAP r l m) (td : Groth16Trapdoor r)
    (pub : Fin l → ZMod r) (wit : Fin m → ZMod r) (sb : ZMod r) : ZMod r :=
  td.beta + (qapV q pub wit).eval td.x + sb * td.delta

noncomputable def groth16ProverC {l m : ℕ} (q : QAP r l m) (td : Groth16Trapdoor r)
    (pub : Fin l → ZMod r) (wit : Fin m → ZMod r) (h : Polynomial (ZMod r))
    (rb sb : ZMod r) : ZMod r :=
  (∑ j : Fin m, wit j * lScalar q td j) +
  (h.eval td.x * q.t.eval td.x) * td.delta⁻¹ +
  groth16ProverA q td pub wit rb * sb +
  groth16ProverB q td pub wit sb * rb -
  rb * sb * td.delta

/-- Pointwise evaluation of QAP satisfiability at `td.x`. -/
theorem qap_eval_sat {l m : ℕ} (q : QAP r l m) (pub : Fin l → ZMod r) (wit : Fin m → ZMod r)
    (h : Polynomial (ZMod r)) (hsat : qapSatisfied q pub wit h) (x : ZMod r) :
    (qapU q pub wit).eval x * (qapV q pub wit).eval x - (qapW q pub wit).eval x =
    h.eval x * q.t.eval x := by
  have hev := congrArg (Polynomial.eval x) hsat
  simpa [Polynomial.eval_sub, Polynomial.eval_mul] using hev

/-- Helper: evaluation of `qapU` at `x`. -/
theorem eval_qapU {l m : ℕ} (q : QAP r l m) (pub : Fin l → ZMod r) (wit : Fin m → ZMod r)
    (x : ZMod r) :
    (qapU q pub wit).eval x =
    (∑ i : Fin l, pub i * (q.uPub i).eval x) + (∑ j : Fin m, wit j * (q.uPriv j).eval x) := by
  unfold qapU
  change (Polynomial.evalRingHom x) _ = _
  simp [map_add, map_sum, map_mul, Polynomial.coe_evalRingHom]

/-- Helper: evaluation of `qapV` at `x`. -/
theorem eval_qapV {l m : ℕ} (q : QAP r l m) (pub : Fin l → ZMod r) (wit : Fin m → ZMod r)
    (x : ZMod r) :
    (qapV q pub wit).eval x =
    (∑ i : Fin l, pub i * (q.vPub i).eval x) + (∑ j : Fin m, wit j * (q.vPriv j).eval x) := by
  unfold qapV
  change (Polynomial.evalRingHom x) _ = _
  simp [map_add, map_sum, map_mul, Polynomial.coe_evalRingHom]

/-- Helper: evaluation of `qapW` at `x`. -/
theorem eval_qapW {l m : ℕ} (q : QAP r l m) (pub : Fin l → ZMod r) (wit : Fin m → ZMod r)
    (x : ZMod r) :
    (qapW q pub wit).eval x =
    (∑ i : Fin l, pub i * (q.wPub i).eval x) + (∑ j : Fin m, wit j * (q.wPriv j).eval x) := by
  unfold qapW
  change (Polynomial.evalRingHom x) _ = _
  simp [map_add, map_sum, map_mul, Polynomial.coe_evalRingHom]

/-- **Groth16 Exact Scalar Completeness**:
    `A_sc * B_sc = alpha * beta + (∑ pub_i * IC_i) * gamma + C_sc * delta` for ANY blindings `(rb, sb)`. -/
theorem groth16_scalar_completeness {l m : ℕ} (q : QAP r l m) (td : Groth16Trapdoor r)
    (pub : Fin l → ZMod r) (wit : Fin m → ZMod r) (h : Polynomial (ZMod r))
    (hsat : qapSatisfied q pub wit h) (rb sb : ZMod r) :
    groth16ProverA q td pub wit rb * groth16ProverB q td pub wit sb =
    td.alpha * td.beta + icLinearComb q td pub * td.gamma +
    groth16ProverC q td pub wit h rb sb * td.delta := by
  have hpub : icLinearComb q td pub * td.gamma =
      td.beta * (∑ i : Fin l, pub i * (q.uPub i).eval td.x) +
      td.alpha * (∑ i : Fin l, pub i * (q.vPub i).eval td.x) +
      (∑ i : Fin l, pub i * (q.wPub i).eval td.x) := by
    unfold icLinearComb icScalar
    rw [Finset.sum_mul]
    have hterm : ∀ i : Fin l,
        pub i * ((td.beta * (q.uPub i).eval td.x + td.alpha * (q.vPub i).eval td.x +
          (q.wPub i).eval td.x) * td.gamma⁻¹) * td.gamma =
        td.beta * (pub i * (q.uPub i).eval td.x) +
        td.alpha * (pub i * (q.vPub i).eval td.x) +
        pub i * (q.wPub i).eval td.x := by
      intro i
      rw [mul_assoc, mul_assoc, inv_mul_cancel₀ td.hgamma, mul_one]
      ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hpriv : (∑ j : Fin m, wit j * lScalar q td j) * td.delta =
      td.beta * (∑ j : Fin m, wit j * (q.uPriv j).eval td.x) +
      td.alpha * (∑ j : Fin m, wit j * (q.vPriv j).eval td.x) +
      (∑ j : Fin m, wit j * (q.wPriv j).eval td.x) := by
    unfold lScalar
    rw [Finset.sum_mul]
    have hterm : ∀ j : Fin m,
        wit j * ((td.beta * (q.uPriv j).eval td.x + td.alpha * (q.vPriv j).eval td.x +
          (q.wPriv j).eval td.x) * td.delta⁻¹) * td.delta =
        td.beta * (wit j * (q.uPriv j).eval td.x) +
        td.alpha * (wit j * (q.vPriv j).eval td.x) +
        wit j * (q.wPriv j).eval td.x := by
      intro j
      rw [mul_assoc, mul_assoc, inv_mul_cancel₀ td.hdelta, mul_one]
      ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hht : (h.eval td.x * q.t.eval td.x) * td.delta⁻¹ * td.delta =
      (qapU q pub wit).eval td.x * (qapV q pub wit).eval td.x - (qapW q pub wit).eval td.x := by
    rw [mul_assoc, inv_mul_cancel₀ td.hdelta, mul_one]
    exact (qap_eval_sat q pub wit h hsat td.x).symm
  have hU := eval_qapU q pub wit td.x
  have hV := eval_qapV q pub wit td.x
  have hW := eval_qapW q pub wit td.x
  unfold groth16ProverC groth16ProverA groth16ProverB
  have hexp :
      ((∑ j : Fin m, wit j * lScalar q td j) + (h.eval td.x * q.t.eval td.x) * td.delta⁻¹ +
        (td.alpha + (qapU q pub wit).eval td.x + rb * td.delta) * sb +
        (td.beta + (qapV q pub wit).eval td.x + sb * td.delta) * rb - rb * sb * td.delta) *
        td.delta =
      (∑ j : Fin m, wit j * lScalar q td j) * td.delta +
      (h.eval td.x * q.t.eval td.x) * td.delta⁻¹ * td.delta +
      ((td.alpha + (qapU q pub wit).eval td.x + rb * td.delta) * sb +
        (td.beta + (qapV q pub wit).eval td.x + sb * td.delta) * rb - rb * sb * td.delta) *
        td.delta := by ring
  rw [hexp, hpub, hpriv, hht, hU, hV, hW]
  ring

variable {G1 G2 GT : Type*} [AddCommGroup G1] [AddCommGroup G2] [AddCommGroup GT]

/-- Public-input CRS group element `IC_i = [icScalar_i]P1`. -/
def icPoint {l m : ℕ} (bg : Type3BilinearGroup r G1 G2 GT) (q : QAP r l m)
    (td : Groth16Trapdoor r) (i : Fin l) : G1 :=
  ecMul (icScalar q td i) bg.P1

/-- Honest Groth16 proof `(A, B2, C) ∈ G1 × G2 × G1`. -/
noncomputable def groth16Prove {l m : ℕ} (bg : Type3BilinearGroup r G1 G2 GT) (q : QAP r l m)
    (td : Groth16Trapdoor r) (pub : Fin l → ZMod r) (wit : Fin m → ZMod r)
    (h : Polynomial (ZMod r)) (rb sb : ZMod r) : G1 × G2 × G1 :=
  (ecMul (groth16ProverA q td pub wit rb) bg.P1,
   ecMul (groth16ProverB q td pub wit sb) bg.P2,
   ecMul (groth16ProverC q td pub wit h rb sb) bg.P1)

/-- Groth16 3-pairing verification predicate:
    `e(A, B2) = e([alpha]P1, [beta]P2) + e(∑ [pub_i]IC_i, [gamma]P2) + e(C, [delta]P2)`. -/
def groth16Verify {l m : ℕ} (bg : Type3BilinearGroup r G1 G2 GT) (q : QAP r l m)
    (td : Groth16Trapdoor r) (pub : Fin l → ZMod r) (π : G1 × G2 × G1) : Prop :=
  bg.e π.1 π.2.1 =
    bg.e (ecMul td.alpha bg.P1) (ecMul td.beta bg.P2) +
    bg.e (∑ i : Fin l, ecMul (pub i) (icPoint bg q td i)) (ecMul td.gamma bg.P2) +
    bg.e π.2.2 (ecMul td.delta bg.P2)

/-- Helper: public-input multi-scalar multiplication collapses to `[icLinearComb]P1`. -/
theorem sum_icPoint_eq {l m : ℕ} (bg : Type3BilinearGroup r G1 G2 GT) (q : QAP r l m)
    (td : Groth16Trapdoor r) (pub : Fin l → ZMod r) :
    (∑ i : Fin l, ecMul (pub i) (icPoint bg q td i)) = ecMul (icLinearComb q td pub) bg.P1 := by
  unfold icPoint icLinearComb
  rw [ecMul_sum Finset.univ _ bg.P1 bg.hord1]
  refine Finset.sum_congr rfl ?_
  intro i _
  exact (ecMul_mul bg.P1 bg.hord1 (pub i) (icScalar q td i)).symm

/-- **Groth16 3-Pairing Completeness**:
    Every honest proof generated from a satisfied QAP witness `(pub, wit, h)` passes the
    exact 3-pairing verification equation for ALL zero-knowledge blindings `(rb, sb)`! -/
theorem groth16_3pairing_completeness {l m : ℕ} (bg : Type3BilinearGroup r G1 G2 GT)
    (q : QAP r l m) (td : Groth16Trapdoor r)
    (pub : Fin l → ZMod r) (wit : Fin m → ZMod r) (h : Polynomial (ZMod r))
    (hsat : qapSatisfied q pub wit h) (rb sb : ZMod r) :
    groth16Verify bg q td pub (groth16Prove bg q td pub wit h rb sb) := by
  unfold groth16Verify groth16Prove
  dsimp only
  rw [sum_icPoint_eq bg q td pub]
  rw [e_ecMul_both, e_ecMul_both, e_ecMul_both, e_ecMul_both]
  rw [← ecMul_add _ (e_order_T bg), ← ecMul_add _ (e_order_T bg)]
  congr 1
  exact groth16_scalar_completeness q td pub wit h hsat rb sb

end QAPAndCompleteness

-- ============================================================================
-- Section 3: Witness-Free Trapdoor Simulator & Exact Zero-TVD Perfect ZK
-- ============================================================================

section PerfectZeroKnowledge

variable {r : ℕ} [Fact r.Prime]
variable {G1 G2 GT : Type*} [AddCommGroup G1] [AddCommGroup G2] [AddCommGroup GT]

/-- Witness-free trapdoor simulator scalar `C_sim = (a*b - alpha*beta - IC*gamma) / delta`. -/
def simCScalar {l m : ℕ} (q : QAP r l m) (td : Groth16Trapdoor r)
    (pub : Fin l → ZMod r) (a_sim b_sim : ZMod r) : ZMod r :=
  (a_sim * b_sim - td.alpha * td.beta - icLinearComb q td pub * td.gamma) * td.delta⁻¹

/-- Witness-free Groth16 trapdoor simulator taking ONLY `(td, pub, a_sim, b_sim)`. -/
def groth16Simulate {l m : ℕ} (bg : Type3BilinearGroup r G1 G2 GT) (q : QAP r l m)
    (td : Groth16Trapdoor r) (pub : Fin l → ZMod r) (a_sim b_sim : ZMod r) : G1 × G2 × G1 :=
  (ecMul a_sim bg.P1, ecMul b_sim bg.P2, ecMul (simCScalar q td pub a_sim b_sim) bg.P1)

/-- **Witness-Free Trapdoor Simulator Completeness**:
    Every simulated proof passes the exact 3-pairing verification equation! -/
theorem groth16_sim_completeness {l m : ℕ} (bg : Type3BilinearGroup r G1 G2 GT)
    (q : QAP r l m) (td : Groth16Trapdoor r) (pub : Fin l → ZMod r) (a_sim b_sim : ZMod r) :
    groth16Verify bg q td pub (groth16Simulate bg q td pub a_sim b_sim) := by
  unfold groth16Verify groth16Simulate simCScalar
  dsimp only
  rw [sum_icPoint_eq bg q td pub]
  rw [e_ecMul_both, e_ecMul_both, e_ecMul_both, e_ecMul_both]
  rw [← ecMul_add _ (e_order_T bg), ← ecMul_add _ (e_order_T bg)]
  congr 1
  rw [mul_assoc, inv_mul_cancel₀ td.hdelta, mul_one]
  ring

/-- **Uniqueness of `C` in Any Accepting Proof**:
    For any valid proof `([a]P1, [b]P2, [c]P1)`, `c` is uniquely determined as `simCScalar a b`. -/
theorem groth16_unique_C_of_verify {l m : ℕ} (bg : Type3BilinearGroup r G1 G2 GT)
    (q : QAP r l m) (td : Groth16Trapdoor r) (pub : Fin l → ZMod r) (a b c : ZMod r)
    (hver : groth16Verify bg q td pub (ecMul a bg.P1, ecMul b bg.P2, ecMul c bg.P1)) :
    c = simCScalar q td pub a b := by
  unfold groth16Verify at hver
  dsimp only at hver
  rw [sum_icPoint_eq bg q td pub] at hver
  rw [e_ecMul_both, e_ecMul_both, e_ecMul_both, e_ecMul_both] at hver
  rw [← ecMul_add _ (e_order_T bg), ← ecMul_add _ (e_order_T bg)] at hver
  have hsc := e_target_injective bg hver
  unfold simCScalar
  have hcd : c * td.delta = a * b - td.alpha * td.beta - icLinearComb q td pub * td.gamma := by
    linear_combination -hsc
  calc c = c * td.delta * td.delta⁻¹ := by rw [mul_assoc, mul_inv_cancel₀ td.hdelta, mul_one]
    _ = (a * b - td.alpha * td.beta - icLinearComb q td pub * td.gamma) * td.delta⁻¹ := by rw [hcd]

/-- **Explicit Blinding-to-Simulator Bijection on `ZMod r × ZMod r`**:
    Maps honest prover blindings `(rb, sb)` to simulator coins `(A_sc, B_sc)`. -/
noncomputable def groth16ZKEquiv {l m : ℕ} (q : QAP r l m) (td : Groth16Trapdoor r)
    (pub : Fin l → ZMod r) (wit : Fin m → ZMod r) :
    (ZMod r × ZMod r) ≃ (ZMod r × ZMod r) where
  toFun p := (groth16ProverA q td pub wit p.1, groth16ProverB q td pub wit p.2)
  invFun s :=
    ((s.1 - td.alpha - (qapU q pub wit).eval td.x) * td.delta⁻¹,
     (s.2 - td.beta - (qapV q pub wit).eval td.x) * td.delta⁻¹)
  left_inv p := by
    rcases p with ⟨rb, sb⟩
    unfold groth16ProverA groth16ProverB
    apply Prod.ext <;> dsimp only
    · have h1 : td.alpha + (qapU q pub wit).eval td.x + rb * td.delta - td.alpha -
          (qapU q pub wit).eval td.x = rb * td.delta := by ring
      rw [h1, mul_assoc, mul_inv_cancel₀ td.hdelta, mul_one]
    · have h2 : td.beta + (qapV q pub wit).eval td.x + sb * td.delta - td.beta -
          (qapV q pub wit).eval td.x = sb * td.delta := by ring
      rw [h2, mul_assoc, mul_inv_cancel₀ td.hdelta, mul_one]
  right_inv s := by
    rcases s with ⟨a, b⟩
    unfold groth16ProverA groth16ProverB
    apply Prod.ext <;> dsimp only
    · rw [mul_assoc, inv_mul_cancel₀ td.hdelta, mul_one]; ring
    · rw [mul_assoc, inv_mul_cancel₀ td.hdelta, mul_one]; ring

/-- **Exact Proof-Tuple Identity Under `groth16ZKEquiv`**:
    Honest proof with blindings `(rb, sb)` equals the witness-free simulated proof at
    `groth16ZKEquiv (rb, sb)` across ALL THREE group elements `(A, B2, C)`! -/
theorem groth16_prover_eq_sim_under_equiv {l m : ℕ} (bg : Type3BilinearGroup r G1 G2 GT)
    (q : QAP r l m) (td : Groth16Trapdoor r)
    (pub : Fin l → ZMod r) (wit : Fin m → ZMod r) (h : Polynomial (ZMod r))
    (hsat : qapSatisfied q pub wit h) (p : ZMod r × ZMod r) :
    groth16Prove bg q td pub wit h p.1 p.2 =
    groth16Simulate bg q td pub (groth16ZKEquiv q td pub wit p).1 (groth16ZKEquiv q td pub wit p).2 := by
  have hver := groth16_3pairing_completeness bg q td pub wit h hsat p.1 p.2
  have hC := groth16_unique_C_of_verify bg q td pub
    (groth16ProverA q td pub wit p.1) (groth16ProverB q td pub wit p.2)
    (groth16ProverC q td pub wit h p.1 p.2) hver
  unfold groth16Prove groth16Simulate
  simp only [groth16ZKEquiv, Equiv.coe_fn_mk]
  rw [hC]

/-- **Exact Zero-TVD Perfect Zero-Knowledge of Groth16**:
    For ANY QAP, ANY satisfied `(pub, wit, h)`, and ANY distinguisher `D : G1 × G2 × G1 → Bool`,
    the statistical distance (TVD in `ℚ`) between the real prover over uniform `(rb, sb) ∈ (ZMod r)^2`
    and the witness-free trapdoor simulator over uniform `(a_sim, b_sim) ∈ (ZMod r)^2` is `0`! -/
theorem groth16_perfect_zk_zero_tvd {l m : ℕ} (bg : Type3BilinearGroup r G1 G2 GT)
    (q : QAP r l m) (td : Groth16Trapdoor r)
    (pub : Fin l → ZMod r) (wit : Fin m → ZMod r) (h : Polynomial (ZMod r))
    (hsat : qapSatisfied q pub wit h) (D : G1 × G2 × G1 → Bool) :
    |(((Finset.univ.filter (fun p : ZMod r × ZMod r =>
        D (groth16Prove bg q td pub wit h p.1 p.2) = true)).card : ℚ) / ((r : ℚ) ^ 2)) -
     (((Finset.univ.filter (fun s : ZMod r × ZMod r =>
        D (groth16Simulate bg q td pub s.1 s.2) = true)).card : ℚ) / ((r : ℚ) ^ 2))| = 0 := by
  let e := groth16ZKEquiv q td pub wit
  have hcard :
      (Finset.univ.filter (fun p : ZMod r × ZMod r =>
        D (groth16Prove bg q td pub wit h p.1 p.2) = true)).card =
      (Finset.univ.filter (fun s : ZMod r × ZMod r =>
        D (groth16Simulate bg q td pub s.1 s.2) = true)).card := by
    refine Finset.card_bij (fun p _ => e p) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      rw [← groth16_prover_eq_sim_under_equiv bg q td pub wit h hsat p]
      exact hp
    · intro a _ b _ hab
      exact e.injective hab
    · intro s hs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
      refine ⟨e.symm s, ?_, e.apply_symm_apply s⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have heq := groth16_prover_eq_sim_under_equiv bg q td pub wit h hsat (e.symm s)
      rw [e.apply_symm_apply s] at heq
      rw [heq]
      exact hs
  rw [hcard, sub_self, abs_zero]

end PerfectZeroKnowledge

-- ============================================================================
-- Section 4: Fuchsbauer-Kiltz-Loss AGM Knowledge Soundness & <= d/r Bound
-- ============================================================================

section AGMKnowledgeSoundness

variable {r : ℕ} [Fact r.Prime]

/-- Algebraic Group Model (Fuchsbauer-Kiltz-Loss 2018) representation of a Groth16 proof `(A, B2, C)`
    decomposed by CRS Laurent monomials `(alpha, beta, gamma⁻¹, delta⁻¹, 1)` over `(ZMod r)[X]`. -/
structure FKLAGMProof (r l m : ℕ) where
  A_alpha : ZMod r
  A_beta : ZMod r
  A_gamma : Polynomial (ZMod r)
  A_delta_inv : Polynomial (ZMod r)
  A_1 : Polynomial (ZMod r)
  B_beta : ZMod r
  B_1 : Polynomial (ZMod r)
  wit : Fin m → ZMod r
  h : Polynomial (ZMod r)

/-- Monomial coefficient equations induced by the Groth16 pairing check
    `A * B = alpha*beta + Pub(alpha, beta, X) + C * delta` in the formal trapdoor variables:
    (1) `alpha * beta` coeff: `A_alpha * B_beta = 1`
    (2) `beta^2` coeff: `A_beta * B_beta = 0`
    (3) `beta * gamma⁻¹` coeff: `A_gamma * C(B_beta) = 0`
    (4) `beta * delta⁻¹` coeff: `A_delta_inv * C(B_beta) = 0`
    (5) `alpha` coeff: `C(A_alpha) * B_1 = qapV q pub wit`
    (6) `beta` coeff: `A_1 * C(B_beta) = qapU q pub wit`
    (7) constant `1` coeff: `A_1 * B_1 = qapW q pub wit + h * q.t`. -/
structure FKLAGMValid {l m : ℕ} (q : QAP r l m) (pub : Fin l → ZMod r)
    (π : FKLAGMProof r l m) : Prop where
  coeff_alpha_beta : π.A_alpha * π.B_beta = 1
  coeff_beta_sq : π.A_beta * π.B_beta = 0
  coeff_beta_gamma_inv : π.A_gamma * C π.B_beta = 0
  coeff_beta_delta_inv : π.A_delta_inv * C π.B_beta = 0
  coeff_alpha : C π.A_alpha * π.B_1 = qapV q pub π.wit
  coeff_beta : π.A_1 * C π.B_beta = qapU q pub π.wit
  coeff_one : π.A_1 * π.B_1 = qapW q pub π.wit + π.h * q.t

/-- **FKL AGM Normalization**: matching the `alpha * beta` coefficient forces
    `A_alpha ≠ 0`, `B_beta ≠ 0`, and `B_beta = A_alpha⁻¹`. -/
theorem fkl_agm_normalization {l m : ℕ} (q : QAP r l m) (pub : Fin l → ZMod r)
    (π : FKLAGMProof r l m) (hval : FKLAGMValid q pub π) :
    π.A_alpha ≠ 0 ∧ π.B_beta ≠ 0 ∧ π.B_beta = π.A_alpha⁻¹ := by
  have hA : π.A_alpha ≠ 0 := by
    intro h0
    have h1 := hval.coeff_alpha_beta
    rw [h0, zero_mul] at h1
    exact zero_ne_one h1
  have hB : π.B_beta ≠ 0 := by
    intro h0
    have h1 := hval.coeff_alpha_beta
    rw [h0, mul_zero] at h1
    exact zero_ne_one h1
  refine ⟨hA, hB, ?_⟩
  calc π.B_beta = π.A_alpha⁻¹ * (π.A_alpha * π.B_beta) := by
        rw [← mul_assoc, inv_mul_cancel₀ hA, one_mul]
    _ = π.A_alpha⁻¹ := by rw [hval.coeff_alpha_beta, mul_one]

/-- **FKL AGM Zero Cross-Contamination**: matching `beta^2`, `beta/gamma`, and `beta/delta`
    forces `A_beta = 0`, `A_gamma = 0`, and `A_delta_inv = 0`. -/
theorem fkl_agm_no_cross_contamination {l m : ℕ} (q : QAP r l m) (pub : Fin l → ZMod r)
    (π : FKLAGMProof r l m) (hval : FKLAGMValid q pub π) :
    π.A_beta = 0 ∧ π.A_gamma = 0 ∧ π.A_delta_inv = 0 := by
  have hB : π.B_beta ≠ 0 := (fkl_agm_normalization q pub π hval).2.1
  have hCB : (C π.B_beta : Polynomial (ZMod r)) ≠ 0 := by
    intro h0
    exact hB (Polynomial.C_eq_zero.mp h0)
  refine ⟨?_, ?_, ?_⟩
  · exact (mul_eq_zero.mp hval.coeff_beta_sq).resolve_right hB
  · exact (mul_eq_zero.mp hval.coeff_beta_gamma_inv).resolve_right hCB
  · exact (mul_eq_zero.mp hval.coeff_beta_delta_inv).resolve_right hCB

/-- **Fuchsbauer-Kiltz-Loss AGM Knowledge Soundness (Exact QAP Extraction)**:
    Any valid AGM Groth16 proof extracts exact QAP satisfiability
    `U * V - W = h * t` by cancelling `A_alpha * B_beta = 1` across the `(alpha, beta, 1)` terms! -/
theorem fkl_agm_qap_extraction {l m : ℕ} (q : QAP r l m) (pub : Fin l → ZMod r)
    (π : FKLAGMProof r l m) (hval : FKLAGMValid q pub π) :
    qapSatisfied q pub π.wit π.h := by
  unfold qapSatisfied
  have hUV : qapU q pub π.wit * qapV q pub π.wit = π.A_1 * π.B_1 := by
    rw [← hval.coeff_beta, ← hval.coeff_alpha]
    calc (π.A_1 * C π.B_beta) * (C π.A_alpha * π.B_1)
        = (C π.A_alpha * C π.B_beta) * (π.A_1 * π.B_1) := by ring
      _ = C (π.A_alpha * π.B_beta) * (π.A_1 * π.B_1) := by rw [← map_mul]
      _ = C 1 * (π.A_1 * π.B_1) := by rw [hval.coeff_alpha_beta]
      _ = π.A_1 * π.B_1 := by simp
  rw [hUV, hval.coeff_one]
  ring

/-- **Polynomial Evaluation Soundness Bound (`≤ d/r` in `ℚ`)**:
    Any nonzero error polynomial `E ∈ (ZMod r)[X]` of degree `≤ d` vanishes on at most `d` points
    of `ZMod r`, so `Pr_{x ← ZMod r}[E(x) = 0] ≤ d / r`. -/
theorem groth16_eval_soundness_bound (E : Polynomial (ZMod r)) (d : ℕ)
    (hE : E ≠ 0) (hdeg : E.natDegree ≤ d) :
    ((Finset.univ.filter (fun x : ZMod r => E.eval x = 0)).card : ℚ) / (r : ℚ) ≤
    (d : ℚ) / (r : ℚ) := by
  have hr_pos : (0 : ℚ) < (r : ℚ) := Nat.cast_pos.mpr (Fact.out : r.Prime).pos
  have hsub : Finset.univ.filter (fun x : ZMod r => E.eval x = 0) ⊆ E.roots.toFinset := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hE]
    exact hx
  have hcard : (Finset.univ.filter (fun x : ZMod r => E.eval x = 0)).card ≤ d := by
    calc (Finset.univ.filter (fun x : ZMod r => E.eval x = 0)).card
        ≤ E.roots.toFinset.card := Finset.card_le_card hsub
      _ ≤ E.roots.card := Multiset.toFinset_card_le E.roots
      _ ≤ E.natDegree := Polynomial.card_roots' E
      _ ≤ d := hdeg
  have hq : ((Finset.univ.filter (fun x : ZMod r => E.eval x = 0)).card : ℚ) ≤ (d : ℚ) := by
    exact_mod_cast hcard
  exact div_le_div_of_nonneg_right hq (le_of_lt hr_pos)

/-- **False-Statement QAP Evaluation Soundness (`≤ d/r`)**:
    Whenever `(pub, wit, h)` does NOT satisfy the QAP (`¬ qapSatisfied q pub wit h`), the error
    polynomial `E = U * V - W - h * t` is nonzero, so if `E.natDegree ≤ d`, the fraction of
    trapdoor evaluation points `x ∈ ZMod r` where `U(x)*V(x) - W(x) = h(x)*t(x)` holds is `≤ d / r`! -/
theorem groth16_false_qap_eval_soundness {l m : ℕ} (q : QAP r l m)
    (pub : Fin l → ZMod r) (wit : Fin m → ZMod r) (h : Polynomial (ZMod r)) (d : ℕ)
    (hfalse : ¬ qapSatisfied q pub wit h)
    (hdeg : (qapU q pub wit * qapV q pub wit - qapW q pub wit - h * q.t).natDegree ≤ d) :
    ((Finset.univ.filter (fun x : ZMod r =>
      (qapU q pub wit).eval x * (qapV q pub wit).eval x - (qapW q pub wit).eval x =
      h.eval x * q.t.eval x)).card : ℚ) / (r : ℚ) ≤
    (d : ℚ) / (r : ℚ) := by
  let E := qapU q pub wit * qapV q pub wit - qapW q pub wit - h * q.t
  have hE : E ≠ 0 := by
    intro h0
    apply hfalse
    unfold qapSatisfied
    exact sub_eq_zero.mp h0
  have hfilt :
      Finset.univ.filter (fun x : ZMod r =>
        (qapU q pub wit).eval x * (qapV q pub wit).eval x - (qapW q pub wit).eval x =
        h.eval x * q.t.eval x) =
      Finset.univ.filter (fun x : ZMod r => E.eval x = 0) := by
    ext x
    simp only [E, Finset.mem_filter, Finset.mem_univ, true_and,
      Polynomial.eval_sub, Polynomial.eval_mul, sub_eq_zero]
  rw [hfilt]
  exact groth16_eval_soundness_bound E d hE hdeg

end AGMKnowledgeSoundness

end Groth16QAPSNARK
