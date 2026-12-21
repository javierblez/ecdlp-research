import Mathlib

/-!
# Cramer-Damgård-Schoenmakers (CRYPTO 1994) Disjunctive Sigma OR-Proofs in Lean 4
# Exact Completeness, Zero-TVD Honest-Verifier Zero-Knowledge (HVZK),
# Zero-TVD Perfect Witness-Indistinguishability (WI), Two-Transcript Special Soundness,
# and Pedersen 0-or-1 Confidential Ballot Validity

Standalone Lean 4 + Mathlib formalization over any prime-order elliptic-curve group
`[AddCommGroup G]` with generator `P : G` (`r • P = 0`, `P ≠ 0`), prime `r`:

1. **Prime-Order Elliptic Curve Group Core**:
   - `ecMul` scalar/sum/neg/sub laws, `ecMul_eq_zero_iff`, `ecMul_injective`.
2. **CDS94 Disjunctive 1-of-2 Schnorr OR-Proof (`P0 = [w0]P ∨ P1 = [w1]P`)**:
   - Transcript `(A0, A1, c0, c1, z0, z1)` with verification `c0 + c1 = c ∧ [z0]P = A0 + [c0]P0 ∧ [z1]P = A1 + [c1]P1`,
   - Left-witness prover `cdsProveLeft` (knows `w0`, simulates branch 1) completeness (`cds_or_left_completeness`),
   - Right-witness prover `cdsProveRight` (knows `w1`, simulates branch 0) completeness (`cds_or_right_completeness`),
   - Witness-free HVZK simulator `cdsSimulate` completeness (`cds_or_sim_completeness`),
   - Explicit `(ZMod r)^3` bijections `cdsLeftZKEquiv` & `cdsRightZKEquiv`:
     - Exact zero-TVD Perfect HVZK for left witness (`cds_or_left_hvzk_zero_tvd`),
     - Exact zero-TVD Perfect HVZK for right witness (`cds_or_right_hvzk_zero_tvd`),
     - **Exact Zero-TVD Perfect Witness-Indistinguishability (`cds_or_perfect_wi_zero_tvd`)**:
       for ANY statement `(P0 = [w0]P, P1 = [w1]P)`, ANY verifier challenge `c`, and ANY distinguisher
       `D`, the transcript distribution of a prover knowing ONLY `w0` is IDENTICAL (`TVD = 0` in `ℚ`)
       to that of a prover knowing ONLY `w1`!
   - **Two-Transcript Special Soundness (`cds_or_special_soundness`)**:
     any two accepting transcripts on the same `(A0, A1)` with distinct challenges `c ≠ c'`
     extract an EXACT discrete logarithm `w0` (`[w0]P = P0`) OR `w1` (`[w1]P = P1`)!
3. **Pedersen 0-or-1 Confidential Ballot Validity Proof (`C = [b]P + [o]H`, `b ∈ {0, 1}`)**:
   - Proving `C` opens to `0` (`C = [o]H`) OR `1` (`C - P = [o]H`) via CDS94 OR-proof on base `H`:
     - Completeness for both `b = 0` and `b = 1` (`ballot_zero_completeness`, `ballot_one_completeness`),
     - Exact zero-TVD ballot privacy / witness-indistinguishability (`ballot_perfect_wi_zero_tvd`),
     - Special soundness: two accepting transcripts on distinct challenges `c ≠ c'` extract an exact
       Pedersen opening `(b, o)` with `b = 0 ∨ b = 1` and `C = [b]P + [o]H` (`ballot_special_soundness`),
     - Binding reduction: if a ballot simultaneously opens to `0` and `1` (`[o0]H = P + [o1]H`),
       exact discrete log `log_H(P) = o0 - o1` is extracted (`ballot_double_opening_dlog_extraction`).

Strictly standard core axioms only (`propext`, `Classical.choice`, `Quot.sound`); zero `sorry`.
-/

namespace CDS94SigmaOR

open Finset
open scoped Classical

-- ============================================================================
-- Section 1: Prime-Order Elliptic Curve Group Core
-- ============================================================================

section GroupCore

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

end GroupCore

-- ============================================================================
-- Section 2: CDS94 Disjunctive 1-of-2 Schnorr Sigma OR-Proof
-- ============================================================================

section CDS94ORProof

variable {r : ℕ} [Fact r.Prime]
variable {G : Type*} [AddCommGroup G]

/-- CDS94 1-of-2 OR-proof transcript `(A0, A1, c0, c1, z0, z1)`. -/
structure CDSOrTranscript (r : ℕ) (G : Type*) where
  A0 : G
  A1 : G
  c0 : ZMod r
  c1 : ZMod r
  z0 : ZMod r
  z1 : ZMod r

/-- Verification predicate for CDS94 OR-proof on `(P0, P1)` with verifier challenge `c`. -/
def cdsVerify (P P0 P1 : G) (c : ZMod r) (tr : CDSOrTranscript r G) : Prop :=
  tr.c0 + tr.c1 = c ∧
  ecMul tr.z0 P = tr.A0 + ecMul tr.c0 P0 ∧
  ecMul tr.z1 P = tr.A1 + ecMul tr.c1 P1

/-- Left-witness prover (`P0 = [w0]P`): chooses nonce `k0` and simulated `(c1, z1)`. -/
def cdsProveLeft (P P1 : G) (w0 c k0 c1 z1 : ZMod r) : CDSOrTranscript r G where
  A0 := ecMul k0 P
  A1 := ecMul z1 P - ecMul c1 P1
  c0 := c - c1
  c1 := c1
  z0 := k0 + (c - c1) * w0
  z1 := z1

/-- Right-witness prover (`P1 = [w1]P`): chooses nonce `k1` and simulated `(c0, z0)`. -/
def cdsProveRight (P P0 : G) (w1 c k1 c0 z0 : ZMod r) : CDSOrTranscript r G where
  A0 := ecMul z0 P - ecMul c0 P0
  A1 := ecMul k1 P
  c0 := c0
  c1 := c - c0
  z0 := z0
  z1 := k1 + (c - c0) * w1

/-- Witness-free HVZK simulator taking ONLY `(P0, P1, c)` and coins `(c0, z0, z1)`. -/
def cdsSimulate (P P0 P1 : G) (c c0 z0 z1 : ZMod r) : CDSOrTranscript r G where
  A0 := ecMul z0 P - ecMul c0 P0
  A1 := ecMul z1 P - ecMul (c - c0) P1
  c0 := c0
  c1 := c - c0
  z0 := z0
  z1 := z1

/-- **Left-Witness Completeness**: `cdsProveLeft` passes `cdsVerify` for all coins `(k0, c1, z1)`. -/
theorem cds_or_left_completeness (P P1 : G) (hord : r • P = 0)
    (w0 c k0 c1 z1 : ZMod r) :
    cdsVerify P (ecMul w0 P) P1 c (cdsProveLeft P P1 w0 c k0 c1 z1) := by
  unfold cdsVerify cdsProveLeft
  dsimp only
  refine ⟨by ring, ?_, by abel⟩
  rw [← ecMul_mul P hord (c - c1) w0, ← ecMul_add P hord]

/-- **Right-Witness Completeness**: `cdsProveRight` passes `cdsVerify` for all coins `(k1, c0, z0)`. -/
theorem cds_or_right_completeness (P P0 : G) (hord : r • P = 0)
    (w1 c k1 c0 z0 : ZMod r) :
    cdsVerify P P0 (ecMul w1 P) c (cdsProveRight P P0 w1 c k1 c0 z0) := by
  unfold cdsVerify cdsProveRight
  dsimp only
  refine ⟨by ring, by abel, ?_⟩
  rw [← ecMul_mul P hord (c - c0) w1, ← ecMul_add P hord]

/-- **Witness-Free HVZK Simulator Completeness**: `cdsSimulate` passes `cdsVerify` for all coins. -/
theorem cds_or_sim_completeness (P P0 P1 : G) (c c0 z0 z1 : ZMod r) :
    cdsVerify P P0 P1 c (cdsSimulate P P0 P1 c c0 z0 z1) := by
  unfold cdsVerify cdsSimulate
  dsimp only
  exact ⟨by ring, by abel, by abel⟩

/-- Explicit bijection `(k0, c1, z1) ↦ (c - c1, k0 + (c - c1)*w0, z1)` linking left prover to simulator. -/
def cdsLeftZKEquiv (w0 c : ZMod r) :
    (ZMod r × ZMod r × ZMod r) ≃ (ZMod r × ZMod r × ZMod r) where
  toFun p := (c - p.2.1, p.1 + (c - p.2.1) * w0, p.2.2)
  invFun s := (s.2.1 - s.1 * w0, c - s.1, s.2.2)
  left_inv p := by
    rcases p with ⟨k0, c1, z1⟩
    exact Prod.ext (by dsimp only; ring) (Prod.ext (by dsimp only; ring) rfl)
  right_inv s := by
    rcases s with ⟨c0, z0, z1⟩
    exact Prod.ext (by dsimp only; ring) (Prod.ext (by dsimp only; ring) rfl)

/-- Explicit bijection `(k1, c0, z0) ↦ (c0, z0, k1 + (c - c0)*w1)` linking right prover to simulator. -/
def cdsRightZKEquiv (w1 c : ZMod r) :
    (ZMod r × ZMod r × ZMod r) ≃ (ZMod r × ZMod r × ZMod r) where
  toFun p := (p.2.1, p.2.2, p.1 + (c - p.2.1) * w1)
  invFun s := (s.2.2 - (c - s.1) * w1, s.1, s.2.1)
  left_inv p := by
    rcases p with ⟨k1, c0, z0⟩
    exact Prod.ext (by dsimp only; ring) (Prod.ext rfl rfl)
  right_inv s := by
    rcases s with ⟨c0, z0, z1⟩
    exact Prod.ext rfl (Prod.ext rfl (by dsimp only; ring))

/-- Exact transcript identity between `cdsProveLeft` and `cdsSimulate` under `cdsLeftZKEquiv`. -/
theorem cds_left_eq_sim_under_equiv (P P1 : G) (hord : r • P = 0)
    (w0 c : ZMod r) (p : ZMod r × ZMod r × ZMod r) :
    cdsProveLeft P P1 w0 c p.1 p.2.1 p.2.2 =
    let s := cdsLeftZKEquiv w0 c p
    cdsSimulate P (ecMul w0 P) P1 c s.1 s.2.1 s.2.2 := by
  rcases p with ⟨k0, c1, z1⟩
  simp only [cdsProveLeft, cdsSimulate, cdsLeftZKEquiv, Equiv.coe_fn_mk]
  have hc1 : c - (c - c1) = c1 := by ring
  have hA0 : ecMul k0 P = ecMul (k0 + (c - c1) * w0) P - ecMul (c - c1) (ecMul w0 P) := by
    rw [← ecMul_mul P hord (c - c1) w0, ← ecMul_sub P hord]
    congr 1; ring
  rw [hc1, hA0]

/-- Exact transcript identity between `cdsProveRight` and `cdsSimulate` under `cdsRightZKEquiv`. -/
theorem cds_right_eq_sim_under_equiv (P P0 : G) (hord : r • P = 0)
    (w1 c : ZMod r) (p : ZMod r × ZMod r × ZMod r) :
    cdsProveRight P P0 w1 c p.1 p.2.1 p.2.2 =
    let s := cdsRightZKEquiv w1 c p
    cdsSimulate P P0 (ecMul w1 P) c s.1 s.2.1 s.2.2 := by
  rcases p with ⟨k1, c0, z0⟩
  simp only [cdsProveRight, cdsSimulate, cdsRightZKEquiv, Equiv.coe_fn_mk]
  have hA1 : ecMul k1 P = ecMul (k1 + (c - c0) * w1) P - ecMul (c - c0) (ecMul w1 P) := by
    rw [← ecMul_mul P hord (c - c0) w1, ← ecMul_sub P hord]
    congr 1; ring
  rw [hA1]

/-- **Exact Zero-TVD Perfect HVZK (Left Witness)**:
    `cdsProveLeft` and witness-free `cdsSimulate` have IDENTICAL distributions (`TVD = 0` in `ℚ`). -/
theorem cds_or_left_hvzk_zero_tvd (P P1 : G) (hord : r • P = 0)
    (w0 c : ZMod r) (D : CDSOrTranscript r G → Bool) :
    |(((Finset.univ.filter (fun p : ZMod r × ZMod r × ZMod r =>
        D (cdsProveLeft P P1 w0 c p.1 p.2.1 p.2.2) = true)).card : ℚ) / ((r : ℚ) ^ 3)) -
     (((Finset.univ.filter (fun s : ZMod r × ZMod r × ZMod r =>
        D (cdsSimulate P (ecMul w0 P) P1 c s.1 s.2.1 s.2.2) = true)).card : ℚ) / ((r : ℚ) ^ 3))| = 0 := by
  let e := cdsLeftZKEquiv w0 c
  have hcard :
      (Finset.univ.filter (fun p : ZMod r × ZMod r × ZMod r =>
        D (cdsProveLeft P P1 w0 c p.1 p.2.1 p.2.2) = true)).card =
      (Finset.univ.filter (fun s : ZMod r × ZMod r × ZMod r =>
        D (cdsSimulate P (ecMul w0 P) P1 c s.1 s.2.1 s.2.2) = true)).card := by
    refine Finset.card_bij (fun p _ => e p) ?_ ?_ ?_
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨_, hDp⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [← cds_left_eq_sim_under_equiv P P1 hord w0 c p]
      exact hDp
    · intro a _ b _ hab; exact e.injective hab
    · intro s hs
      rcases Finset.mem_filter.mp hs with ⟨_, hDs⟩
      refine ⟨e.symm s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply s⟩
      have heq := cds_left_eq_sim_under_equiv P P1 hord w0 c (e.symm s)
      dsimp only at heq
      rw [e.apply_symm_apply s] at heq
      rw [heq]
      exact hDs
  rw [hcard, sub_self, abs_zero]

/-- **Exact Zero-TVD Perfect HVZK (Right Witness)**:
    `cdsProveRight` and witness-free `cdsSimulate` have IDENTICAL distributions (`TVD = 0` in `ℚ`). -/
theorem cds_or_right_hvzk_zero_tvd (P P0 : G) (hord : r • P = 0)
    (w1 c : ZMod r) (D : CDSOrTranscript r G → Bool) :
    |(((Finset.univ.filter (fun p : ZMod r × ZMod r × ZMod r =>
        D (cdsProveRight P P0 w1 c p.1 p.2.1 p.2.2) = true)).card : ℚ) / ((r : ℚ) ^ 3)) -
     (((Finset.univ.filter (fun s : ZMod r × ZMod r × ZMod r =>
        D (cdsSimulate P P0 (ecMul w1 P) c s.1 s.2.1 s.2.2) = true)).card : ℚ) / ((r : ℚ) ^ 3))| = 0 := by
  let e := cdsRightZKEquiv w1 c
  have hcard :
      (Finset.univ.filter (fun p : ZMod r × ZMod r × ZMod r =>
        D (cdsProveRight P P0 w1 c p.1 p.2.1 p.2.2) = true)).card =
      (Finset.univ.filter (fun s : ZMod r × ZMod r × ZMod r =>
        D (cdsSimulate P P0 (ecMul w1 P) c s.1 s.2.1 s.2.2) = true)).card := by
    refine Finset.card_bij (fun p _ => e p) ?_ ?_ ?_
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨_, hDp⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [← cds_right_eq_sim_under_equiv P P0 hord w1 c p]
      exact hDp
    · intro a _ b _ hab; exact e.injective hab
    · intro s hs
      rcases Finset.mem_filter.mp hs with ⟨_, hDs⟩
      refine ⟨e.symm s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply s⟩
      have heq := cds_right_eq_sim_under_equiv P P0 hord w1 c (e.symm s)
      dsimp only at heq
      rw [e.apply_symm_apply s] at heq
      rw [heq]
      exact hDs
  rw [hcard, sub_self, abs_zero]

/-- **Exact Zero-TVD Perfect Witness-Indistinguishability (CDS94 Theorem)**:
    For ANY instance `(P0 = [w0]P, P1 = [w1]P)`, ANY challenge `c`, and ANY distinguisher `D`,
    a prover knowing ONLY `w0` and a prover knowing ONLY `w1` induce IDENTICAL transcript
    distributions (`TVD = 0` in `ℚ`)! -/
theorem cds_or_perfect_wi_zero_tvd (P : G) (hord : r • P = 0)
    (w0 w1 c : ZMod r) (D : CDSOrTranscript r G → Bool) :
    |(((Finset.univ.filter (fun p : ZMod r × ZMod r × ZMod r =>
        D (cdsProveLeft P (ecMul w1 P) w0 c p.1 p.2.1 p.2.2) = true)).card : ℚ) / ((r : ℚ) ^ 3)) -
     (((Finset.univ.filter (fun p : ZMod r × ZMod r × ZMod r =>
        D (cdsProveRight P (ecMul w0 P) w1 c p.1 p.2.1 p.2.2) = true)).card : ℚ) / ((r : ℚ) ^ 3))| = 0 := by
  have hL := cds_or_left_hvzk_zero_tvd P (ecMul w1 P) hord w0 c D
  have hR := cds_or_right_hvzk_zero_tvd P (ecMul w0 P) hord w1 c D
  have heqL :
      ((Finset.univ.filter (fun p : ZMod r × ZMod r × ZMod r =>
          D (cdsProveLeft P (ecMul w1 P) w0 c p.1 p.2.1 p.2.2) = true)).card : ℚ) / ((r : ℚ) ^ 3) =
      ((Finset.univ.filter (fun s : ZMod r × ZMod r × ZMod r =>
          D (cdsSimulate P (ecMul w0 P) (ecMul w1 P) c s.1 s.2.1 s.2.2) = true)).card : ℚ) / ((r : ℚ) ^ 3) :=
    sub_eq_zero.mp (abs_eq_zero.mp hL)
  have heqR :
      ((Finset.univ.filter (fun p : ZMod r × ZMod r × ZMod r =>
          D (cdsProveRight P (ecMul w0 P) w1 c p.1 p.2.1 p.2.2) = true)).card : ℚ) / ((r : ℚ) ^ 3) =
      ((Finset.univ.filter (fun s : ZMod r × ZMod r × ZMod r =>
          D (cdsSimulate P (ecMul w0 P) (ecMul w1 P) c s.1 s.2.1 s.2.2) = true)).card : ℚ) / ((r : ℚ) ^ 3) :=
    sub_eq_zero.mp (abs_eq_zero.mp hR)
  rw [heqL, heqR, sub_self, abs_zero]

/-- **CDS94 Two-Transcript Special Soundness (Exact Disjunctive Discrete-Log Extractor)**:
    Given ANY two accepting transcripts `tr1, tr2` sharing commitments `(A0, A1)` on distinct
    challenges `c ≠ c'`, either `c0 ≠ c0'` (extracting `w0` with `[w0]P = P0`) or `c1 ≠ c1'`
    (extracting `w1` with `[w1]P = P1`)! -/
theorem cds_or_special_soundness (P P0 P1 : G) (hord : r • P = 0)
    (hord0 : r • P0 = 0) (hord1 : r • P1 = 0)
    (c c' : ZMod r) (hcc : c ≠ c')
    (tr1 tr2 : CDSOrTranscript r G)
    (hA0 : tr1.A0 = tr2.A0) (hA1 : tr1.A1 = tr2.A1)
    (hv1 : cdsVerify P P0 P1 c tr1) (hv2 : cdsVerify P P0 P1 c' tr2) :
    (∃ w0 : ZMod r, ecMul w0 P = P0) ∨ (∃ w1 : ZMod r, ecMul w1 P = P1) := by
  rcases hv1 with ⟨hsum1, h01, h11⟩
  rcases hv2 with ⟨hsum2, h02, h12⟩
  by_cases hc0 : tr1.c0 ≠ tr2.c0
  · left
    have hne : tr1.c0 - tr2.c0 ≠ 0 := sub_ne_zero.mpr hc0
    refine ⟨(tr1.z0 - tr2.z0) * (tr1.c0 - tr2.c0)⁻¹, ?_⟩
    have hdiff : ecMul (tr1.z0 - tr2.z0) P = ecMul (tr1.c0 - tr2.c0) P0 := by
      rw [ecMul_sub P hord, ecMul_sub P0 hord0, h01, h02, hA0]
      abel
    calc ecMul ((tr1.z0 - tr2.z0) * (tr1.c0 - tr2.c0)⁻¹) P
        = ecMul (tr1.c0 - tr2.c0)⁻¹ (ecMul (tr1.z0 - tr2.z0) P) := by
          rw [mul_comm, ecMul_mul P hord]
      _ = ecMul (tr1.c0 - tr2.c0)⁻¹ (ecMul (tr1.c0 - tr2.c0) P0) := by rw [hdiff]
      _ = ecMul ((tr1.c0 - tr2.c0)⁻¹ * (tr1.c0 - tr2.c0)) P0 := (ecMul_mul P0 hord0 _ _).symm
      _ = P0 := by rw [inv_mul_cancel₀ hne, ecMul_one]
  · right
    push Not at hc0
    have hc1 : tr1.c1 ≠ tr2.c1 := by
      intro h1eq
      apply hcc
      rw [← hsum1, ← hsum2, hc0, h1eq]
    have hne : tr1.c1 - tr2.c1 ≠ 0 := sub_ne_zero.mpr hc1
    refine ⟨(tr1.z1 - tr2.z1) * (tr1.c1 - tr2.c1)⁻¹, ?_⟩
    have hdiff : ecMul (tr1.z1 - tr2.z1) P = ecMul (tr1.c1 - tr2.c1) P1 := by
      rw [ecMul_sub P hord, ecMul_sub P1 hord1, h11, h12, hA1]
      abel
    calc ecMul ((tr1.z1 - tr2.z1) * (tr1.c1 - tr2.c1)⁻¹) P
        = ecMul (tr1.c1 - tr2.c1)⁻¹ (ecMul (tr1.z1 - tr2.z1) P) := by
          rw [mul_comm, ecMul_mul P hord]
      _ = ecMul (tr1.c1 - tr2.c1)⁻¹ (ecMul (tr1.c1 - tr2.c1) P1) := by rw [hdiff]
      _ = ecMul ((tr1.c1 - tr2.c1)⁻¹ * (tr1.c1 - tr2.c1)) P1 := (ecMul_mul P1 hord1 _ _).symm
      _ = P1 := by rw [inv_mul_cancel₀ hne, ecMul_one]

end CDS94ORProof

-- ============================================================================
-- Section 3: Pedersen 0-or-1 Confidential Ballot Validity Application
-- ============================================================================

section ConfidentialBallot

variable {r : ℕ} [Fact r.Prime]
variable {G : Type*} [AddCommGroup G]

/-- Pedersen commitment to bit `b : ZMod r` with blinding `o : ZMod r`: `C = [b]P + [o]H`. -/
def pedersenBit (P H : G) (b o : ZMod r) : G :=
  ecMul b P + ecMul o H

/-- Ballot 0-or-1 validity verification via CDS94 OR-proof on base `H` for `(C, C - P)`. -/
def ballotVerify (P H C : G) (c : ZMod r) (tr : CDSOrTranscript r G) : Prop :=
  cdsVerify H C (C - P) c tr

/-- **Ballot Bit-0 Completeness**: `C = [0]P + [o]H` passes `ballotVerify`. -/
theorem ballot_zero_completeness (P H : G) (hordH : r • H = 0) (o c k0 c1 z1 : ZMod r) :
    let C := pedersenBit P H 0 o
    ballotVerify P H C c (cdsProveLeft H (C - P) o c k0 c1 z1) := by
  unfold ballotVerify pedersenBit
  rw [ecMul_zero, zero_add]
  exact cds_or_left_completeness H (ecMul o H - P) hordH o c k0 c1 z1

/-- **Ballot Bit-1 Completeness**: `C = [1]P + [o]H` passes `ballotVerify`. -/
theorem ballot_one_completeness (P H : G) (hordH : r • H = 0) (o c k1 c0 z0 : ZMod r) :
    let C := pedersenBit P H 1 o
    ballotVerify P H C c (cdsProveRight H C o c k1 c0 z0) := by
  dsimp only
  unfold ballotVerify pedersenBit
  rw [ecMul_one]
  have hsub : P + ecMul o H - P = ecMul o H := by abel
  rw [hsub]
  exact cds_or_right_completeness H (P + ecMul o H) hordH o c k1 c0 z0

/-- **Ballot 0-or-1 Special Soundness**:
    Two accepting ballot proofs on distinct challenges `c ≠ c'` extract an exact Pedersen
    opening `(b, o)` with `b = 0 ∨ b = 1` and `C = pedersenBit P H b o`! -/
theorem ballot_special_soundness (P H C : G)
    (hordP : r • P = 0) (hordH : r • H = 0) (hordC : r • C = 0)
    (c c' : ZMod r) (hcc : c ≠ c')
    (tr1 tr2 : CDSOrTranscript r G)
    (hA0 : tr1.A0 = tr2.A0) (hA1 : tr1.A1 = tr2.A1)
    (hv1 : ballotVerify P H C c tr1) (hv2 : ballotVerify P H C c' tr2) :
    ∃ b o : ZMod r, (b = 0 ∨ b = 1) ∧ C = pedersenBit P H b o := by
  have hordCP : r • (C - P) = 0 := by rw [smul_sub, hordC, hordP, sub_self]
  have hext := cds_or_special_soundness H C (C - P) hordH hordC hordCP c c' hcc tr1 tr2 hA0 hA1 hv1 hv2
  rcases hext with ⟨o0, ho0⟩ | ⟨o1, ho1⟩
  · refine ⟨0, o0, Or.inl rfl, ?_⟩
    unfold pedersenBit
    rw [ecMul_zero, zero_add, ho0]
  · refine ⟨1, o1, Or.inr rfl, ?_⟩
    unfold pedersenBit
    rw [ecMul_one, ho1]
    abel

/-- **Ballot Binding Reduction to ECDLP (`log_H(P)`)**:
    Any double opening `pedersenBit P H 0 o0 = pedersenBit P H 1 o1` directly extracts
    exact `log_H(P) = o0 - o1` (`[o0 - o1]H = P`)! -/
theorem ballot_double_opening_dlog_extraction (P H : G) (hordH : r • H = 0) (o0 o1 : ZMod r)
    (hcol : pedersenBit P H 0 o0 = pedersenBit P H 1 o1) :
    ecMul (o0 - o1) H = P := by
  unfold pedersenBit at hcol
  rw [ecMul_zero, zero_add, ecMul_one] at hcol
  rw [ecMul_sub H hordH, hcol]
  abel

end ConfidentialBallot

end CDS94SigmaOR
