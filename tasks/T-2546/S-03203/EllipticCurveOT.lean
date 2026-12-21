import Mathlib

/-!
# Chou-Orlandi (LATINCRYPT 2015) & Naor-Pinkas (SODA 2001) Elliptic-Curve
# 1-out-of-2 and 1-out-of-n Oblivious Transfer in Lean 4
# Completeness, Exact Zero-TVD Receiver Privacy, & Constructive Square-CDH / CDH Extraction

Standalone Lean 4 + Mathlib formalization over prime-order elliptic-curve groups `G`
(`[AddCommGroup G]`, `[Fact r.Prime]`, generator `P : G`, `r • P = 0`, `P ≠ 0`):

1. **Prime-Order Elliptic-Curve Group Core**:
   - `ecMul` scalar laws (`ecMul_zero`, `ecMul_one`, `ecMul_add`, `ecMul_mul`,
     `ecMul_neg`, `ecMul_sub`, `ecMul_sum`, `ecMul_eq_zero_iff`, `ecMul_injective`).
2. **Chou-Orlandi (LATINCRYPT 2015) "Simplest OT" (`1-out-of-2` and `1-out-of-n`)**:
   - Sender `A = [a]P`, receiver choice `c : ZMod r` & ephemeral `x : ZMod r`,
     receiver message `B = [c]A + [x]P`, sender key `k_j = [a](B - [j]A)`,
     receiver key `k_R = [x]A`.
   - Exact `1-out-of-n` and `1-out-of-2` completeness (`co_ot_completeness`,
     `co_ot_two_bit_completeness`).
   - Malicious-receiver key-difference cancellation (`co_ot_key_diff_constant`):
     for ANY adversarial point `B : G` and any `j1, j2 : ZMod r`,
     `k_{j1} - k_{j2} = [(j2 - j1) * a^2]P` (independent of `B`!).
   - Constructive **Square-CDH extraction** (`co_ot_sqcdh_extraction`): knowing any two
     distinct sender keys `(k_{j1}, k_{j2})` (`j1 ≠ j2`) directly extracts `[a^2]P = SquareCDH(A)`.
   - Exact constructive **Square-CDH -> CDH reduction** (`sqcdh_to_cdh_identity`, for odd prime `r`):
     given `sq(X) = [x^2]P`, `[2⁻¹](sq(A + B) - sq(A) - sq(B)) = [a * b]P = CDH(A, B)`.
   - Unconditional **Zero-TVD Receiver Choice Privacy** (`co_receiver_choice_dist_eq`,
     `co_receiver_zero_tvd`): for EVERY malicious sender knowing `a`, every distinguisher `D : G → Prop`,
     and any two choices `c1, c2 : ZMod r`, `B = [c]A + [x]P` over uniform `x ∈ ZMod r` has
     exact `TVD = 0` in `ℚ`, and hits every group element `[b]P` uniquely (`co_receiver_unique_preimage`).
3. **Naor-Pinkas (SODA 2001) `1-out-of-2` and `1-out-of-n` Elliptic-Curve OT**:
   - Sender publishes `A = [a]P` and `C : Fin n → G` (`C_i = [c_i]P`); receiver with choice `i`
     sends `PK_0 = [x]P` if `i = 0` else `C_i - [x]P`; sender derives `PK_j = C_j - PK_0` (`j ≠ 0`)
     and keys `K_j = [a]PK_j`.
   - Exact `1-out-of-n` completeness for both `i = 0` and `i ≠ 0` (`np_ot_completeness_zero`,
     `np_ot_completeness_nonzero`, `np_ot_completeness`).
   - Constructive **CDH extraction** from ANY two distinct keys `(K_i, K_j)` (`i ≠ j`):
     - `{0, j}` (`j ≠ 0`): `K_0 + K_j = [a * c_j]P = CDH(A, C_j)` (`np_ot_cdh_extract_zero`),
     - `{i, j}` (`i ≠ 0, j ≠ 0`): `K_i - K_j = [a * (c_i - c_j)]P = CDH(A, C_i - C_j)`
       (`np_ot_cdh_extract_nonzero`).
   - Unconditional **Zero-TVD Receiver Choice Privacy** across all `i1, i2 : Fin n`
     (`np_receiver_choice_dist_eq`, `np_receiver_zero_tvd`).
4. **Batched OT Linearity & Unchosen-Key Masking Algebra**:
   - Linear combination homomorphism for `m`-parallel batched Chou-Orlandi OT
     (`co_ot_batch_linearity`) and exact algebraic formula for the unchosen `1-out-of-2` key
     (`co_ot_unchosen_key_formula`), showing that knowing both chosen and unchosen keys
     immediately solves Square-CDH (`co_ot_chosen_unchosen_sqcdh`).

Strictly standard core axioms only (`propext`, `Classical.choice`, `Quot.sound`); zero `sorry`.
-/

namespace EllipticCurveOT

open Finset
open scoped Classical

-- ============================================================================
-- Section 1: Prime-Order Elliptic-Curve Group Core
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

omit [Fact r.Prime] in
theorem ecMul_point_add (a : ZMod r) (X Y : G) :
    ecMul a (X + Y) = ecMul a X + ecMul a Y := by
  simp only [ecMul, smul_add]

omit [Fact r.Prime] in
theorem ecMul_point_sub (a : ZMod r) (X Y : G) :
    ecMul a (X - Y) = ecMul a X - ecMul a Y := by
  simp only [ecMul, smul_sub]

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

end GroupCore

-- ============================================================================
-- Section 2: Chou-Orlandi (LATINCRYPT 2015) "Simplest OT" (1-out-of-2 & 1-out-of-n)
-- ============================================================================

section ChouOrlandiOT

variable {r : ℕ} [Fact r.Prime]
variable {G : Type*} [AddCommGroup G]

/-- Chou-Orlandi receiver message `B = [c]A + [x]P` for choice `c` and randomness `x`. -/
def coReceiverMsg (P A : G) (c x : ZMod r) : G :=
  ecMul c A + ecMul x P

/-- Chou-Orlandi sender key for slot `j`: `k_j = [a](B - [j]A)`. -/
def coSenderKey (a : ZMod r) (A B : G) (j : ZMod r) : G :=
  ecMul a (B - ecMul j A)

/-- Chou-Orlandi honest receiver key: `k_R = [x]A`. -/
def coReceiverKey (A : G) (x : ZMod r) : G :=
  ecMul x A

/-- **Chou-Orlandi `1-out-of-n` Completeness**:
    For every sender secret `a`, choice `c : ZMod r`, and receiver scalar `x`,
    the sender's `c`-th key equals the receiver's derived key `[x]A = [a * x]P`. -/
theorem co_ot_completeness (P : G) (hord : r • P = 0) (a c x : ZMod r) :
    let A := ecMul a P
    let B := coReceiverMsg P A c x
    coSenderKey a A B c = coReceiverKey A x := by
  dsimp only [coReceiverMsg, coSenderKey, coReceiverKey]
  rw [add_sub_cancel_left, ← ecMul_mul P hord a x, mul_comm a x, ecMul_mul P hord x a]

/-- **Chou-Orlandi `1-out-of-2` Completeness (`c = 0` and `c = 1`)**. -/
theorem co_ot_two_bit_completeness (P : G) (hord : r • P = 0) (a x : ZMod r) :
    let A := ecMul a P
    coSenderKey a A (ecMul x P) 0 = coReceiverKey A x ∧
    coSenderKey a A (A + ecMul x P) 1 = coReceiverKey A x := by
  constructor
  · have h := co_ot_completeness P hord a 0 x
    simpa only [coReceiverMsg, ecMul_zero, zero_add] using h
  · have h := co_ot_completeness P hord a 1 x
    simpa only [coReceiverMsg, ecMul_one] using h

/-- **Malicious-Receiver Key-Difference Cancellation**:
    For ANY adversarial group element `B : G` (even without knowing `dlog_P(B)`) and any
    two slots `j1, j2 : ZMod r`, the difference `k_{j1} - k_{j2}` is completely independent
    of `B` and equals `[(j2 - j1) * a^2]P`. -/
theorem co_ot_key_diff_constant (P : G) (hord : r • P = 0) (a j1 j2 : ZMod r) (B : G) :
    let A := ecMul a P
    coSenderKey a A B j1 - coSenderKey a A B j2 = ecMul ((j2 - j1) * (a * a)) P := by
  dsimp only [coSenderKey]
  rw [ecMul_point_sub, ecMul_point_sub, sub_sub_sub_cancel_left]
  rw [← ecMul_mul P hord j2 a, ← ecMul_mul P hord j1 a]
  rw [← ecMul_mul P hord a (j2 * a), ← ecMul_mul P hord a (j1 * a)]
  rw [← ecMul_sub P hord]
  congr 1
  ring

/-- **Constructive Square-CDH Sender Security Extraction**:
    If a malicious receiver producing arbitrary `B : G` learns ANY two distinct sender keys
    `k1 = k_{j1}` and `k2 = k_{j2}` (`j1 ≠ j2`), then `[(j2 - j1)⁻¹](k1 - k2) = [a^2]P`
    constructively solves `Square-CDH(A)` with zero loss! -/
theorem co_ot_sqcdh_extraction (P : G) (hord : r • P = 0) (a j1 j2 : ZMod r)
    (hne : j1 ≠ j2) (B : G) :
    let A := ecMul a P
    ecMul (j2 - j1)⁻¹ (coSenderKey a A B j1 - coSenderKey a A B j2) = ecMul (a * a) P := by
  dsimp only
  rw [co_ot_key_diff_constant P hord a j1 j2 B]
  rw [← ecMul_mul P hord, ← mul_assoc, inv_mul_cancel₀ (sub_ne_zero.mpr hne.symm), one_mul]

/-- **Constructive `Square-CDH -> CDH` Polarization Reduction**:
    In any prime-order group with `r ≠ 2` (`(2 : ZMod r) ≠ 0`), a Square-CDH solver
    `sq(X) = [x^2]P` constructively solves arbitrary `CDH([a]P, [b]P) = [a * b]P` via
    `[2⁻¹](sq([a+b]P) - sq([a]P) - sq([b]P))`. -/
theorem sqcdh_to_cdh_identity (P : G) (hord : r • P = 0) (h2 : (2 : ZMod r) ≠ 0)
    (a b : ZMod r) :
    ecMul (2 : ZMod r)⁻¹
      (ecMul ((a + b) * (a + b)) P - ecMul (a * a) P - ecMul (b * b) P) =
      ecMul (a * b) P := by
  rw [← ecMul_sub P hord, ← ecMul_sub P hord, ← ecMul_mul P hord]
  congr 1
  have hpol : (a + b) * (a + b) - a * a - b * b = (2 : ZMod r) * (a * b) := by ring
  rw [hpol, ← mul_assoc, inv_mul_cancel₀ h2, one_mul]

/-- Bijection on `ZMod r` shifting receiver randomness `x ↦ x + (c1 - c2) * a`
    between choices `c1` and `c2`. -/
def coReceiverBijection (a c1 c2 : ZMod r) : ZMod r ≃ ZMod r where
  toFun := fun x => x + (c1 - c2) * a
  invFun := fun y => y - (c1 - c2) * a
  left_inv := fun x => by ring
  right_inv := fun y => by ring

theorem co_receiver_msg_equiv (P : G) (hord : r • P = 0) (a c1 c2 x : ZMod r) :
    coReceiverMsg P (ecMul a P) c2 (coReceiverBijection a c1 c2 x) =
      coReceiverMsg P (ecMul a P) c1 x := by
  simp only [coReceiverMsg, coReceiverBijection, Equiv.coe_fn_mk]
  rw [← ecMul_mul P hord c2 a, ← ecMul_mul P hord c1 a,
      ← ecMul_add P hord, ← ecMul_add P hord]
  congr 1
  ring

/-- Acceptance probability (as a rational in `ℚ`) of a distinguisher `D : G → Prop`
    on a Chou-Orlandi receiver message with choice `c` over uniform `x ∈ ZMod r`. -/
noncomputable def coReceiverProb (P A : G) (c : ZMod r) (D : G → Prop) : ℚ :=
  ((Finset.univ.filter (fun x : ZMod r => D (coReceiverMsg P A c x))).card : ℚ) / (r : ℚ)

/-- **Unconditional Receiver Choice Privacy (`TVD = 0`)**:
    For ANY sender secret `a` (even known to a computationally unbounded malicious sender),
    ANY distinguisher `D : G → Prop`, and ANY two choices `c1, c2 : ZMod r`,
    the acceptance probability is IDENTICAL. -/
theorem co_receiver_choice_dist_eq (P : G) (hord : r • P = 0)
    (a c1 c2 : ZMod r) (D : G → Prop) :
    coReceiverProb P (ecMul a P) c1 D = coReceiverProb P (ecMul a P) c2 D := by
  unfold coReceiverProb
  congr 1
  have hcard :
      (Finset.univ.filter (fun x : ZMod r => D (coReceiverMsg P (ecMul a P) c1 x))).card =
      (Finset.univ.filter (fun y : ZMod r => D (coReceiverMsg P (ecMul a P) c2 y))).card := by
    refine Finset.card_bij
      (fun x _ => coReceiverBijection a c1 c2 x)
      (fun x hx => ?_)
      (fun x1 _ x2 _ h => (coReceiverBijection a c1 c2).injective h)
      (fun y hy => ?_)
    · rw [Finset.mem_filter] at hx ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [co_receiver_msg_equiv P hord a c1 c2 x]
      exact hx.2
    · refine ⟨(coReceiverBijection a c1 c2).symm y, ?_, (coReceiverBijection a c1 c2).apply_symm_apply y⟩
      rw [Finset.mem_filter] at hy ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [← co_receiver_msg_equiv P hord a c1 c2 ((coReceiverBijection a c1 c2).symm y),
          (coReceiverBijection a c1 c2).apply_symm_apply y]
      exact hy.2
  exact_mod_cast hcard

/-- Exact zero Total Variation Distance (`|Pr[c1] - Pr[c2]| = 0`) in `ℚ` for Chou-Orlandi OT. -/
theorem co_receiver_zero_tvd (P : G) (hord : r • P = 0)
    (a c1 c2 : ZMod r) (D : G → Prop) :
    |coReceiverProb P (ecMul a P) c1 D - coReceiverProb P (ecMul a P) c2 D| = 0 := by
  rw [co_receiver_choice_dist_eq P hord a c1 c2 D, sub_self, abs_zero]

/-- **Unique Ephemeral Preimage**: every group point `[b]P` is hit by a unique receiver
    scalar `x = b - c * a` for any fixed choice `c`. -/
theorem co_receiver_unique_preimage (P : G) (hord : r • P = 0) (hP : P ≠ 0)
    (a c b : ZMod r) :
    ∃! x : ZMod r, coReceiverMsg P (ecMul a P) c x = ecMul b P := by
  refine ⟨b - c * a, ?_, ?_⟩
  · simp only [coReceiverMsg]
    rw [← ecMul_mul P hord c a, ← ecMul_add P hord]
    congr 1; ring
  · intro x hx
    simp only [coReceiverMsg] at hx
    rw [← ecMul_mul P hord c a, ← ecMul_add P hord] at hx
    have heq := ecMul_injective P hord hP hx
    linear_combination heq

end ChouOrlandiOT

-- ============================================================================
-- Section 3: Naor-Pinkas (SODA 2001) 1-out-of-n Elliptic-Curve OT
-- ============================================================================

section NaorPinkasOT

variable {r : ℕ} [Fact r.Prime]
variable {G : Type*} [AddCommGroup G]

/-- Naor-Pinkas `1-out-of-n` receiver message `PK_0`:
    for choice `i = 0`, `PK_0 = [x]P`; for `i ≠ 0`, `PK_0 = C_i - [x]P`. -/
def npReceiverMsg {n : ℕ} [NeZero n] (P : G) (C : Fin n → G) (i : Fin n) (x : ZMod r) : G :=
  if i = 0 then ecMul x P else C i - ecMul x P

/-- Naor-Pinkas sender slot public key `PK_j`:
    `PK_0` for `j = 0`, and `C_j - PK_0` for `j ≠ 0`. -/
def npSlotPK {n : ℕ} [NeZero n] (C : Fin n → G) (pk0 : G) (j : Fin n) : G :=
  if j = 0 then pk0 else C j - pk0

/-- Naor-Pinkas sender key for slot `j`: `K_j = [a]PK_j`. -/
def npSenderKey {n : ℕ} [NeZero n] (a : ZMod r) (C : Fin n → G) (pk0 : G) (j : Fin n) : G :=
  ecMul a (npSlotPK C pk0 j)

/-- Naor-Pinkas receiver key for chosen slot: `K_R = [x]A`. -/
def npReceiverKey (A : G) (x : ZMod r) : G :=
  ecMul x A

theorem np_ot_completeness_zero {n : ℕ} [NeZero n] (P : G) (hord : r • P = 0)
    (C : Fin n → G) (a x : ZMod r) :
    let A := ecMul a P
    let pk0 := npReceiverMsg P C 0 x
    npSenderKey a C pk0 0 = npReceiverKey A x := by
  simp only [npReceiverMsg, npSenderKey, npSlotPK, npReceiverKey, ↓reduceIte]
  rw [← ecMul_mul P hord a x, mul_comm a x, ecMul_mul P hord x a]

theorem np_ot_completeness_nonzero {n : ℕ} [NeZero n] (P : G) (hord : r • P = 0)
    (C : Fin n → G) (a x : ZMod r) (i : Fin n) (hi : i ≠ 0) :
    let A := ecMul a P
    let pk0 := npReceiverMsg P C i x
    npSenderKey a C pk0 i = npReceiverKey A x := by
  simp only [npReceiverMsg, npSenderKey, npSlotPK, npReceiverKey, hi, ↓reduceIte, sub_sub_cancel]
  rw [← ecMul_mul P hord a x, mul_comm a x, ecMul_mul P hord x a]

/-- **Naor-Pinkas `1-out-of-n` Completeness** (unified for all `i : Fin n`). -/
theorem np_ot_completeness {n : ℕ} [NeZero n] (P : G) (hord : r • P = 0)
    (C : Fin n → G) (a x : ZMod r) (i : Fin n) :
    let A := ecMul a P
    let pk0 := npReceiverMsg P C i x
    npSenderKey a C pk0 i = npReceiverKey A x := by
  by_cases hi : i = 0
  · subst hi; exact np_ot_completeness_zero P hord C a x
  · exact np_ot_completeness_nonzero P hord C a x i hi

/-- **Naor-Pinkas Constructive CDH Extraction (`{0, j}`, `j ≠ 0`)**:
    For ANY malicious receiver message `pk0 : G`, knowing BOTH `K_0` and `K_j` (`j ≠ 0`)
    directly computes `K_0 + K_j = [a * c_j]P = CDH(A, C_j)`! -/
theorem np_ot_cdh_extract_zero {n : ℕ} [NeZero n] (P : G) (hord : r • P = 0)
    (c : Fin n → ZMod r) (a : ZMod r) (pk0 : G) (j : Fin n) (hj : j ≠ 0) :
    let C := fun k => ecMul (c k) P
    npSenderKey a C pk0 0 + npSenderKey a C pk0 j = ecMul (a * c j) P := by
  simp only [npSenderKey, npSlotPK, hj, ↓reduceIte]
  rw [← ecMul_point_add, add_sub_cancel, ← ecMul_mul P hord]

/-- **Naor-Pinkas Constructive CDH Extraction (`{i, j}`, `i ≠ 0, j ≠ 0`)**:
    For ANY malicious receiver message `pk0 : G`, knowing BOTH `K_i` and `K_j` (`i, j ≠ 0`)
    directly computes `K_i - K_j = [a * (c_i - c_j)]P = CDH(A, C_i - C_j)`! -/
theorem np_ot_cdh_extract_nonzero {n : ℕ} [NeZero n] (P : G) (hord : r • P = 0)
    (c : Fin n → ZMod r) (a : ZMod r) (pk0 : G) (i j : Fin n) (hi : i ≠ 0) (hj : j ≠ 0) :
    let C := fun k => ecMul (c k) P
    npSenderKey a C pk0 i - npSenderKey a C pk0 j = ecMul (a * (c i - c j)) P := by
  simp only [npSenderKey, npSlotPK, hi, hj, ↓reduceIte]
  rw [← ecMul_point_sub, sub_sub_sub_cancel_right, ← ecMul_sub P hord, ← ecMul_mul P hord]

/-- Bijection mapping Naor-Pinkas receiver randomness `x` for choice `i` to the uniform
    exponent `z` such that `npReceiverMsg P C i x = [z]P`. -/
def npChoiceToUniform {n : ℕ} [NeZero n] (c : Fin n → ZMod r) (i : Fin n) : ZMod r ≃ ZMod r where
  toFun := fun x => if i = 0 then x else c i - x
  invFun := fun z => if i = 0 then z else c i - z
  left_inv := fun x => by by_cases hi : i = 0 <;> simp [hi]
  right_inv := fun z => by by_cases hi : i = 0 <;> simp [hi]

theorem np_receiver_msg_eq_uniform {n : ℕ} [NeZero n] (P : G) (hord : r • P = 0)
    (c : Fin n → ZMod r) (i : Fin n) (x : ZMod r) :
    npReceiverMsg P (fun k => ecMul (c k) P) i x = ecMul (npChoiceToUniform c i x) P := by
  by_cases hi : i = 0
  · simp [npReceiverMsg, npChoiceToUniform, hi]
  · simp only [npReceiverMsg, npChoiceToUniform, Equiv.coe_fn_mk, hi, ↓reduceIte]
    rw [ecMul_sub P hord]

/-- Acceptance probability of distinguisher `D : G → Prop` on Naor-Pinkas receiver message `PK_0`. -/
noncomputable def npReceiverProb (r : ℕ) [Fact r.Prime] {n : ℕ} [NeZero n] (P : G) (C : Fin n → G)
    (i : Fin n) (D : G → Prop) : ℚ :=
  ((Finset.univ.filter (fun x : ZMod r => D (npReceiverMsg P C i x))).card : ℚ) / (r : ℚ)

/-- **Naor-Pinkas Unconditional Receiver Choice Privacy (`TVD = 0`)**:
    For EVERY choice `i : Fin n`, `PK_0` has the EXACT same distribution as uniform `[z]P`,
    so ANY two choices `i1, i2 : Fin n` are statistically identical (`TVD = 0` in `ℚ`). -/
theorem np_receiver_choice_dist_eq {n : ℕ} [NeZero n] (P : G) (hord : r • P = 0)
    (c : Fin n → ZMod r) (i1 i2 : Fin n) (D : G → Prop) :
    let C := fun k => ecMul (c k) P
    npReceiverProb r P C i1 D = npReceiverProb r P C i2 D := by
  dsimp only [npReceiverProb]
  congr 1
  let e : ZMod r ≃ ZMod r := (npChoiceToUniform c i1).trans (npChoiceToUniform c i2).symm
  have hcard :
      (Finset.univ.filter (fun x : ZMod r =>
        D (npReceiverMsg P (fun k => ecMul (c k) P) i1 x))).card =
      (Finset.univ.filter (fun y : ZMod r =>
        D (npReceiverMsg P (fun k => ecMul (c k) P) i2 y))).card := by
    refine Finset.card_bij
      (fun x _ => e x)
      (fun x hx => ?_)
      (fun x1 _ x2 _ h => e.injective h)
      (fun y hy => ?_)
    · rw [Finset.mem_filter] at hx ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [np_receiver_msg_eq_uniform P hord c i2 (e x)]
      have harg : npChoiceToUniform c i2 (e x) = npChoiceToUniform c i1 x := by
        simp [e]
      rw [harg, ← np_receiver_msg_eq_uniform P hord c i1 x]
      exact hx.2
    · refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
      rw [Finset.mem_filter] at hy ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [np_receiver_msg_eq_uniform P hord c i1 (e.symm y)]
      have harg : npChoiceToUniform c i1 (e.symm y) = npChoiceToUniform c i2 y := by
        simp [e]
      rw [harg, ← np_receiver_msg_eq_uniform P hord c i2 y]
      exact hy.2
  exact_mod_cast hcard

theorem np_receiver_zero_tvd {n : ℕ} [NeZero n] (P : G) (hord : r • P = 0)
    (c : Fin n → ZMod r) (i1 i2 : Fin n) (D : G → Prop) :
    let C := fun k => ecMul (c k) P
    |npReceiverProb r P C i1 D - npReceiverProb r P C i2 D| = 0 := by
  dsimp only
  rw [np_receiver_choice_dist_eq P hord c i1 i2 D, sub_self, abs_zero]

end NaorPinkasOT

-- ============================================================================
-- Section 4: Batched Chou-Orlandi Linearity & Unchosen-Key Masking Algebra
-- ============================================================================

section BatchAndUnchosen

variable {r : ℕ} [Fact r.Prime]
variable {G : Type*} [AddCommGroup G]

/-- **Unchosen-Key Algebraic Formula (`1-out-of-2` Chou-Orlandi)**:
    For an honest receiver with choice bit `c ∈ {0, 1}` (`c = 0` or `c = 1`),
    the unchosen key `k_{1 - c}` equals `[(2*c - 1) * a^2 + a * x]P`. -/
theorem co_ot_unchosen_key_formula (P : G) (hord : r • P = 0) (a c x : ZMod r) :
    let A := ecMul a P
    let B := coReceiverMsg P A c x
    coSenderKey a A B (1 - c) = ecMul ((2 * c - 1) * (a * a) + a * x) P := by
  dsimp only [coReceiverMsg, coSenderKey]
  rw [← ecMul_mul P hord c a, ← ecMul_mul P hord (1 - c) a,
      ← ecMul_add P hord, ← ecMul_sub P hord, ← ecMul_mul P hord]
  congr 1
  ring

/-- **Chosen vs Unchosen Key Difference extracts `±[a^2]P`**:
    For any choice bit `c` with `2 * c - 1 ≠ 0` (which holds for both `c = 0` and `c = 1`),
    `[(2 * c - 1)⁻¹](k_{1 - c} - k_c) = [a^2]P = Square-CDH(A)`. -/
theorem co_ot_chosen_unchosen_sqcdh (P : G) (hord : r • P = 0) (a c x : ZMod r)
    (hbit : 2 * c - 1 ≠ 0) :
    let A := ecMul a P
    let B := coReceiverMsg P A c x
    ecMul (2 * c - 1)⁻¹ (coSenderKey a A B (1 - c) - coReceiverKey A x) = ecMul (a * a) P := by
  dsimp only
  rw [co_ot_unchosen_key_formula P hord a c x]
  dsimp only [coReceiverKey]
  rw [← ecMul_mul P hord x a, ← ecMul_sub P hord, ← ecMul_mul P hord]
  congr 1
  have h1 : (2 * c - 1) * (a * a) + a * x - x * a = (2 * c - 1) * (a * a) := by ring
  rw [h1, ← mul_assoc, inv_mul_cancel₀ hbit, one_mul]

/-- **Batched `m`-Parallel Chou-Orlandi Linear Homomorphism**:
    With shared sender setup `A = [a]P` and `m` parallel OT sessions `(c_i, x_i)` weighted
    by arbitrary scalars `w_i : ZMod r`, the weighted sum of sender keys equals the
    weighted sum of receiver keys `∑ w_i * k_{R,i} = [∑ w_i * x_i]A`. -/
theorem co_ot_batch_linearity {ι : Type*} (S : Finset ι) (P : G) (hord : r • P = 0)
    (a : ZMod r) (c x w : ι → ZMod r) :
    let A := ecMul a P
    (∑ i ∈ S, ecMul (w i) (coSenderKey a A (coReceiverMsg P A (c i) (x i)) (c i))) =
      ecMul (∑ i ∈ S, w i * x i) A := by
  dsimp only
  have hordA : r • ecMul a P = 0 := ecMul_order P hord a
  rw [ecMul_sum S (fun i => w i * x i) (ecMul a P) hordA]
  apply Finset.sum_congr rfl
  intro i _
  rw [co_ot_completeness P hord a (c i) (x i)]
  dsimp only [coReceiverKey]
  rw [ecMul_mul (ecMul a P) hordA (w i) (x i)]

end BatchAndUnchosen

end EllipticCurveOT
