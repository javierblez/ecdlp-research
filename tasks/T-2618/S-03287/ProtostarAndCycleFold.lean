import Mathlib

/-!
# Protostar (ASIACRYPT 2023) & Sangria (2023) Relaxed PLONKish High-Degree Folding +
# CycleFold (2023) Cycle-of-Curves IVC Deferred EC-Commitment Accumulation

Standalone Lean 4 + Mathlib formalization (`propext`, `Classical.choice`, `Quot.sound` only;
zero `sorry`, `axiom`, `native_decide`, macros, or `#commands`).

## Contents
1. **Sangria (2023) Relaxed PLONKish Gate Folding**:
   - Exact relaxed PLONKish gate `sangriaGate qL qR qO qM qC a b c u =
     qM*a*b + u*(qL*a + qR*b + qO*c) + u^2*qC`.
   - Unrelaxed specialization at `u = 1` (`sangria_unrelaxed_at_one`).
   - **Exact Sangria 2-to-1 Cross-Term Folding Theorem (`sangria_fold_exact`)**:
     folding `(a1, b1, c1, u1, E1)` and `(a2, b2, c2, u2, E2)` with challenge `r` and cross-term
     `T` satisfies `sangriaGate ... (a1 + r*a2) ... (u1 + r*u2) = E1 + r*T + r^2*E2`!
2. **Protostar (Bünz-Chen, ASIACRYPT 2023) Arbitrary-Degree-`d` Homogeneous Folding & Soundness**:
   - Exact degree-`d` homogenized polynomial gate `homGate d c w u = ∑_{k ≤ d} c_k * w^k * u^(d - k)`.
   - **Exact Degree-`d` Homogeneous Scaling (`protostar_hom_scaling`)**:
     `homGate d c (λ * w) (λ * u) = λ^d * homGate d c w u`.
   - **Exact Degree-3 Custom-Gate Folding (`protostar_deg3_fold_exact`)**: explicit 2-cross-term
     (`T1, T2`) folding identity `homGate3(w1 + r*w2, u1 + r*u2) = E1 + r*T1 + r^2*T2 + r^3*E2`!
   - **Exact Protostar Degree-`d` Folding Soundness (`≤ d / |F|` in `ℚ`) (`protostar_deg_d_soundness_le`)**:
     any nonzero error polynomial `P(r)` of degree `≤ d` vanishes on at most `d / |F|` of challenges `r ∈ F`!
3. **CycleFold (Kothapalli-Setty, 2023) Cycle-of-Curves Deferred EC Commitment Accumulation**:
   - **Exact CycleFold Deferred Commitment Fold (`cyclefold_commit_fold_exact`)**:
     `C1 + r • C2` over prime-order group `G` (`q • P = 0`) identically equals the vector
     commitment to `(w1 + r * w2, b1 + r * b2)` (deferred to the secondary curve of the cycle!).
   - **Exact `k`-Step CycleFold Recursive IVC Accumulator (`cyclefold_k_step_ivc_exact`)**:
     inductive invariance over `k` folding steps certifying that one final opening check verifies
     ALL `k` accumulated step commitments!
-/

namespace ProtostarCycleFold

open Polynomial
open scoped BigOperators

/-! ## Section 1: Sangria (2023) Relaxed PLONKish Gate Folding -/

/-- Relaxed PLONKish gate `qM*a*b + u*(qL*a + qR*b + qO*c) + u^2*qC`. -/
def sangriaGate {F : Type*} [CommRing F] (qL qR qO qM qC a b c u : F) : F :=
  qM * a * b + u * (qL * a + qR * b + qO * c) + u ^ 2 * qC

/-- Sangria cross-term `T` for folding two relaxed PLONKish instances. -/
def sangriaCross {F : Type*} [CommRing F]
    (qL qR qO qM qC a1 b1 c1 u1 a2 b2 c2 u2 : F) : F :=
  qM * (a1 * b2 + a2 * b1) +
  u1 * (qL * a2 + qR * b2 + qO * c2) +
  u2 * (qL * a1 + qR * b1 + qO * c1) +
  2 * u1 * u2 * qC

/-- At `u = 1`, `sangriaGate` reduces to the exact standard PLONKish arithmetic gate. -/
theorem sangria_unrelaxed_at_one {F : Type*} [CommRing F] (qL qR qO qM qC a b c : F) :
    sangriaGate qL qR qO qM qC a b c 1 = qM * a * b + qL * a + qR * b + qO * c + qC := by
  unfold sangriaGate
  ring

/-- **Sangria Exact Relaxed PLONKish Folding Theorem**:
    given two relaxed PLONKish instances with slack errors `E1 = sangriaGate ... 1` and
    `E2 = sangriaGate ... 2`, folding with ANY challenge `r : F` satisfies
    `sangriaGate (a1 + r*a2, b1 + r*b2, c1 + r*c2, u1 + r*u2) = E1 + r*T + r^2*E2`! -/
theorem sangria_fold_exact {F : Type*} [CommRing F]
    (qL qR qO qM qC a1 b1 c1 u1 E1 a2 b2 c2 u2 E2 r : F)
    (h1 : sangriaGate qL qR qO qM qC a1 b1 c1 u1 = E1)
    (h2 : sangriaGate qL qR qO qM qC a2 b2 c2 u2 = E2) :
    sangriaGate qL qR qO qM qC (a1 + r * a2) (b1 + r * b2) (c1 + r * c2) (u1 + r * u2) =
      E1 + r * sangriaCross qL qR qO qM qC a1 b1 c1 u1 a2 b2 c2 u2 + r ^ 2 * E2 := by
  unfold sangriaGate at h1 h2 ⊢
  unfold sangriaCross
  linear_combination h1 + r ^ 2 * h2

/-! ## Section 2: Protostar (ASIACRYPT 2023) Degree-d Homogeneous Folding & Soundness -/

/-- Degree-`d` homogenized univariate Protostar gate `∑_{k ≤ d} c_k * w^k * u^(d - k)`. -/
def homGate {F : Type*} [CommRing F] (d : ℕ) (c : Fin (d + 1) → F) (w u : F) : F :=
  ∑ k : Fin (d + 1), c k * w ^ k.val * u ^ (d - k.val)

/-- **Protostar Degree-`d` Exact Homogeneity**:
    `homGate d c (λ * w) (λ * u) = λ^d * homGate d c w u` for EVERY `d : ℕ` and `λ : F`. -/
theorem protostar_hom_scaling {F : Type*} [CommRing F] (d : ℕ)
    (c : Fin (d + 1) → F) (lam w u : F) :
    homGate d c (lam * w) (lam * u) = lam ^ d * homGate d c w u := by
  unfold homGate
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  have hle : k.val ≤ d := Nat.le_of_lt_succ k.isLt
  have hpow : lam ^ k.val * lam ^ (d - k.val) = lam ^ d := by
    rw [← pow_add, Nat.add_sub_cancel' hle]
  calc c k * (lam * w) ^ k.val * (lam * u) ^ (d - k.val)
      = c k * (lam ^ k.val * w ^ k.val) * (lam ^ (d - k.val) * u ^ (d - k.val)) := by
          rw [mul_pow, mul_pow]
    _ = (lam ^ k.val * lam ^ (d - k.val)) * (c k * w ^ k.val * u ^ (d - k.val)) := by ring
    _ = lam ^ d * (c k * w ^ k.val * u ^ (d - k.val)) := by rw [hpow]

/-- Degree-3 Protostar custom gate `c3*w^3 + c2*w^2*u + c1*w*u^2 + c0*u^3` (e.g. Poseidon S-box / cubic gate). -/
def deg3Gate {F : Type*} [CommRing F] (c0 c1 c2 c3 w u : F) : F :=
  c3 * w ^ 3 + c2 * w ^ 2 * u + c1 * w * u ^ 2 + c0 * u ^ 3

/-- **Protostar Degree-3 Custom-Gate 2-Cross-Term Folding Theorem**:
    folding `(w1, u1, E1)` and `(w2, u2, E2)` with challenge `r` yields
    `deg3Gate(w1 + r*w2, u1 + r*u2) = E1 + r*T1 + r^2*T2 + r^3*E2`! -/
theorem protostar_deg3_fold_exact {F : Type*} [CommRing F]
    (c0 c1 c2 c3 w1 u1 E1 w2 u2 E2 r : F)
    (h1 : deg3Gate c0 c1 c2 c3 w1 u1 = E1)
    (h2 : deg3Gate c0 c1 c2 c3 w2 u2 = E2) :
    let T1 := c3 * (3 * w1 ^ 2 * w2) + c2 * (2 * w1 * w2 * u1 + w1 ^ 2 * u2) +
              c1 * (w2 * u1 ^ 2 + 2 * w1 * u1 * u2) + c0 * (3 * u1 ^ 2 * u2)
    let T2 := c3 * (3 * w1 * w2 ^ 2) + c2 * (w2 ^ 2 * u1 + 2 * w1 * w2 * u2) +
              c1 * (2 * w2 * u1 * u2 + w1 * u2 ^ 2) + c0 * (3 * u1 * u2 ^ 2)
    deg3Gate c0 c1 c2 c3 (w1 + r * w2) (u1 + r * u2) = E1 + r * T1 + r ^ 2 * T2 + r ^ 3 * E2 := by
  intro T1 T2
  unfold deg3Gate at h1 h2 ⊢
  dsimp only [T1, T2]
  linear_combination h1 + r ^ 3 * h2

/-- **Protostar Degree-`d` Folding Soundness (`≤ d / |F|` in `ℚ`)**:
    for ANY nonzero folding error polynomial `P : Polynomial F` of degree `≤ d` over a finite
    field `F`, at most `d / |F|` of challenges `r ∈ F` satisfy `P.eval r = 0`! -/
theorem protostar_deg_d_soundness_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (d : ℕ) (P : Polynomial F) (hPne : P ≠ 0) (hdeg : P.natDegree ≤ d) :
    ((Finset.univ.filter (fun r : F => P.eval r = 0)).card : ℚ) / (Fintype.card F : ℚ) ≤
      (d : ℚ) / (Fintype.card F : ℚ) := by
  have hsub : Finset.univ.filter (fun r : F => P.eval r = 0) ⊆ P.roots.toFinset := by
    intro r hr
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
    rw [Multiset.mem_toFinset, mem_roots hPne, IsRoot]
    exact hr
  have hcard : (Finset.univ.filter (fun r : F => P.eval r = 0)).card ≤ d :=
    le_trans (Finset.card_le_card hsub)
      (le_trans (Multiset.toFinset_card_le _) (le_trans (card_roots' _) hdeg))
  exact div_le_div_of_nonneg_right (by exact_mod_cast hcard) (Nat.cast_nonneg _)

/-! ## Section 3: CycleFold (2023) Cycle-of-Curves Deferred EC Commitment Accumulation -/

/-- Prime-order EC scalar multiplication by `ZMod q`. -/
def cfMul {G : Type*} [AddCommGroup G] {q : ℕ} (s : ZMod q) (P : G) : G :=
  s.val • P

private lemma cfMul_add {G : Type*} [AddCommGroup G] {q : ℕ} [NeZero q]
    (P : G) (hord : q • P = 0) (a b : ZMod q) :
    cfMul (a + b) P = cfMul a P + cfMul b P := by
  unfold cfMul
  rw [ZMod.val_add]
  have hdm : q * ((a.val + b.val) / q) + (a.val + b.val) % q = a.val + b.val :=
    Nat.div_add_mod (a.val + b.val) q
  have h1 : (a.val + b.val) • P = ((a.val + b.val) % q) • P := by
    conv_lhs => rw [← hdm]
    rw [add_nsmul, mul_nsmul, hord, smul_zero, zero_add]
  rw [← h1, add_nsmul]

private lemma cfMul_mul {G : Type*} [AddCommGroup G] {q : ℕ} [NeZero q]
    (P : G) (hord : q • P = 0) (a b : ZMod q) :
    cfMul (a * b) P = cfMul a (cfMul b P) := by
  unfold cfMul
  rw [ZMod.val_mul]
  have hdm : q * ((a.val * b.val) / q) + (a.val * b.val) % q = a.val * b.val :=
    Nat.div_add_mod (a.val * b.val) q
  have h1 : (a.val * b.val) • P = ((a.val * b.val) % q) • P := by
    conv_lhs => rw [← hdm]
    rw [add_nsmul, mul_nsmul, hord, smul_zero, zero_add]
  rw [← h1, mul_comm a.val b.val, mul_nsmul]

/-- Pedersen vector commitment `Commit(w, b) = (∑ i, w_i • G_i) + b • H`. -/
def cfCommit {G : Type*} [AddCommGroup G] {q n : ℕ}
    (Gs : Fin n → G) (H : G) (w : Fin n → ZMod q) (b : ZMod q) : G :=
  (∑ i : Fin n, cfMul (w i) (Gs i)) + cfMul b H

/-- **CycleFold Deferred Commitment Folding Homomorphism**:
    in prime-order group `G` (`q • G_i = 0`, `q • H = 0`), the CycleFold secondary-curve
    accumulation step `C_acc' = C1 + r • C2` identically equals
    `cfCommit Gs H (fun i => w1 i + r * w2 i) (b1 + r * b2)`! -/
theorem cyclefold_commit_fold_exact {G : Type*} [AddCommGroup G] {q n : ℕ} [NeZero q]
    (Gs : Fin n → G) (H : G) (hordG : ∀ i : Fin n, q • Gs i = 0) (hordH : q • H = 0)
    (w1 w2 : Fin n → ZMod q) (b1 b2 r : ZMod q) :
    cfCommit Gs H w1 b1 + cfMul r (cfCommit Gs H w2 b2) =
      cfCommit Gs H (fun i => w1 i + r * w2 i) (b1 + r * b2) := by
  unfold cfCommit
  have hr : cfMul r ((∑ i : Fin n, cfMul (w2 i) (Gs i)) + cfMul b2 H) =
      (∑ i : Fin n, cfMul (r * w2 i) (Gs i)) + cfMul (r * b2) H := by
    unfold cfMul
    rw [smul_add, Finset.smul_sum]
    congr 1
    · apply Finset.sum_congr rfl
      intro i _
      exact (cfMul_mul (Gs i) (hordG i) r (w2 i)).symm
    · exact (cfMul_mul H hordH r b2).symm
  rw [hr]
  have hsum : ∀ i : Fin n, cfMul (w1 i + r * w2 i) (Gs i) =
      cfMul (w1 i) (Gs i) + cfMul (r * w2 i) (Gs i) :=
    fun i => cfMul_add (Gs i) (hordG i) (w1 i) (r * w2 i)
  simp_rw [hsum, Finset.sum_add_distrib, cfMul_add H hordH b1 (r * b2)]
  abel

/-- Recursive `k`-step CycleFold IVC commitment fold. -/
def cfFoldList {G : Type*} [AddCommGroup G] {q : ℕ} :
    G → List (ZMod q × G) → G
  | acc, [] => acc
  | acc, (r, C) :: rest => cfFoldList (acc + cfMul r C) rest

/-- Recursive `k`-step CycleFold witness fold. -/
def cfFoldWitness {q n : ℕ} :
    ((Fin n → ZMod q) × ZMod q) → List (ZMod q × ((Fin n → ZMod q) × ZMod q)) →
      ((Fin n → ZMod q) × ZMod q)
  | wb, [] => wb
  | (w, b), (r, (w', b')) :: rest => cfFoldWitness (fun i => w i + r * w' i, b + r * b') rest

/-- **CycleFold `k`-Step Recursive IVC Accumulator Invariant**:
    by induction over ANY list of `k` folding steps `(r_j, w_j, b_j)`, folding commitments via
    CycleFold's secondary-curve accumulator `cfFoldList` equals committing to the folded witness
    `cfFoldWitness`! -/
theorem cyclefold_k_step_ivc_exact {G : Type*} [AddCommGroup G] {q n : ℕ} [NeZero q]
    (Gs : Fin n → G) (H : G) (hordG : ∀ i : Fin n, q • Gs i = 0) (hordH : q • H = 0)
    (steps : List (ZMod q × ((Fin n → ZMod q) × ZMod q)))
    (w0 : Fin n → ZMod q) (b0 : ZMod q) :
    cfFoldList (cfCommit Gs H w0 b0)
        (steps.map (fun s => (s.1, cfCommit Gs H s.2.1 s.2.2))) =
      let fin := cfFoldWitness (w0, b0) steps
      cfCommit Gs H fin.1 fin.2 := by
  induction steps generalizing w0 b0 with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨r, ⟨w', b'⟩⟩
    simp only [List.map_cons, cfFoldList, cfFoldWitness]
    rw [cyclefold_commit_fold_exact Gs H hordG hordH w0 w' b0 b' r]
    exact ih (fun i => w0 i + r * w' i) (b0 + r * b')

end ProtostarCycleFold
