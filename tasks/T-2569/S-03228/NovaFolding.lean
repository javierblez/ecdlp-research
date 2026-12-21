import Mathlib

/-!
# Nova (Kothapalli-Setty-Tzialla, CRYPTO 2022) Relaxed R1CS Folding Scheme in Lean 4
# Pedersen Vector Commitments, Relaxed R1CS Cross-Term Folding Completeness,
# Constructive 3-Forking Knowledge Extraction, & Degree-2 Schwartz-Zippel Soundness

Standalone Lean 4 + Mathlib formalization over prime-order elliptic-curve groups `G`
(`[AddCommGroup G]`, `[Fact r.Prime]`):

1. **Prime-Order Elliptic-Curve Group & Pedersen Vector Commitments**:
   - `ecMul` scalar laws, `ecMul_sum`, `ecMul_injective`.
   - Pedersen vector commitment `pedersenVecCom Gv H v b = ∑ [v_j]G_j + [b]H`.
   - Additive homomorphism (`pedersen_vec_add`) and scalar homogeneity (`pedersen_vec_smul`).
   - Exact **Zero-TVD Hiding** over uniform blinding scalar `b ∈ ZMod r` (`pedersen_vec_zero_tvd`).
   - Constructive **DLOG Binding Extraction** (`pedersen_vec_binding_dlog`): two distinct openings
     `(v1, b1), (v2, b2)` of the same commitment satisfy `∑ [(v1_j - v2_j)]G_j = [b2 - b1]H`
     (extracting `dlog_P(H)` whenever a single coordinate differs).
2. **Standard & Relaxed R1CS over `ZMod r`**:
   - Linear operator `matVec M z i = ∑ j, M i j * z j` (`matVec_add`, `matVec_smul`).
   - Relaxed R1CS relation `relaxedR1CS A B C u z E`:
     `∀ i, matVec A z i * matVec B z i = u * matVec C z i + E i`.
   - Exact embedding of standard R1CS `(u = 1, E = 0)` (`standard_r1cs_is_relaxed`).
3. **Nova Cross-Term `T` & Non-Interactive Folding Completeness**:
   - Cross-term `novaCrossTerm A B C u1 u2 z1 z2 i = (Az1)_i*(Bz2)_i + (Az2)_i*(Bz1)_i - u1*(Cz2)_i - u2*(Cz1)_i`.
   - Folded instance `(u', z', E') = (u1 + ρ*u2, z1 + ρ•z2, E1 + ρ•T + ρ²•E2)`.
   - Exact **Relaxed R1CS Folding Completeness** (`nova_folding_completeness`) for EVERY `ρ : ZMod r`.
   - Exact **Committed Folding Homomorphism** (`nova_commitment_folding_completeness`):
     `C_W1 + [ρ]C_W2` opens to `(z1 + ρ•z2, rW1 + ρ*rW2)` and
     `C_E1 + [ρ]C_T + [ρ²]C_E2` opens to `(E1 + ρ•T + ρ²•E2, rE1 + ρ*rT + ρ²*rE2)`.
4. **Constructive 3-Forking Knowledge Soundness & `≤ 2 / r` Single-Challenge Bound**:
   - **2-Fork Linear Witness Extraction** (`nova_2fork_witness_extract`): from any two distinct
     challenges `ρ1 ≠ ρ2`, `(z1 + ρ1•z2, z1 + ρ2•z2)` constructively recovers `(z1, z2)`.
   - **3-Fork Quadratic Error Extraction** (`nova_3fork_error_extract`): from any three pairwise
     distinct challenges `ρ1, ρ2, ρ3`, `(E1 + ρ_k•T + ρ_k²•E2)` constructively recovers `(E1, T, E2)`
     via explicit divided differences!
   - **Quadratic Root-Vanishing Lemma** (`quad_three_roots_coeff_zero`): a quadratic
     `c0 + c1*X + c2*X²` over `ZMod r` vanishing at three pairwise distinct points `ρ1, ρ2, ρ3`
     satisfies `c0 = 0 ∧ c1 = 0 ∧ c2 = 0`!
   - **Nova 3-Forking Relaxed R1CS Knowledge Soundness** (`nova_3fork_relaxed_r1cs_soundness`):
     if the folded instance satisfies Relaxed R1CS at THREE pairwise distinct challenges `ρ1, ρ2, ρ3`,
     then BOTH original instances `(u1, z1, E1)` and `(u2, z2, E2)` satisfy Relaxed R1CS AND
     `T = novaCrossTerm A B C u1 u2 z1 z2`!
   - **Degree-2 Schwartz-Zippel Bound (`≤ 2 / r` in `ℚ`)** (`nova_single_challenge_soundness_le_two_div_r`):
     if any constraint fails for `(u1, z1, E1)`, `(u2, z2, E2)`, or `T`, then at most 2 challenges
     `ρ ∈ ZMod r` satisfy the folded Relaxed R1CS relation!

Strictly standard core axioms only (`propext`, `Classical.choice`, `Quot.sound`); zero `sorry`.
-/

namespace NovaFolding

open Finset
open scoped Classical

-- ============================================================================
-- Section 1: Prime-Order Elliptic-Curve Group & Pedersen Vector Commitments
-- ============================================================================

section PedersenCore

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
theorem ecMul_point_zero (a : ZMod r) : ecMul a (0 : G) = 0 := by
  simp only [ecMul, smul_zero]

omit [Fact r.Prime] in
theorem ecMul_point_sum {ι : Type*} (s : Finset ι) (a : ZMod r) (f : ι → G) :
    ecMul a (∑ i ∈ s, f i) = ∑ i ∈ s, ecMul a (f i) := by
  induction s using Finset.cons_induction with
  | empty => simp [ecMul_point_zero]
  | cons x t _hx ih => rw [Finset.sum_cons, Finset.sum_cons, ecMul_point_add, ih]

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

/-- Pedersen vector commitment `Com(v; b) = ∑_{j : Fin n} [v_j] G_j + [b] H`. -/
def pedersenVecCom {n : ℕ} (Gv : Fin n → G) (H : G) (v : Fin n → ZMod r) (b : ZMod r) : G :=
  (∑ j : Fin n, ecMul (v j) (Gv j)) + ecMul b H

/-- **Pedersen Vector Additive Homomorphism**. -/
theorem pedersen_vec_add {n : ℕ} (Gv : Fin n → G) (H : G)
    (hordG : ∀ j, r • Gv j = 0) (hordH : r • H = 0)
    (v1 v2 : Fin n → ZMod r) (b1 b2 : ZMod r) :
    pedersenVecCom Gv H v1 b1 + pedersenVecCom Gv H v2 b2 =
      pedersenVecCom Gv H (fun j => v1 j + v2 j) (b1 + b2) := by
  dsimp only [pedersenVecCom]
  rw [ecMul_add H hordH b1 b2]
  have hsum :
      (∑ j : Fin n, ecMul (v1 j) (Gv j)) + (∑ j : Fin n, ecMul (v2 j) (Gv j)) =
      ∑ j : Fin n, ecMul (v1 j + v2 j) (Gv j) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl; intro j _
    rw [ecMul_add (Gv j) (hordG j)]
  rw [← hsum]
  abel

/-- **Pedersen Vector Scalar Homogeneity**. -/
theorem pedersen_vec_smul {n : ℕ} (Gv : Fin n → G) (H : G)
    (hordG : ∀ j, r • Gv j = 0) (hordH : r • H = 0)
    (ρ : ZMod r) (v : Fin n → ZMod r) (b : ZMod r) :
    ecMul ρ (pedersenVecCom Gv H v b) =
      pedersenVecCom Gv H (fun j => ρ * v j) (ρ * b) := by
  dsimp only [pedersenVecCom]
  rw [ecMul_point_add, ecMul_point_sum, ← ecMul_mul H hordH ρ b]
  congr 1
  apply Finset.sum_congr rfl; intro j _
  rw [← ecMul_mul (Gv j) (hordG j) ρ (v j)]

/-- **Exact Zero-TVD Hiding of Pedersen Vector Commitments**:
    When `G_j = [g_j]P` and `H = [h]P` with `h ≠ 0`, any two vectors `v1, v2` yield
    IDENTICAL commitment distributions over uniform blinding scalar `b ∈ ZMod r` (`TVD = 0`). -/
theorem pedersen_vec_zero_tvd {n : ℕ} (P : G) (hordP : r • P = 0)
    (g : Fin n → ZMod r) (h : ZMod r) (hh : h ≠ 0)
    (v1 v2 : Fin n → ZMod r) (D : G → Prop) :
    let Gv := fun j => ecMul (g j) P
    let H := ecMul h P
    |((Finset.univ.filter (fun b : ZMod r => D (pedersenVecCom Gv H v1 b))).card : ℚ) / (r : ℚ) -
     ((Finset.univ.filter (fun b : ZMod r => D (pedersenVecCom Gv H v2 b))).card : ℚ) / (r : ℚ)| = 0 := by
  dsimp only
  let Δ : ZMod r := (∑ j : Fin n, (v1 j - v2 j) * g j) * h⁻¹
  let shift : ZMod r ≃ ZMod r :=
    { toFun := fun b => b + Δ
      invFun := fun b => b - Δ
      left_inv := fun b => by ring
      right_inv := fun b => by ring }
  have hcom_eq : ∀ b : ZMod r,
      pedersenVecCom (fun j => ecMul (g j) P) (ecMul h P) v2 (shift b) =
      pedersenVecCom (fun j => ecMul (g j) P) (ecMul h P) v1 b := by
    intro b
    simp only [pedersenVecCom, shift, Equiv.coe_fn_mk]
    have hL : (∑ j : Fin n, ecMul (v2 j) (ecMul (g j) P)) =
        ecMul (∑ j : Fin n, v2 j * g j) P := by
      rw [ecMul_sum Finset.univ _ P hordP]
      apply Finset.sum_congr rfl; intro j _
      rw [ecMul_mul P hordP]
    have hR : (∑ j : Fin n, ecMul (v1 j) (ecMul (g j) P)) =
        ecMul (∑ j : Fin n, v1 j * g j) P := by
      rw [ecMul_sum Finset.univ _ P hordP]
      apply Finset.sum_congr rfl; intro j _
      rw [ecMul_mul P hordP]
    rw [hL, hR, ← ecMul_mul P hordP, ← ecMul_mul P hordP,
        ← ecMul_add P hordP, ← ecMul_add P hordP]
    congr 1
    dsimp only [Δ]
    have hsub : (∑ j : Fin n, (v1 j - v2 j) * g j) =
        (∑ j : Fin n, v1 j * g j) - (∑ j : Fin n, v2 j * g j) := by
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro j _; ring
    rw [hsub]
    field_simp [hh]
    ring
  have hcard :
      (Finset.univ.filter (fun b : ZMod r =>
        D (pedersenVecCom (fun j => ecMul (g j) P) (ecMul h P) v1 b))).card =
      (Finset.univ.filter (fun b : ZMod r =>
        D (pedersenVecCom (fun j => ecMul (g j) P) (ecMul h P) v2 b))).card := by
    refine Finset.card_bij
      (fun b _ => shift b)
      (fun b hb => ?_)
      (fun x1 _ x2 _ he => shift.injective he)
      (fun c hc => ?_)
    · rw [Finset.mem_filter] at hb ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [hcom_eq b]; exact hb.2
    · refine ⟨shift.symm c, ?_, shift.apply_symm_apply c⟩
      rw [Finset.mem_filter] at hc ⊢
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [← hcom_eq (shift.symm c), shift.apply_symm_apply c]; exact hc.2
  rw [hcard, sub_self, abs_zero]

/-- **Constructive DLOG Binding Relation**:
    Any collision `Com(v1; b1) = Com(v2; b2)` directly yields a nontrivial linear DLOG relation
    `∑ [(v1_j - v2_j)] G_j = [b2 - b1] H`. -/
theorem pedersen_vec_binding_dlog {n : ℕ} (Gv : Fin n → G) (H : G)
    (hordG : ∀ j, r • Gv j = 0) (hordH : r • H = 0)
    (v1 v2 : Fin n → ZMod r) (b1 b2 : ZMod r)
    (hcol : pedersenVecCom Gv H v1 b1 = pedersenVecCom Gv H v2 b2) :
    (∑ j : Fin n, ecMul (v1 j - v2 j) (Gv j)) = ecMul (b2 - b1) H := by
  dsimp only [pedersenVecCom] at hcol
  have hsum : (∑ j : Fin n, ecMul (v1 j - v2 j) (Gv j)) =
      (∑ j : Fin n, ecMul (v1 j) (Gv j)) - (∑ j : Fin n, ecMul (v2 j) (Gv j)) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro j _
    rw [ecMul_sub (Gv j) (hordG j)]
  rw [hsum, ecMul_sub H hordH]
  exact sub_eq_sub_iff_add_eq_add.mpr (by rw [hcol, add_comm])

end PedersenCore

-- ============================================================================
-- Section 2: Standard & Relaxed R1CS over ZMod r
-- ============================================================================

section RelaxedR1CS

variable {r : ℕ} [Fact r.Prime]

/-- Matrix-vector product `(M z)_i = ∑_{j : Fin n} M i j * z j`. -/
def matVec {m n : ℕ} (M : Fin m → Fin n → ZMod r) (z : Fin n → ZMod r) (i : Fin m) : ZMod r :=
  ∑ j : Fin n, M i j * z j

theorem matVec_add {m n : ℕ} (M : Fin m → Fin n → ZMod r) (z1 z2 : Fin n → ZMod r) (i : Fin m) :
    matVec M (fun j => z1 j + z2 j) i = matVec M z1 i + matVec M z2 i := by
  dsimp only [matVec]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro j _; ring

theorem matVec_smul {m n : ℕ} (M : Fin m → Fin n → ZMod r) (ρ : ZMod r)
    (z : Fin n → ZMod r) (i : Fin m) :
    matVec M (fun j => ρ * z j) i = ρ * matVec M z i := by
  dsimp only [matVec]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl; intro j _; ring

/-- **Relaxed R1CS Relation**: `(A z) ∘ (B z) = u • (C z) + E`. -/
def relaxedR1CS {m n : ℕ} (A B C : Fin m → Fin n → ZMod r)
    (u : ZMod r) (z : Fin n → ZMod r) (E : Fin m → ZMod r) : Prop :=
  ∀ i : Fin m, matVec A z i * matVec B z i = u * matVec C z i + E i

/-- Standard R1CS relation: `(A z) ∘ (B z) = C z`. -/
def standardR1CS {m n : ℕ} (A B C : Fin m → Fin n → ZMod r) (z : Fin n → ZMod r) : Prop :=
  ∀ i : Fin m, matVec A z i * matVec B z i = matVec C z i

/-- Standard R1CS is exact `u = 1, E = 0` specialization of Relaxed R1CS. -/
theorem standard_r1cs_is_relaxed {m n : ℕ} (A B C : Fin m → Fin n → ZMod r) (z : Fin n → ZMod r) :
    standardR1CS A B C z ↔ relaxedR1CS A B C 1 z (fun _ => 0) := by
  simp only [standardR1CS, relaxedR1CS, one_mul, add_zero]

end RelaxedR1CS

-- ============================================================================
-- Section 3: Nova Cross-Term T & Folding Completeness
-- ============================================================================

section NovaFold

variable {r : ℕ} [Fact r.Prime]
variable {G : Type*} [AddCommGroup G]

/-- Nova cross-term vector:
    `T_i = (A z1)_i * (B z2)_i + (A z2)_i * (B z1)_i - u1 * (C z2)_i - u2 * (C z1)_i`. -/
def novaCrossTerm {m n : ℕ} (A B C : Fin m → Fin n → ZMod r)
    (u1 u2 : ZMod r) (z1 z2 : Fin n → ZMod r) (i : Fin m) : ZMod r :=
  matVec A z1 i * matVec B z2 i + matVec A z2 i * matVec B z1 i
    - u1 * matVec C z2 i - u2 * matVec C z1 i

/-- Folded witness vector `z'(ρ) = z1 + ρ • z2`. -/
def novaFoldVec {n : ℕ} (z1 z2 : Fin n → ZMod r) (ρ : ZMod r) : Fin n → ZMod r :=
  fun j => z1 j + ρ * z2 j

/-- Folded error vector `E'(ρ) = E1 + ρ • T + ρ² • E2`. -/
def novaFoldErr {m : ℕ} (E1 T E2 : Fin m → ZMod r) (ρ : ZMod r) : Fin m → ZMod r :=
  fun i => E1 i + ρ * T i + (ρ * ρ) * E2 i

/-- **Exact Quadratic Residual Expansion of Nova Folding**:
    For ANY two instances `(u1, z1, E1)`, `(u2, z2, E2)`, ANY cross-term `T`, and ANY challenge `ρ`,
    the folded Relaxed-R1CS residual at constraint `i` is the exact quadratic in `ρ`:
    `res_i(ρ) = res1_i + ρ * (T_true_i - T_i) + ρ² * res2_i`. -/
theorem nova_residual_quadratic {m n : ℕ} (A B C : Fin m → Fin n → ZMod r)
    (u1 u2 : ZMod r) (z1 z2 : Fin n → ZMod r) (E1 T E2 : Fin m → ZMod r)
    (ρ : ZMod r) (i : Fin m) :
    matVec A (novaFoldVec z1 z2 ρ) i * matVec B (novaFoldVec z1 z2 ρ) i
      - ((u1 + ρ * u2) * matVec C (novaFoldVec z1 z2 ρ) i + novaFoldErr E1 T E2 ρ i) =
    (matVec A z1 i * matVec B z1 i - (u1 * matVec C z1 i + E1 i))
      + ρ * (novaCrossTerm A B C u1 u2 z1 z2 i - T i)
      + (ρ * ρ) * (matVec A z2 i * matVec B z2 i - (u2 * matVec C z2 i + E2 i)) := by
  unfold novaFoldVec
  dsimp only [novaFoldErr, novaCrossTerm]
  rw [matVec_add, matVec_smul, matVec_add, matVec_smul, matVec_add, matVec_smul]
  ring

/-- **Nova Folding Completeness**:
    If `(u1, z1, E1)` and `(u2, z2, E2)` satisfy Relaxed R1CS, then with the honest cross-term
    `T = novaCrossTerm A B C u1 u2 z1 z2`, the folded instance `(u1 + ρ*u2, z1 + ρ•z2, E1 + ρ•T + ρ²•E2)`
    satisfies Relaxed R1CS for EVERY challenge `ρ : ZMod r`! -/
theorem nova_folding_completeness {m n : ℕ} (A B C : Fin m → Fin n → ZMod r)
    (u1 u2 : ZMod r) (z1 z2 : Fin n → ZMod r) (E1 E2 : Fin m → ZMod r)
    (h1 : relaxedR1CS A B C u1 z1 E1) (h2 : relaxedR1CS A B C u2 z2 E2) (ρ : ZMod r) :
    relaxedR1CS A B C (u1 + ρ * u2) (novaFoldVec z1 z2 ρ)
      (novaFoldErr E1 (novaCrossTerm A B C u1 u2 z1 z2) E2 ρ) := by
  intro i
  have hq := nova_residual_quadratic A B C u1 u2 z1 z2 E1 (novaCrossTerm A B C u1 u2 z1 z2) E2 ρ i
  have h1i : matVec A z1 i * matVec B z1 i - (u1 * matVec C z1 i + E1 i) = 0 :=
    sub_eq_zero.mpr (h1 i)
  have h2i : matVec A z2 i * matVec B z2 i - (u2 * matVec C z2 i + E2 i) = 0 :=
    sub_eq_zero.mpr (h2 i)
  rw [h1i, h2i, sub_self, mul_zero, add_zero, mul_zero, add_zero] at hq
  exact sub_eq_zero.mp hq

/-- **Nova Committed Folding Completeness**:
    Folding Pedersen commitments `C_W1 + [ρ]C_W2` and `C_E1 + [ρ]C_T + [ρ²]C_E2` produces
    valid commitments to `(z'(ρ), rW1 + ρ*rW2)` and `(E'(ρ), rE1 + ρ*rT + ρ²*rE2)`! -/
theorem nova_commitment_folding_completeness {m n : ℕ}
    (Gw : Fin n → G) (Ge : Fin m → G) (H : G)
    (hordGw : ∀ j, r • Gw j = 0) (hordGe : ∀ i, r • Ge i = 0) (hordH : r • H = 0)
    (z1 z2 : Fin n → ZMod r) (E1 T E2 : Fin m → ZMod r)
    (rW1 rW2 rE1 rT rE2 ρ : ZMod r) :
    pedersenVecCom Gw H z1 rW1 + ecMul ρ (pedersenVecCom Gw H z2 rW2) =
      pedersenVecCom Gw H (novaFoldVec z1 z2 ρ) (rW1 + ρ * rW2) ∧
    pedersenVecCom Ge H E1 rE1 + ecMul ρ (pedersenVecCom Ge H T rT)
        + ecMul (ρ * ρ) (pedersenVecCom Ge H E2 rE2) =
      pedersenVecCom Ge H (novaFoldErr E1 T E2 ρ) (rE1 + ρ * rT + (ρ * ρ) * rE2) := by
  constructor
  · rw [pedersen_vec_smul Gw H hordGw hordH ρ z2 rW2,
        pedersen_vec_add Gw H hordGw hordH z1 _ rW1 _]
    rfl
  · rw [pedersen_vec_smul Ge H hordGe hordH ρ T rT,
        pedersen_vec_smul Ge H hordGe hordH (ρ * ρ) E2 rE2,
        pedersen_vec_add Ge H hordGe hordH E1 _ rE1 _,
        pedersen_vec_add Ge H hordGe hordH _ _ (rE1 + ρ * rT) _]
    rfl

end NovaFold

-- ============================================================================
-- Section 4: Constructive 3-Forking Extraction & ≤ 2/r Soundness
-- ============================================================================

section NovaSoundness

variable {r : ℕ} [Fact r.Prime]

/-- **2-Fork Linear Witness Extraction**:
    Given `y1 = z1 + ρ1 * z2` and `y2 = z1 + ρ2 * z2` for `ρ1 ≠ ρ2`,
    constructively extracts `z2 = (ρ1 - ρ2)⁻¹ * (y1 - y2)` and `z1 = y1 - ρ1 * z2`. -/
theorem nova_2fork_witness_extract (z1 z2 ρ1 ρ2 : ZMod r) (h12 : ρ1 ≠ ρ2) :
    let y1 := z1 + ρ1 * z2
    let y2 := z1 + ρ2 * z2
    let z2_ext := (ρ1 - ρ2)⁻¹ * (y1 - y2)
    let z1_ext := y1 - ρ1 * z2_ext
    z1_ext = z1 ∧ z2_ext = z2 := by
  dsimp only
  have hsub : ρ1 - ρ2 ≠ 0 := sub_ne_zero.mpr h12
  have hz2 : (ρ1 - ρ2)⁻¹ * (z1 + ρ1 * z2 - (z1 + ρ2 * z2)) = z2 := by
    field_simp [hsub]
    ring
  refine ⟨?_, hz2⟩
  rw [hz2]
  ring

/-- **3-Fork Quadratic Error Extraction (Newton Divided Differences)**:
    Given `q_k = e1 + ρ_k * t + ρ_k² * e2` at three pairwise distinct challenges `ρ1, ρ2, ρ3`,
    explicit divided differences constructively extract `(e1, t, e2)`! -/
theorem nova_3fork_error_extract (e1 t e2 ρ1 ρ2 ρ3 : ZMod r)
    (h12 : ρ1 ≠ ρ2) (h13 : ρ1 ≠ ρ3) (h23 : ρ2 ≠ ρ3) :
    let q1 := e1 + ρ1 * t + (ρ1 * ρ1) * e2
    let q2 := e1 + ρ2 * t + (ρ2 * ρ2) * e2
    let q3 := e1 + ρ3 * t + (ρ3 * ρ3) * e2
    let d12 := (q1 - q2) * (ρ1 - ρ2)⁻¹
    let d23 := (q2 - q3) * (ρ2 - ρ3)⁻¹
    let e2_ext := (d12 - d23) * (ρ1 - ρ3)⁻¹
    let t_ext := d12 - (ρ1 + ρ2) * e2_ext
    let e1_ext := q1 - ρ1 * t_ext - (ρ1 * ρ1) * e2_ext
    e1_ext = e1 ∧ t_ext = t ∧ e2_ext = e2 := by
  dsimp only
  have s12 : ρ1 - ρ2 ≠ 0 := sub_ne_zero.mpr h12
  have s13 : ρ1 - ρ3 ≠ 0 := sub_ne_zero.mpr h13
  have s23 : ρ2 - ρ3 ≠ 0 := sub_ne_zero.mpr h23
  have hd12 : (e1 + ρ1 * t + ρ1 * ρ1 * e2 - (e1 + ρ2 * t + ρ2 * ρ2 * e2)) * (ρ1 - ρ2)⁻¹ =
      t + (ρ1 + ρ2) * e2 := by
    field_simp [s12]; ring
  have hd23 : (e1 + ρ2 * t + ρ2 * ρ2 * e2 - (e1 + ρ3 * t + ρ3 * ρ3 * e2)) * (ρ2 - ρ3)⁻¹ =
      t + (ρ2 + ρ3) * e2 := by
    field_simp [s23]; ring
  have he2 : ((e1 + ρ1 * t + ρ1 * ρ1 * e2 - (e1 + ρ2 * t + ρ2 * ρ2 * e2)) * (ρ1 - ρ2)⁻¹ -
      (e1 + ρ2 * t + ρ2 * ρ2 * e2 - (e1 + ρ3 * t + ρ3 * ρ3 * e2)) * (ρ2 - ρ3)⁻¹) * (ρ1 - ρ3)⁻¹ =
      e2 := by
    rw [hd12, hd23]
    field_simp [s13]; ring
  have ht : (e1 + ρ1 * t + ρ1 * ρ1 * e2 - (e1 + ρ2 * t + ρ2 * ρ2 * e2)) * (ρ1 - ρ2)⁻¹ -
      (ρ1 + ρ2) * e2 = t := by
    rw [hd12]; ring
  refine ⟨?_, ?_, he2⟩
  · rw [he2, ht]; ring
  · rw [he2, ht]

/-- **Quadratic Three-Root Vanishing Lemma**:
    If `c0 + ρ * c1 + (ρ * ρ) * c2 = 0` at three pairwise distinct field elements `ρ1, ρ2, ρ3`,
    then `c0 = 0 ∧ c1 = 0 ∧ c2 = 0`. -/
theorem quad_three_roots_coeff_zero (c0 c1 c2 ρ1 ρ2 ρ3 : ZMod r)
    (h12 : ρ1 ≠ ρ2) (h13 : ρ1 ≠ ρ3) (h23 : ρ2 ≠ ρ3)
    (r1 : c0 + ρ1 * c1 + (ρ1 * ρ1) * c2 = 0)
    (r2 : c0 + ρ2 * c1 + (ρ2 * ρ2) * c2 = 0)
    (r3 : c0 + ρ3 * c1 + (ρ3 * ρ3) * c2 = 0) :
    c0 = 0 ∧ c1 = 0 ∧ c2 = 0 := by
  have hext := nova_3fork_error_extract c0 c1 c2 ρ1 ρ2 ρ3 h12 h13 h23
  dsimp only at hext
  rw [r1, r2, r3] at hext
  rcases hext with ⟨h0, h1, h2⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [← h0]; ring
  · rw [← h1]; ring
  · rw [← h2]; ring

/-- **Nova 3-Forking Relaxed R1CS Knowledge Soundness (CRYPTO 2022 Lemma 1)**:
    If the folded instance `(u1 + ρ*u2, z1 + ρ•z2, E1 + ρ•T + ρ²•E2)` satisfies Relaxed R1CS
    at THREE pairwise distinct challenges `ρ1, ρ2, ρ3 ∈ ZMod r`, then:
    1. `(u1, z1, E1)` satisfies Relaxed R1CS,
    2. `(u2, z2, E2)` satisfies Relaxed R1CS, AND
    3. `T = novaCrossTerm A B C u1 u2 z1 z2`! -/
theorem nova_3fork_relaxed_r1cs_soundness {m n : ℕ} (A B C : Fin m → Fin n → ZMod r)
    (u1 u2 : ZMod r) (z1 z2 : Fin n → ZMod r) (E1 T E2 : Fin m → ZMod r)
    (ρ1 ρ2 ρ3 : ZMod r) (h12 : ρ1 ≠ ρ2) (h13 : ρ1 ≠ ρ3) (h23 : ρ2 ≠ ρ3)
    (hf1 : relaxedR1CS A B C (u1 + ρ1 * u2) (novaFoldVec z1 z2 ρ1) (novaFoldErr E1 T E2 ρ1))
    (hf2 : relaxedR1CS A B C (u1 + ρ2 * u2) (novaFoldVec z1 z2 ρ2) (novaFoldErr E1 T E2 ρ2))
    (hf3 : relaxedR1CS A B C (u1 + ρ3 * u2) (novaFoldVec z1 z2 ρ3) (novaFoldErr E1 T E2 ρ3)) :
    relaxedR1CS A B C u1 z1 E1 ∧
    relaxedR1CS A B C u2 z2 E2 ∧
    T = novaCrossTerm A B C u1 u2 z1 z2 := by
  have hall : ∀ i : Fin m,
      (matVec A z1 i * matVec B z1 i = u1 * matVec C z1 i + E1 i) ∧
      (matVec A z2 i * matVec B z2 i = u2 * matVec C z2 i + E2 i) ∧
      (T i = novaCrossTerm A B C u1 u2 z1 z2 i) := by
    intro i
    have q1 : (matVec A z1 i * matVec B z1 i - (u1 * matVec C z1 i + E1 i))
        + ρ1 * (novaCrossTerm A B C u1 u2 z1 z2 i - T i)
        + (ρ1 * ρ1) * (matVec A z2 i * matVec B z2 i - (u2 * matVec C z2 i + E2 i)) = 0 := by
      rw [← nova_residual_quadratic A B C u1 u2 z1 z2 E1 T E2 ρ1 i]
      exact sub_eq_zero.mpr (hf1 i)
    have q2 : (matVec A z1 i * matVec B z1 i - (u1 * matVec C z1 i + E1 i))
        + ρ2 * (novaCrossTerm A B C u1 u2 z1 z2 i - T i)
        + (ρ2 * ρ2) * (matVec A z2 i * matVec B z2 i - (u2 * matVec C z2 i + E2 i)) = 0 := by
      rw [← nova_residual_quadratic A B C u1 u2 z1 z2 E1 T E2 ρ2 i]
      exact sub_eq_zero.mpr (hf2 i)
    have q3 : (matVec A z1 i * matVec B z1 i - (u1 * matVec C z1 i + E1 i))
        + ρ3 * (novaCrossTerm A B C u1 u2 z1 z2 i - T i)
        + (ρ3 * ρ3) * (matVec A z2 i * matVec B z2 i - (u2 * matVec C z2 i + E2 i)) = 0 := by
      rw [← nova_residual_quadratic A B C u1 u2 z1 z2 E1 T E2 ρ3 i]
      exact sub_eq_zero.mpr (hf3 i)
    obtain ⟨h0, h1, h2⟩ := quad_three_roots_coeff_zero _ _ _ ρ1 ρ2 ρ3 h12 h13 h23 q1 q2 q3
    exact ⟨sub_eq_zero.mp h0, sub_eq_zero.mp h2, (sub_eq_zero.mp h1).symm⟩
  refine ⟨fun i => (hall i).1, fun i => (hall i).2.1, funext (fun i => (hall i).2.2)⟩

/-- **Exact Degree-2 Schwartz-Zippel Soundness (`≤ 2 / r` in `ℚ`)**:
    If EITHER `(u1, z1, E1)` fails Relaxed R1CS, OR `(u2, z2, E2)` fails Relaxed R1CS,
    OR `T ≠ novaCrossTerm A B C u1 u2 z1 z2`, then at most **2** challenges `ρ ∈ ZMod r`
    produce a satisfying folded Relaxed R1CS instance! -/
theorem nova_single_challenge_soundness_le_two_div_r {m n : ℕ}
    (A B C : Fin m → Fin n → ZMod r)
    (u1 u2 : ZMod r) (z1 z2 : Fin n → ZMod r) (E1 T E2 : Fin m → ZMod r)
    (hbad : ¬ (relaxedR1CS A B C u1 z1 E1 ∧ relaxedR1CS A B C u2 z2 E2 ∧
               T = novaCrossTerm A B C u1 u2 z1 z2)) :
    ((Finset.univ.filter (fun ρ : ZMod r =>
      relaxedR1CS A B C (u1 + ρ * u2) (novaFoldVec z1 z2 ρ) (novaFoldErr E1 T E2 ρ))).card : ℚ)
        / (r : ℚ) ≤ 2 / (r : ℚ) := by
  have hr_pos : (0 : ℚ) < (r : ℚ) := by exact_mod_cast (Fact.out : r.Prime).pos
  apply div_le_div_of_nonneg_right _ (le_of_lt hr_pos)
  let S := Finset.univ.filter (fun ρ : ZMod r =>
      relaxedR1CS A B C (u1 + ρ * u2) (novaFoldVec z1 z2 ρ) (novaFoldErr E1 T E2 ρ))
  suffices hcard : S.card ≤ 2 by
    exact_mod_cast hcard
  by_contra hgt
  have h2lt : 2 < S.card := Nat.lt_of_not_le hgt
  have hS1 : S.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨ρ1, hρ1⟩ := hS1
  have hS2 : (S.erase ρ1).Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_erase_of_mem hρ1]
    omega
  obtain ⟨ρ2, hρ2e⟩ := hS2
  have h12 : ρ1 ≠ ρ2 := (Finset.ne_of_mem_erase hρ2e).symm
  have hρ2 : ρ2 ∈ S := Finset.mem_of_mem_erase hρ2e
  have hS3 : ((S.erase ρ1).erase ρ2).Nonempty := by
    apply Finset.card_pos.mp
    rw [Finset.card_erase_of_mem hρ2e, Finset.card_erase_of_mem hρ1]
    omega
  obtain ⟨ρ3, hρ3e⟩ := hS3
  have h23 : ρ2 ≠ ρ3 := (Finset.ne_of_mem_erase hρ3e).symm
  have hρ3e1 : ρ3 ∈ S.erase ρ1 := Finset.mem_of_mem_erase hρ3e
  have h13 : ρ1 ≠ ρ3 := (Finset.ne_of_mem_erase hρ3e1).symm
  have hρ3 : ρ3 ∈ S := Finset.mem_of_mem_erase hρ3e1
  have hf1 := (Finset.mem_filter.mp hρ1).2
  have hf2 := (Finset.mem_filter.mp hρ2).2
  have hf3 := (Finset.mem_filter.mp hρ3).2
  exact hbad (nova_3fork_relaxed_r1cs_soundness A B C u1 u2 z1 z2 E1 T E2 ρ1 ρ2 ρ3 h12 h13 h23 hf1 hf2 hf3)

end NovaSoundness

end NovaFolding
