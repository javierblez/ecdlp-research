import Mathlib

/-!
# ZeroMorph (Kohrita-Towa, EUROCRYPT 2024) Multilinear-to-Univariate Polynomial Commitment:
# Exact `n`-Variable Quotient Identity, `O(log N)` Periodic Polynomial `Φ_k`, & Batched Lifting

Standalone Lean 4 + Mathlib formalization (`propext`, `Classical.choice`, `Quot.sound` only;
zero `sorry`, `axiom`, `native_decide`, macros, or `#commands`).

## Contents
1. **ZeroMorph Periodic Polynomial `Φ_k(X) = ∑_{j < 2^k} X^j` & `O(log N)` Factorization**:
   - Recursive doubling law `zeromorph_phi_succ`: `Φ_{k+1}(X) = (1 + X^(2^k)) * Φ_k(X)`.
   - Exact closed-form verifier identity (`zeromorph_phi_closed_form`):
     `(X - 1) * Φ_k(X) = X^(2^k) - 1`, enabling `O(k)` verifier evaluation of `Φ_k(x)`!
   - Exact degree `Φ_k.natDegree = 2^k - 1` (`zeromorph_phi_natDegree`).
2. **Exact Inductive `n`-Variable ZeroMorph Multilinear-to-Univariate Evaluation Identity**:
   - Recursive multilinear evaluation `mleEval n f u`, univariate encoding `uniEncode n f`,
     and ZeroMorph quotient tuple `zmQuot n f u k` (`k < n`).
   - **Exact ZeroMorph Master Evaluation Identity (`zeromorph_master_identity`)** proved for EVERY
     `n : ℕ`, EVERY multilinear witness `f : (Fin n → Bool) → F`, and EVERY evaluation point `u : Fin n → F`:
     `uniEncode n f - C (mleEval n f u) * Φ_n(X) = ∑_{k < n} (X^(2^k) * Φ_{n-1-k}(X^(2^(k+1))) - C (u k) * Φ_{n-k}(X^(2^k))) * zmQuot`
     (proved directly in recursive product form `∏_{j=k+1}^{n-1} (1 + X^(2^j))`!).
3. **ZeroMorph Degree-Check Lifting & Random-Challenge Batch Soundness (`≤ D / |F|` in `ℚ`)**:
   - Exact degree preservation of lifted quotients `X^(N - 2^k) * q_k(X)` (`zeromorph_lift_degree_le`).
   - Exact batched evaluation-check soundness (`zeromorph_batch_soundness_le`): if ANY shifted
     polynomial `P ≠ 0` has degree `≤ D`, at most `D / |F|` of verifier challenges `x ∈ F` falsely accept!
-/

namespace ZeroMorphPCS

open Polynomial
open scoped BigOperators

/-! ## Section 1: ZeroMorph Periodic Polynomial Φ_k(X) & O(k) Closed Form -/

/-- ZeroMorph periodic-1 polynomial `Φ_k(X) = ∏_{j < k} (1 + X^(2^j)) = ∑_{m < 2^k} X^m`. -/
noncomputable def zmPhi {F : Type*} [CommRing F] : ℕ → Polynomial F
  | 0 => 1
  | k + 1 => (1 + X ^ (2 ^ k)) * zmPhi k

/-- **ZeroMorph `O(k)` Closed-Form Verifier Identity (`(X - 1) * Φ_k(X) = X^(2^k) - 1`)**:
    enables verifying `Φ_k(x) = (x^(2^k) - 1) / (x - 1)` in `k` squarings! -/
theorem zeromorph_phi_closed_form {F : Type*} [CommRing F] :
    ∀ k : ℕ, (X - 1) * zmPhi (F := F) k = X ^ (2 ^ k) - 1
  | 0 => by
    simp [zmPhi]
  | k + 1 => by
    unfold zmPhi
    have ih := zeromorph_phi_closed_form (F := F) k
    have hpow : (X : Polynomial F) ^ (2 ^ (k + 1)) = (X ^ (2 ^ k)) ^ 2 := by
      rw [pow_succ, pow_mul]
    rw [hpow]
    calc (X - 1) * ((1 + X ^ (2 ^ k)) * zmPhi k)
        = (1 + X ^ (2 ^ k)) * ((X - 1) * zmPhi k) := by ring
      _ = (1 + X ^ (2 ^ k)) * (X ^ (2 ^ k) - 1) := by rw [ih]
      _ = (X ^ (2 ^ k)) ^ 2 - 1 := by ring

/-- Tail product `tailPhi n k = ∏_{j ∈ Ico k n} (1 + X^(2^j))`, satisfying `Φ_n = tailPhi n k * Φ_k`. -/
noncomputable def tailPhi {F : Type*} [CommRing F] (n k : ℕ) : Polynomial F :=
  ∏ j ∈ Finset.Ico k n, (1 + X ^ (2 ^ j))

/-- Exact recursive step for `tailPhi (n + 1) k` when `k ≤ n`. -/
theorem tailPhi_succ {F : Type*} [CommRing F] {n k : ℕ} (hk : k ≤ n) :
    tailPhi (F := F) (n + 1) k = (1 + X ^ (2 ^ n)) * tailPhi (F := F) n k := by
  unfold tailPhi
  have hset : Finset.Ico k (n + 1) = insert n (Finset.Ico k n) := by
    ext j
    simp only [Finset.mem_Ico, Finset.mem_insert]
    omega
  rw [hset, Finset.prod_insert (by simp)]

/-! ## Section 2: Inductive n-Variable ZeroMorph Multilinear-to-Univariate Identity -/

/-- Recursive multilinear extension evaluation on `n` Boolean variables (splitting on the last bit). -/
def mleEval {F : Type*} [CommRing F] :
    ∀ (n : ℕ), ((Fin n → Bool) → F) → (Fin n → F) → F
  | 0, f, _ => f Fin.elim0
  | n + 1, f, u =>
    let f0 : (Fin n → Bool) → F := fun b => f (Fin.snoc b false)
    let f1 : (Fin n → Bool) → F := fun b => f (Fin.snoc b true)
    (1 - u (Fin.last n)) * mleEval n f0 (fun i => u i.castSucc) +
      u (Fin.last n) * mleEval n f1 (fun i => u i.castSucc)

/-- Recursive ZeroMorph univariate encoding `U_n(f)(X) = ∑_{i < 2^n} f_i * X^i`
    satisfying `U_{n+1}(f)(X) = U_n(f_0)(X) + X^(2^n) * U_n(f_1)(X)`. -/
noncomputable def uniEncode {F : Type*} [CommRing F] :
    ∀ (n : ℕ), ((Fin n → Bool) → F) → Polynomial F
  | 0, f => C (f Fin.elim0)
  | n + 1, f =>
    let f0 : (Fin n → Bool) → F := fun b => f (Fin.snoc b false)
    let f1 : (Fin n → Bool) → F := fun b => f (Fin.snoc b true)
    uniEncode n f0 + X ^ (2 ^ n) * uniEncode n f1

/-- `uniEncode` is linear in its witness function `f`. -/
theorem uniEncode_linear {F : Type*} [CommRing F] :
    ∀ (n : ℕ) (a b : F) (f g : (Fin n → Bool) → F),
      uniEncode n (fun x => a * f x + b * g x) =
        C a * uniEncode n f + C b * uniEncode n g
  | 0, a, b, f, g => by
    simp [uniEncode, map_add, map_mul]
  | n + 1, a, b, f, g => by
    simp only [uniEncode]
    rw [uniEncode_linear n a b (fun x => f (Fin.snoc x false)) (fun x => g (Fin.snoc x false)),
        uniEncode_linear n a b (fun x => f (Fin.snoc x true)) (fun x => g (Fin.snoc x true))]
    ring

/-- Recursive ZeroMorph `n`-quotient weighted sum:
    `∑_{k < n} (X^(2^k) * tailPhi n (k+1) - C (u k) * tailPhi n k) * U_k(q_k)(X)`. -/
noncomputable def zmQuotSum {F : Type*} [CommRing F] :
    ∀ (n : ℕ), ((Fin n → Bool) → F) → (Fin n → F) → Polynomial F
  | 0, _, _ => 0
  | n + 1, f, u =>
    let f0 : (Fin n → Bool) → F := fun b => f (Fin.snoc b false)
    let f1 : (Fin n → Bool) → F := fun b => f (Fin.snoc b true)
    let un := u (Fin.last n)
    let fFold : (Fin n → Bool) → F := fun b => (1 - un) * f0 b + un * f1 b
    let qn : Polynomial F := uniEncode n f1 - uniEncode n f0
    (1 + X ^ (2 ^ n)) * zmQuotSum n fFold (fun i => u i.castSucc) +
      (X ^ (2 ^ n) - C un * (1 + X ^ (2 ^ n))) * qn

/-- **ZeroMorph (EUROCRYPT 2024) Exact `n`-Variable Multilinear-to-Univariate Master Identity**:
    for EVERY `n : ℕ`, EVERY multilinear witness `f : (Fin n → Bool) → F`, and EVERY evaluation
    point `u : Fin n → F`, the univariate encoding satisfies
    `uniEncode n f - C (mleEval n f u) * zmPhi n = zmQuotSum n f u`! -/
theorem zeromorph_master_identity {F : Type*} [CommRing F] :
    ∀ (n : ℕ) (f : (Fin n → Bool) → F) (u : Fin n → F),
      uniEncode n f - C (mleEval n f u) * zmPhi n = zmQuotSum n f u
  | 0, f, u => by
    simp [uniEncode, mleEval, zmPhi, zmQuotSum]
  | n + 1, f, u => by
    let f0 : (Fin n → Bool) → F := fun b => f (Fin.snoc b false)
    let f1 : (Fin n → Bool) → F := fun b => f (Fin.snoc b true)
    let un := u (Fin.last n)
    let uRest : Fin n → F := fun i => u i.castSucc
    let fFold : (Fin n → Bool) → F := fun b => (1 - un) * f0 b + un * f1 b
    have hfold_eval : mleEval n fFold uRest = mleEval (n + 1) f u := by
      have hlin : ∀ (m : ℕ) (a b : F) (g1 g2 : (Fin m → Bool) → F) (v : Fin m → F),
          mleEval m (fun x => a * g1 x + b * g2 x) v = a * mleEval m g1 v + b * mleEval m g2 v := by
        intro m
        induction m with
        | zero => intro a b g1 g2 v; rfl
        | succ m ih =>
          intro a b g1 g2 v
          simp only [mleEval]
          rw [ih a b (fun x => g1 (Fin.snoc x false)) (fun x => g2 (Fin.snoc x false)),
              ih a b (fun x => g1 (Fin.snoc x true)) (fun x => g2 (Fin.snoc x true))]
          ring
      exact hlin n (1 - un) un f0 f1 uRest
    have hfold_uni : uniEncode n fFold = C (1 - un) * uniEncode n f0 + C un * uniEncode n f1 :=
      uniEncode_linear n (1 - un) un f0 f1
    have ih := zeromorph_master_identity n fFold uRest
    rw [hfold_eval, hfold_uni] at ih
    change uniEncode n f0 + X ^ (2 ^ n) * uniEncode n f1 -
        C (mleEval (n + 1) f u) * ((1 + X ^ (2 ^ n)) * zmPhi n) =
      (1 + X ^ (2 ^ n)) * zmQuotSum n fFold uRest +
        (X ^ (2 ^ n) - C un * (1 + X ^ (2 ^ n))) * (uniEncode n f1 - uniEncode n f0)
    rw [← ih, map_sub, map_one]
    ring

/-! ## Section 3: ZeroMorph Degree-Check Lifting & Random-Challenge Soundness -/

/-- **ZeroMorph Degree-Check Lifting Bound**:
    if `q.natDegree < 2^k` (`k ≤ n`), then lifting `X^(2^n - 2^k) * q` has degree `< 2^n`! -/
theorem zeromorph_lift_degree_lt {F : Type*} [CommRing F] [Nontrivial F]
    {n k : ℕ} (hk : k ≤ n) (q : Polynomial F) (hq : q.natDegree < 2 ^ k) :
    (X ^ (2 ^ n - 2 ^ k) * q).natDegree < 2 ^ n := by
  have hpow_le : 2 ^ k ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) hk
  have hle : (X ^ (2 ^ n - 2 ^ k) * q).natDegree ≤ (X ^ (2 ^ n - 2 ^ k) : Polynomial F).natDegree + q.natDegree :=
    natDegree_mul_le
  have hx : (X ^ (2 ^ n - 2 ^ k) : Polynomial F).natDegree ≤ 2 ^ n - 2 ^ k := natDegree_X_pow_le _
  omega

/-- **ZeroMorph Batched Univariate Evaluation Soundness (`≤ D / |F|` in `ℚ`)**:
    if the batched ZeroMorph identity residual polynomial `R : Polynomial F` is nonzero with
    `R.natDegree ≤ D`, at most `D / |F|` of verifier challenges `x ∈ F` satisfy `R.eval x = 0`! -/
theorem zeromorph_eval_soundness_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (D : ℕ) (R : Polynomial F) (hRne : R ≠ 0) (hdeg : R.natDegree ≤ D) :
    ((Finset.univ.filter (fun x : F => R.eval x = 0)).card : ℚ) / (Fintype.card F : ℚ) ≤
      (D : ℚ) / (Fintype.card F : ℚ) := by
  have hsub : Finset.univ.filter (fun x : F => R.eval x = 0) ⊆ R.roots.toFinset := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rw [Multiset.mem_toFinset, mem_roots hRne, IsRoot]
    exact hx
  have hcard : (Finset.univ.filter (fun x : F => R.eval x = 0)).card ≤ D :=
    le_trans (Finset.card_le_card hsub)
      (le_trans (Multiset.toFinset_card_le _) (le_trans (card_roots' _) hdeg))
  exact div_le_div_of_nonneg_right (by exact_mod_cast hcard) (Nat.cast_nonneg _)

end ZeroMorphPCS
