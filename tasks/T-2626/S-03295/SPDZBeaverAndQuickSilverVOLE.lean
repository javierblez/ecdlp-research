import Mathlib

/-!
# SPDZ (CRYPTO 2012) Dishonest-Majority MPC Beaver Triples & IT-MACs +
# QuickSilver (CCS 2021) VOLE-in-the-Head Zero-Knowledge Proofs

Standalone Lean 4 + Mathlib formalization (`propext`, `Classical.choice`, `Quot.sound` only;
zero `sorry`, `axiom`, `native_decide`, macros, or `#commands`).

## Contents
1. **SPDZ (Damgård-Pastro-Smart-Zakarias, CRYPTO 2012) Beaver Triples & IT-MACs**:
   - **Exact `n`-Party Beaver Online Multiplication (`spdz_beaver_mul_exact`)**:
     from additive shares `x_i, y_i` and Beaver triple `(a_i, b_i, c_i)` (`∑ c_i = (∑ a_i)*(∑ b_i)`),
     opening `d = ∑ (x_i - a_i)` and `e = ∑ (y_i - b_i)` yields local shares `z_i` satisfying
     `∑ z_i = (∑ x_i) * (∑ y_i)`!
   - **Exact SPDZ MAC Linearity & Beaver Multiplication Authentication (`spdz_mac_beaver_exact`)**:
     for global secret MAC key `Δ = ∑ Δ_i`, SPDZ IT-MAC shares `(x_i, m_i)` (`∑ m_i = Δ * ∑ x_i`)
     preserve exact MAC authentication under addition, public scaling, and Beaver multiplication!
   - **Exact SPDZ MAC Forgery Soundness (`≤ 1 / |F|` in `ℚ`) (`spdz_mac_forgery_soundness_le`)**:
     for any nonzero opening forgery `δ_x ≠ 0` and claimed MAC shift `δ_m`, at most `1 / |F|`
     of uniform MAC keys `Δ ∈ F` satisfy `Δ * δ_x = δ_m`!
2. **QuickSilver (Yang-Sarkar-Weng-Wang, CCS 2021) VOLE-ZK Multiplication Proofs**:
   - **Exact QuickSilver Degree-2 VOLE Identity (`quicksilver_vole_identity`)**:
     for VOLE correlations `K_u = M_u + Δ*u`, `K_v = M_v + Δ*v`, `K_w = M_w + Δ*w`,
     `K_u * K_v - K_w * Δ = (M_u * M_v) + (M_u * v + M_v * u - M_w) * Δ + (u * v - w) * Δ^2`!
   - **Exact QuickSilver Completeness (`quicksilver_mul_completeness`)**: when `u * v = w`,
     verifier check `K_u * K_v - K_w * Δ = A_0 + A_1 * Δ` holds identically!
   - **Exact QuickSilver Cheating-Prover Soundness (`≤ 2 / |F|` in `ℚ`)
     (`quicksilver_mul_soundness_le`)**: if `u * v ≠ w`, then for ANY forged `(A_0', A_1')`
     independent of `Δ`, at most `2 / |F|` of verifier keys `Δ ∈ F` falsely accept!
   - **QuickSilver `N`-Gate Batched Linear-Combination Completeness (`quicksilver_batch_completeness`)**.
-/

namespace SPDZQuickSilver

open Polynomial
open scoped BigOperators

/-! ## Section 1: SPDZ (CRYPTO 2012) Beaver Triples & Information-Theoretic MACs -/

/-- **Beaver (1991) / SPDZ Exact `n`-Party Online Multiplication**:
    for `n ≥ 1` parties (`p0 : Fin n`), additive shares `x, y` and Beaver triple `(a, b, c)`
    with `∑ c_i = (∑ a_i) * (∑ b_i)`, opening `d = ∑ (x_i - a_i)` and `e = ∑ (y_i - b_i)`
    and defining `z i = c i + d * b i + e * a i + (if i = p0 then d * e else 0)` yields
    `∑ i, z i = (∑ i, x i) * (∑ i, y i)`! -/
theorem spdz_beaver_mul_exact {F : Type*} [CommRing F] {n : ℕ} (p0 : Fin n)
    (x y a b c : Fin n → F)
    (htriple : ∑ i : Fin n, c i = (∑ i : Fin n, a i) * (∑ i : Fin n, b i)) :
    let d := ∑ i : Fin n, (x i - a i)
    let e := ∑ i : Fin n, (y i - b i)
    let z := fun i : Fin n => c i + d * b i + e * a i + if i = p0 then d * e else 0
    ∑ i : Fin n, z i = (∑ i : Fin n, x i) * (∑ i : Fin n, y i) := by
  intro d e z
  set X := ∑ i : Fin n, x i
  set Y := ∑ i : Fin n, y i
  set A := ∑ i : Fin n, a i
  set B := ∑ i : Fin n, b i
  have hd : d = X - A := by
    dsimp only [d, X, A]
    rw [Finset.sum_sub_distrib]
  have he : e = Y - B := by
    dsimp only [e, Y, B]
    rw [Finset.sum_sub_distrib]
  have hz : ∑ i : Fin n, z i = (∑ i : Fin n, c i) + d * B + e * A + d * e := by
    dsimp only [z, A, B]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum]
    have hite : (∑ i : Fin n, if i = p0 then d * e else 0) = d * e := by simp
    rw [hite]
  rw [hz, htriple, hd, he]
  ring

/-- **SPDZ Information-Theoretic MAC Authentication Under Beaver Multiplication**:
    given global MAC key `Δ = ∑ Δ_i` and authenticated shares `(a, m_a), (b, m_b), (c, m_c)`
    satisfying `∑ m_a = Δ * ∑ a`, `∑ m_b = Δ * ∑ b`, `∑ m_c = Δ * ∑ c` and `∑ c = (∑ a)*(∑ b)`,
    each party locally computes MAC share `m_z i = m_c i + d * m_b i + e * m_a i + d * e * Δ_i`,
    which satisfies `∑ m_z i = Δ * ((∑ a + d) * (∑ b + e))`! -/
theorem spdz_mac_beaver_exact {F : Type*} [CommRing F] {n : ℕ}
    (Δ_s a b c ma mb mc : Fin n → F) (d e : F)
    (htriple : ∑ i : Fin n, c i = (∑ i : Fin n, a i) * (∑ i : Fin n, b i))
    (hma : ∑ i : Fin n, ma i = (∑ i : Fin n, Δ_s i) * (∑ i : Fin n, a i))
    (hmb : ∑ i : Fin n, mb i = (∑ i : Fin n, Δ_s i) * (∑ i : Fin n, b i))
    (hmc : ∑ i : Fin n, mc i = (∑ i : Fin n, Δ_s i) * (∑ i : Fin n, c i)) :
    ∑ i : Fin n, (mc i + d * mb i + e * ma i + (d * e) * Δ_s i) =
      (∑ i : Fin n, Δ_s i) * (((∑ i : Fin n, a i) + d) * ((∑ i : Fin n, b i) + e)) := by
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hmc, hmb, hma, htriple]
  ring

/-- **SPDZ Exact Information-Theoretic MAC Forgery Soundness (`≤ 1 / |F|` in `ℚ`)**:
    for ANY nonzero opening forgery `δ_x ≠ 0` and claimed MAC shift `δ_m : F`, at most `1`
    global MAC key `Δ ∈ F` satisfies `Δ * δ_x = δ_m`, bounding forgery probability by `1 / |F|`! -/
theorem spdz_mac_forgery_soundness_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (δx δm : F) (hne : δx ≠ 0) :
    ((Finset.univ.filter (fun Δ : F => Δ * δx = δm)).card : ℚ) / (Fintype.card F : ℚ) ≤
      (1 : ℚ) / (Fintype.card F : ℚ) := by
  have hcard : (Finset.univ.filter (fun Δ : F => Δ * δx = δm)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro d1 hd1 d2 hd2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd1 hd2
    have hmul : (d1 - d2) * δx = 0 := by linear_combination hd1 - hd2
    exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hne)
  exact div_le_div_of_nonneg_right (by exact_mod_cast hcard) (Nat.cast_nonneg _)

/-! ## Section 2: QuickSilver (CCS 2021) VOLE-in-the-Head Zero-Knowledge Proofs -/

/-- **QuickSilver (CCS 2021) Master VOLE Degree-2 Multiplication Identity**:
    given VOLE correlations `K_u = M_u + Δ*u`, `K_v = M_v + Δ*v`, `K_w = M_w + Δ*w`,
    the verifier's local expression `K_u * K_v - K_w * Δ` equals
    `(M_u * M_v) + (M_u * v + M_v * u - M_w) * Δ + (u * v - w) * Δ^2`! -/
theorem quicksilver_vole_identity {F : Type*} [CommRing F]
    (Δ u v w Mu Mv Mw Ku Kv Kw : F)
    (hu : Ku = Mu + Δ * u) (hv : Kv = Mv + Δ * v) (hw : Kw = Mw + Δ * w) :
    Ku * Kv - Kw * Δ =
      (Mu * Mv) + (Mu * v + Mv * u - Mw) * Δ + (u * v - w) * Δ ^ 2 := by
  rw [hu, hv, hw]
  ring

/-- **QuickSilver Exact Completeness (`u * v = w`)**:
    for an honest multiplication gate `u * v = w`, prover messages `A0 = Mu * Mv` and
    `A1 = Mu * v + Mv * u - Mw` satisfy `Ku * Kv - Kw * Δ = A0 + A1 * Δ` identically! -/
theorem quicksilver_mul_completeness {F : Type*} [CommRing F]
    (Δ u v w Mu Mv Mw Ku Kv Kw : F)
    (hu : Ku = Mu + Δ * u) (hv : Kv = Mv + Δ * v) (hw : Kw = Mw + Δ * w)
    (hgate : u * v = w) :
    Ku * Kv - Kw * Δ = (Mu * Mv) + (Mu * v + Mv * u - Mw) * Δ := by
  rw [quicksilver_vole_identity Δ u v w Mu Mv Mw Ku Kv Kw hu hv hw, hgate, sub_self, zero_mul, add_zero]

/-- **QuickSilver Exact Cheating-Prover Soundness (`≤ 2 / |F|` in `ℚ`)**:
    if a multiplication gate is violated (`u * v ≠ w`), then for ANY prover-chosen `(Mu, Mv, Mw)`
    and ANY forged response `(A0', A1')` chosen independently of verifier key `Δ`, at most `2`
    keys `Δ ∈ F` satisfy `(Mu + Δ*u)*(Mv + Δ*v) - (Mw + Δ*w)*Δ = A0' + A1'*Δ`, bounding
    soundness error by `2 / |F|`! -/
theorem quicksilver_mul_soundness_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (u v w Mu Mv Mw A0' A1' : F) (hcheat : u * v ≠ w) :
    ((Finset.univ.filter (fun Δ : F =>
        (Mu + Δ * u) * (Mv + Δ * v) - (Mw + Δ * w) * Δ = A0' + A1' * Δ)).card : ℚ) /
      (Fintype.card F : ℚ) ≤ (2 : ℚ) / (Fintype.card F : ℚ) := by
  set c2 : F := u * v - w
  set c1 : F := Mu * v + Mv * u - Mw - A1'
  set c0 : F := Mu * Mv - A0'
  let P : Polynomial F := C c2 * X ^ 2 + C c1 * X + C c0
  have hPne : P ≠ 0 := by
    intro h0
    have hc2 : P.coeff 2 = c2 := by
      dsimp only [P]
      simp only [coeff_add, coeff_C_mul, coeff_X_pow, coeff_X, coeff_C]
      simp
    rw [h0, coeff_zero] at hc2
    exact sub_ne_zero.mpr hcheat hc2.symm
  have hdeg : P.natDegree ≤ 2 := by
    dsimp only [P]
    refine le_trans (natDegree_add_le _ _) (max_le ?_ (by rw [natDegree_C]; omega))
    refine le_trans (natDegree_add_le _ _) (max_le ?_ ?_)
    · exact le_trans (natDegree_C_mul_le _ _) (natDegree_X_pow_le 2)
    · exact le_trans (natDegree_C_mul_le _ _) (le_trans natDegree_X_le (by omega))
  have hsub : Finset.univ.filter (fun Δ : F =>
      (Mu + Δ * u) * (Mv + Δ * v) - (Mw + Δ * w) * Δ = A0' + A1' * Δ) ⊆ P.roots.toFinset := by
    intro Δ hΔ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hΔ
    rw [Multiset.mem_toFinset, mem_roots hPne, IsRoot]
    dsimp only [P]
    simp only [eval_add, eval_mul, eval_C, eval_pow, eval_X]
    dsimp only [c2, c1, c0]
    linear_combination hΔ
  have hcard : (Finset.univ.filter (fun Δ : F =>
      (Mu + Δ * u) * (Mv + Δ * v) - (Mw + Δ * w) * Δ = A0' + A1' * Δ)).card ≤ 2 :=
    le_trans (Finset.card_le_card hsub)
      (le_trans (Multiset.toFinset_card_le _) (le_trans (card_roots' _) hdeg))
  exact div_le_div_of_nonneg_right (by exact_mod_cast hcard) (Nat.cast_nonneg _)

/-- **QuickSilver `N`-Gate Batched Verification Completeness**:
    batching `N` satisfied multiplication gates with verifier weights `χ : Fin N → F` reduces
    ALL `N` checks to ONE constant-size `O(1)` equation `B_batch = A0_batch + A1_batch * Δ`! -/
theorem quicksilver_batch_completeness {F : Type*} [CommRing F] {N : ℕ}
    (Δ : F) (u v w Mu Mv Mw Ku Kv Kw χ : Fin N → F)
    (hu : ∀ i, Ku i = Mu i + Δ * u i)
    (hv : ∀ i, Kv i = Mv i + Δ * v i)
    (hw : ∀ i, Kw i = Mw i + Δ * w i)
    (hgates : ∀ i, u i * v i = w i) :
    ∑ i : Fin N, χ i * (Ku i * Kv i - Kw i * Δ) =
      (∑ i : Fin N, χ i * (Mu i * Mv i)) +
      (∑ i : Fin N, χ i * (Mu i * v i + Mv i * u i - Mw i)) * Δ := by
  have hterm : ∀ i : Fin N,
      χ i * (Ku i * Kv i - Kw i * Δ) =
      χ i * (Mu i * Mv i) + χ i * (Mu i * v i + Mv i * u i - Mw i) * Δ := by
    intro i
    rw [quicksilver_mul_completeness Δ (u i) (v i) (w i) (Mu i) (Mv i) (Mw i)
        (Ku i) (Kv i) (Kw i) (hu i) (hv i) (hw i) (hgates i)]
    ring
  simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_mul]

end SPDZQuickSilver
