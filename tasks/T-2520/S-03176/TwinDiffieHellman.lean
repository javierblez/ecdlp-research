import Mathlib

/-!
# Cash-Kiltz-Shoup (EUROCRYPT 2008) Twin Diffie-Hellman (Twin-DH) in Lean 4
# Exact Finite Trapdoor Test (`<= 1/r` False-Positive Bound),
# Tight `q`-Query Strong Twin-DH <-> CDH Reduction (`<= q/r` Simulation Error),
# Exact Zero-TVD Trapdoor Hiding, & Hashed Twin-ElGamal KEM

Standalone Lean 4 + Mathlib formalization over any prime-order elliptic-curve
group `[AddCommGroup G]` with generator `P : G` (`r • P = 0`, `P ≠ 0`), prime `r`:

1. **Prime-Order Elliptic Curve Group Core**:
   - `ecMul`, `ecMul_zero`, `ecMul_one`, `nsmul_mod_eq`, `ecMul_add`, `ecMul_mul`,
     `ecMul_neg`, `ecMul_sub`, `ecMul_eq_zero_iff`, `ecMul_injective`.
2. **Cash-Kiltz-Shoup Trapdoor Test Theorem**:
   - Reparameterization `X2 = [u]X1 + [s]P` (`s = x2 - u * x1`),
   - Exact zero-TVD information-theoretic hiding of the trapdoor slope `u` via explicit
     bijection `trapdoorKeyEquiv : (ZMod r × ZMod r) ≃ (ZMod r × ZMod r)`,
   - Zero false negatives (`trapdoor_test_completeness`),
   - Exact algebraic characterization `u * (z1 - x1 * y) = z2 - x2 * y`,
   - Exact `<= 1` bad-trapdoor bound for any false tuple (`trapdoor_test_false_positive_unique`,
     `trapdoor_test_false_positive_zero_when_z1_right`, `trapdoor_test_exact_card_le_one`),
   - Exact rational `<= 1/r` false-positive bound (`trapdoor_test_error_le_inv_r`).
3. **Exact Finite `q`-Query Strong Twin-DH <-> CDH Reduction (`<= q/r` Failure)**:
   - Every single oracle query (true or false) disagrees with the real Twin-DDH oracle on
     at most `1` trapdoor `u` (`single_query_mismatch_card_le_one`),
   - Exact finite union bound across `q` arbitrary oracle queries: at most `q` bad trapdoors
     (`q_query_simulation_error_card_le_q`, `strong_twin_dh_to_cdh_simulation_bound`),
   - Exact CDH extraction & trapdoor self-verification (`cdh_extraction_from_twin_dh`),
   - Exact finite advantage reduction bound in `ℚ`:
     `Pr[CDH succeeds via Trapdoor Oracle] ≥ Pr[Strong Twin-DH succeeds] - q / r`
     (`strong_twin_dh_to_cdh_advantage_bound`).
4. **Hashed Twin-ElGamal KEM & Random Self-Reducibility**:
   - Exact decapsulation completeness (`twin_elgamal_kem_completeness`),
   - Trapdoor decapsulation verification (`twin_elgamal_trapdoor_decaps_completeness`),
   - Exact zero-TVD ROM message hiding (`twin_elgamal_kem_zero_tvd_rom_hiding`),
   - Twin-DH random self-reducibility & exact inverse recovery (`twin_dh_random_self_reducibility`).

Strictly standard core axioms only (`propext`, `Classical.choice`, `Quot.sound`); zero `sorry`.
-/

namespace TwinDiffieHellman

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
-- Section 2: Cash-Kiltz-Shoup Trapdoor Test Theorem (Exact Finite <= 1/r Bound)
-- ============================================================================

section TrapdoorTest

variable {r : ℕ} [Fact r.Prime]
variable {G : Type*} [AddCommGroup G]

/-- Trapdoor shift `s = x2 - u * x1` so that `X2 = [u]X1 + [s]P` for every slope `u`. -/
def trapdoorShift (x1 x2 u : ZMod r) : ZMod r := x2 - u * x1

/-- Reparameterization identity: for ANY trapdoor slope `u : ZMod r`,
    `[x2]P = [u]([x1]P) + [x2 - u*x1]P`. -/
theorem trapdoor_reparameterization (P : G) (hord : r • P = 0) (x1 x2 u : ZMod r) :
    ecMul x2 P = ecMul u (ecMul x1 P) + ecMul (trapdoorShift x1 x2 u) P := by
  unfold trapdoorShift
  rw [← ecMul_mul P hord u x1, ← ecMul_add P hord]
  congr 1
  ring

/-- Explicit bijection `(u, s) ↦ (u, u * x1 + s)` proving that for any fixed `x1`,
    uniform independent `(u, s)` maps bijectively to uniform independent `(u, x2)`. -/
def trapdoorKeyEquiv (x1 : ZMod r) : (ZMod r × ZMod r) ≃ (ZMod r × ZMod r) where
  toFun p := (p.1, p.1 * x1 + p.2)
  invFun q := (q.1, q.2 - q.1 * x1)
  left_inv p := by
    rcases p with ⟨u, s⟩
    exact Prod.ext rfl (by dsimp only; ring)
  right_inv q := by
    rcases q with ⟨u, x2⟩
    exact Prod.ext rfl (by dsimp only; ring)

/-- **Exact Zero-TVD Information-Theoretic Trapdoor Hiding**:
    For any fixed `x1` and any distinguisher `D : ZMod r × G → Bool` observing `(u, X2)`
    versus an independent uniform public key `X2 = [x2]P`, the distribution of `(u, [u]X1 + [s]P)`
    over uniform `(u, s)` is IDENTICAL to `(u, [x2]P)` over uniform `(u, x2)` (`TVD = 0` in `ℚ`)! -/
theorem trapdoor_slope_perfect_hiding_zero_tvd (P : G) (hord : r • P = 0)
    (x1 : ZMod r) (D : ZMod r × G → Bool) :
    |(((Finset.univ.filter (fun p : ZMod r × ZMod r =>
        D (p.1, ecMul p.1 (ecMul x1 P) + ecMul p.2 P) = true)).card : ℚ) / ((r : ℚ) ^ 2)) -
     (((Finset.univ.filter (fun q : ZMod r × ZMod r =>
        D (q.1, ecMul q.2 P) = true)).card : ℚ) / ((r : ℚ) ^ 2))| = 0 := by
  let e := trapdoorKeyEquiv x1
  have hpoint : ∀ p : ZMod r × ZMod r,
      ecMul p.1 (ecMul x1 P) + ecMul p.2 P = ecMul (e p).2 P := by
    intro p
    simp only [e, trapdoorKeyEquiv, Equiv.coe_fn_mk]
    rw [← ecMul_mul P hord p.1 x1, ← ecMul_add P hord]
  have hcard :
      (Finset.univ.filter (fun p : ZMod r × ZMod r =>
        D (p.1, ecMul p.1 (ecMul x1 P) + ecMul p.2 P) = true)).card =
      (Finset.univ.filter (fun q : ZMod r × ZMod r =>
        D (q.1, ecMul q.2 P) = true)).card := by
    refine Finset.card_bij (fun p _ => e p) ?_ ?_ ?_
    · intro p hp
      rcases Finset.mem_filter.mp hp with ⟨_, hDp⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have h1 : (e p).1 = p.1 := rfl
      rw [h1, ← hpoint p]
      exact hDp
    · intro a _ b _ hab
      exact e.injective hab
    · intro q hq
      rcases Finset.mem_filter.mp hq with ⟨_, hDq⟩
      refine ⟨e.symm q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply q⟩
      have h1 : (e.symm q).1 = q.1 := rfl
      have h2 := hpoint (e.symm q)
      rw [e.apply_symm_apply q] at h2
      rw [h2, h1]
      exact hDq
  rw [hcard, sub_self, abs_zero]

/-- Real Twin-DDH predicate: `(Z1, Z2) = ([x1*y]P, [x2*y]P)`. -/
def isTwinDH (P : G) (x1 x2 y : ZMod r) (Z1 Z2 : G) : Prop :=
  Z1 = ecMul (x1 * y) P ∧ Z2 = ecMul (x2 * y) P

/-- Cash-Kiltz-Shoup Trapdoor Test: checks `Z2 = [u]Z1 + [s]Y` where `s = x2 - u * x1`. -/
def trapdoorTest (_P : G) (x1 x2 u : ZMod r) (Y Z1 Z2 : G) : Prop :=
  Z2 = ecMul u Z1 + ecMul (trapdoorShift x1 x2 u) Y

/-- **Trapdoor Test Completeness (Zero False Negatives)**:
    Every genuine Twin-DH tuple `(Y, Z1, Z2) = ([y]P, [x1*y]P, [x2*y]P)` passes the
    Trapdoor Test for EVERY trapdoor slope `u : ZMod r`! -/
theorem trapdoor_test_completeness (P : G) (hord : r • P = 0)
    (x1 x2 y u : ZMod r) (Z1 Z2 : G) (htwin : isTwinDH P x1 x2 y Z1 Z2) :
    trapdoorTest P x1 x2 u (ecMul y P) Z1 Z2 := by
  rcases htwin with ⟨hZ1, hZ2⟩
  unfold trapdoorTest trapdoorShift
  rw [hZ1, hZ2, ← ecMul_mul P hord u (x1 * y), ← ecMul_mul P hord (x2 - u * x1) y,
      ← ecMul_add P hord]
  congr 1
  ring

/-- **Exact Scalar Characterization of the Trapdoor Test**:
    For group elements `Y = [y]P`, `Z1 = [z1]P`, `Z2 = [z2]P`, `trapdoorTest` holds
    iff `u * (z1 - x1 * y) = z2 - x2 * y` in `ZMod r`. -/
theorem trapdoor_test_iff_scalar (P : G) (hord : r • P = 0) (hP : P ≠ 0)
    (x1 x2 y z1 z2 u : ZMod r) :
    trapdoorTest P x1 x2 u (ecMul y P) (ecMul z1 P) (ecMul z2 P) ↔
    u * (z1 - x1 * y) = z2 - x2 * y := by
  unfold trapdoorTest trapdoorShift
  rw [← ecMul_mul P hord u z1, ← ecMul_mul P hord (x2 - u * x1) y, ← ecMul_add P hord]
  constructor
  · intro h
    have hsc := ecMul_injective P hord hP h
    linear_combination -hsc
  · intro h
    congr 1
    linear_combination -h

/-- **Exact Unique Bad-Trapdoor Theorem (when `z1 ≠ x1 * y`)**:
    When `z1 ≠ x1 * y`, `trapdoorTest` passes iff `u = (z2 - x2 * y) * (z1 - x1 * y)⁻¹`. -/
theorem trapdoor_test_false_positive_unique (P : G) (hord : r • P = 0) (hP : P ≠ 0)
    (x1 x2 y z1 z2 u : ZMod r) (hz1 : z1 ≠ x1 * y) :
    trapdoorTest P x1 x2 u (ecMul y P) (ecMul z1 P) (ecMul z2 P) ↔
    u = (z2 - x2 * y) * (z1 - x1 * y)⁻¹ := by
  rw [trapdoor_test_iff_scalar P hord hP]
  have hne : z1 - x1 * y ≠ 0 := sub_ne_zero.mpr hz1
  constructor
  · intro h
    calc u = u * (z1 - x1 * y) * (z1 - x1 * y)⁻¹ := by
          rw [mul_assoc, mul_inv_cancel₀ hne, mul_one]
      _ = (z2 - x2 * y) * (z1 - x1 * y)⁻¹ := by rw [h]
  · intro h
    rw [h, mul_assoc, inv_mul_cancel₀ hne, mul_one]

/-- **Zero False Positives When `z1 = x1 * y` and `z2 ≠ x2 * y`**:
    If the first coordinate is right (`z1 = x1 * y`) and the second is wrong (`z2 ≠ x2 * y`),
    the Trapdoor Test rejects for ALL `u : ZMod r` (zero bad trapdoors!). -/
theorem trapdoor_test_false_positive_zero_when_z1_right (P : G) (hord : r • P = 0) (hP : P ≠ 0)
    (x1 x2 y z1 z2 u : ZMod r) (hz1 : z1 = x1 * y) (hz2 : z2 ≠ x2 * y) :
    ¬ trapdoorTest P x1 x2 u (ecMul y P) (ecMul z1 P) (ecMul z2 P) := by
  rw [trapdoor_test_iff_scalar P hord hP, hz1, sub_self, mul_zero]
  exact Ne.symm (sub_ne_zero.mpr hz2)

/-- **Exact Cardinality `≤ 1` of False-Positive Trapdoors**:
    For ANY false tuple `¬ isTwinDH P x1 x2 y ([z1]P) ([z2]P)`, at most `1` trapdoor `u ∈ ZMod r`
    makes `trapdoorTest` falsely accept! -/
theorem trapdoor_test_exact_card_le_one (P : G) (hord : r • P = 0) (hP : P ≠ 0)
    (x1 x2 y z1 z2 : ZMod r)
    (hfalse : ¬ isTwinDH P x1 x2 y (ecMul z1 P) (ecMul z2 P)) :
    (Finset.univ.filter (fun u : ZMod r =>
      trapdoorTest P x1 x2 u (ecMul y P) (ecMul z1 P) (ecMul z2 P))).card ≤ 1 := by
  by_cases hz1 : z1 = x1 * y
  · have hz2 : z2 ≠ x2 * y := by
      intro h2
      apply hfalse
      exact ⟨by rw [hz1], by rw [h2]⟩
    have hempty :
        Finset.univ.filter (fun u : ZMod r =>
          trapdoorTest P x1 x2 u (ecMul y P) (ecMul z1 P) (ecMul z2 P)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro u _
      exact trapdoor_test_false_positive_zero_when_z1_right P hord hP x1 x2 y z1 z2 u hz1 hz2
    rw [hempty, Finset.card_empty]
    exact Nat.zero_le 1
  · let u0 : ZMod r := (z2 - x2 * y) * (z1 - x1 * y)⁻¹
    have hsub :
        Finset.univ.filter (fun u : ZMod r =>
          trapdoorTest P x1 x2 u (ecMul y P) (ecMul z1 P) (ecMul z2 P)) ⊆ {u0} := by
      rw [Finset.subset_iff]
      intro u hu
      rcases Finset.mem_filter.mp hu with ⟨_, ht⟩
      rw [Finset.mem_singleton]
      exact (trapdoor_test_false_positive_unique P hord hP x1 x2 y z1 z2 u hz1).mp ht
    exact (Finset.card_le_card hsub).trans (by simp)

/-- **Cash-Kiltz-Shoup Trapdoor Test Error Bound (`≤ 1/r` in `ℚ`)**:
    For ANY false tuple `¬ isTwinDH`, the probability over uniform `u ∈ ZMod r` that the
    Trapdoor Test falsely accepts is `≤ 1 / r`! -/
theorem trapdoor_test_error_le_inv_r (P : G) (hord : r • P = 0) (hP : P ≠ 0)
    (x1 x2 y z1 z2 : ZMod r)
    (hfalse : ¬ isTwinDH P x1 x2 y (ecMul z1 P) (ecMul z2 P)) :
    ((Finset.univ.filter (fun u : ZMod r =>
      trapdoorTest P x1 x2 u (ecMul y P) (ecMul z1 P) (ecMul z2 P))).card : ℚ) / (r : ℚ) ≤
    1 / (r : ℚ) := by
  have hr_pos : (0 : ℚ) < (r : ℚ) := Nat.cast_pos.mpr (Fact.out : r.Prime).pos
  have hcard :
      ((Finset.univ.filter (fun u : ZMod r =>
        trapdoorTest P x1 x2 u (ecMul y P) (ecMul z1 P) (ecMul z2 P))).card : ℚ) ≤ 1 := by
    exact_mod_cast trapdoor_test_exact_card_le_one P hord hP x1 x2 y z1 z2 hfalse
  exact div_le_div_of_nonneg_right hcard (le_of_lt hr_pos)

end TrapdoorTest

-- ============================================================================
-- Section 3: Exact Finite q-Query Strong Twin-DH <-> CDH Reduction (<= q/r)
-- ============================================================================

section StrongTwinDHToCDH

variable {r : ℕ} [Fact r.Prime]
variable {G : Type*} [AddCommGroup G]

/-- An oracle query to the Twin-DDH decision oracle, given by discrete-log scalars `(y, z1, z2)`. -/
structure TwinDDHQuery (r : ℕ) where
  y : ZMod r
  z1 : ZMod r
  z2 : ZMod r

/-- Disagreement event on query `q`: the Trapdoor Test oracle (with slope `u`) returns a
    different boolean answer than the real Twin-DDH predicate `isTwinDH`. -/
def oracleDisagrees (P : G) (x1 x2 u : ZMod r) (q : TwinDDHQuery r) : Prop :=
  ¬ (trapdoorTest P x1 x2 u (ecMul q.y P) (ecMul q.z1 P) (ecMul q.z2 P) ↔
     isTwinDH P x1 x2 q.y (ecMul q.z1 P) (ecMul q.z2 P))

/-- **Single-Query Disagreement Bound (`≤ 1` Bad Trapdoor for ANY Query)**:
    Whether query `q` is a genuine Twin-DH tuple (0 bad trapdoors) or a false tuple
    (`≤ 1` bad trapdoor), the simulated Trapdoor Oracle disagrees with the real Twin-DDH
    oracle on at most `1` value of `u ∈ ZMod r`! -/
theorem single_query_mismatch_card_le_one (P : G) (hord : r • P = 0) (hP : P ≠ 0)
    (x1 x2 : ZMod r) (q : TwinDDHQuery r) :
    (Finset.univ.filter (fun u : ZMod r => oracleDisagrees P x1 x2 u q)).card ≤ 1 := by
  by_cases ht : isTwinDH P x1 x2 q.y (ecMul q.z1 P) (ecMul q.z2 P)
  · have hempty :
        Finset.univ.filter (fun u : ZMod r => oracleDisagrees P x1 x2 u q) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro u _
      unfold oracleDisagrees
      push Not
      exact ⟨fun _ => ht, fun _ => trapdoor_test_completeness P hord x1 x2 q.y u _ _ ht⟩
    rw [hempty, Finset.card_empty]
    exact Nat.zero_le 1
  · have hsub :
        Finset.univ.filter (fun u : ZMod r => oracleDisagrees P x1 x2 u q) ⊆
        Finset.univ.filter (fun u : ZMod r =>
          trapdoorTest P x1 x2 u (ecMul q.y P) (ecMul q.z1 P) (ecMul q.z2 P)) := by
      rw [Finset.subset_iff]
      intro u hu
      rcases Finset.mem_filter.mp hu with ⟨_, hdis⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      by_contra hnt
      apply hdis
      exact ⟨fun h => absurd h hnt, fun h => absurd h ht⟩
    exact (Finset.card_le_card hsub).trans
      (trapdoor_test_exact_card_le_one P hord hP x1 x2 q.y q.z1 q.z2 ht)

/-- **Exact Finite `q`-Query Union Bound (`≤ q` Bad Trapdoors)**:
    Across ANY `q` queries `queries : Fin q → TwinDDHQuery r`, the number of trapdoors `u ∈ ZMod r`
    on which the Trapdoor Oracle EVER disagrees with the Real Twin-DDH Oracle is `≤ q`! -/
theorem q_query_simulation_error_card_le_q {q : ℕ} (P : G) (hord : r • P = 0) (hP : P ≠ 0)
    (x1 x2 : ZMod r) (queries : Fin q → TwinDDHQuery r) :
    (Finset.univ.filter (fun u : ZMod r => ∃ i : Fin q, oracleDisagrees P x1 x2 u (queries i))).card ≤ q := by
  have hsub :
      Finset.univ.filter (fun u : ZMod r => ∃ i : Fin q, oracleDisagrees P x1 x2 u (queries i)) ⊆
      (Finset.univ : Finset (Fin q)).biUnion
        (fun i => Finset.univ.filter (fun u : ZMod r => oracleDisagrees P x1 x2 u (queries i))) := by
    rw [Finset.subset_iff]
    intro u hu
    rcases Finset.mem_filter.mp hu with ⟨_, i, hi⟩
    exact Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hi⟩⟩
  calc (Finset.univ.filter (fun u : ZMod r => ∃ i : Fin q, oracleDisagrees P x1 x2 u (queries i))).card
      ≤ ((Finset.univ : Finset (Fin q)).biUnion
          (fun i => Finset.univ.filter (fun u : ZMod r => oracleDisagrees P x1 x2 u (queries i)))).card :=
        Finset.card_le_card hsub
    _ ≤ ∑ i : Fin q, (Finset.univ.filter (fun u : ZMod r => oracleDisagrees P x1 x2 u (queries i))).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ _i : Fin q, 1 := Finset.sum_le_sum (fun i _ => single_query_mismatch_card_le_one P hord hP x1 x2 (queries i))
    _ = q := by simp

/-- **Exact Rational `q`-Query Oracle-Simulation Failure Bound (`≤ q / r` in `ℚ`)**:
    `Pr_{u ← ZMod r}[∃ i < q, TrapdoorOracle(u, query_i) ≠ RealTwinDDH(query_i)] ≤ q / r`. -/
theorem strong_twin_dh_to_cdh_simulation_bound {q : ℕ} (P : G) (hord : r • P = 0) (hP : P ≠ 0)
    (x1 x2 : ZMod r) (queries : Fin q → TwinDDHQuery r) :
    ((Finset.univ.filter (fun u : ZMod r =>
      ∃ i : Fin q, oracleDisagrees P x1 x2 u (queries i))).card : ℚ) / (r : ℚ) ≤
    (q : ℚ) / (r : ℚ) := by
  have hr_pos : (0 : ℚ) < (r : ℚ) := Nat.cast_pos.mpr (Fact.out : r.Prime).pos
  have hcard :
      ((Finset.univ.filter (fun u : ZMod r =>
        ∃ i : Fin q, oracleDisagrees P x1 x2 u (queries i))).card : ℚ) ≤ (q : ℚ) := by
    exact_mod_cast q_query_simulation_error_card_le_q P hord hP x1 x2 queries
  exact div_le_div_of_nonneg_right hcard (le_of_lt hr_pos)

/-- **Constructive CDH Extraction from Any Twin-DH Solution**:
    Given CDH instance `(X1 = [x1]P, Y = [y]P)`, setting `X2 = [u]X1 + [s]P` (`x2 = u*x1 + s`),
    any valid Twin-DH output `(Z1, Z2)` directly yields exact CDH solution `Z1 = [x1 * y]P`
    and satisfies the trapdoor identity `Z2 - [s]Y = [u]Z1`. -/
theorem cdh_extraction_from_twin_dh (P : G) (hord : r • P = 0)
    (x1 y u s : ZMod r) (Z1 Z2 : G)
    (htwin : isTwinDH P x1 (u * x1 + s) y Z1 Z2) :
    Z1 = ecMul (x1 * y) P ∧ Z2 - ecMul s (ecMul y P) = ecMul u Z1 := by
  rcases htwin with ⟨hZ1, hZ2⟩
  refine ⟨hZ1, ?_⟩
  rw [hZ1, hZ2, ← ecMul_mul P hord s y, ← ecMul_sub P hord, ← ecMul_mul P hord u (x1 * y)]
  congr 1
  ring

/-- **Exact Finite Strong Twin-DH <-> CDH Advantage Reduction Bound**:
    For any real-world event `realWins : ZMod r → Prop` and simulated-world event
    `simWins : ZMod r → Prop` that agree whenever all `q` oracle queries agree
    (i.e. whenever `¬ ∃ i, oracleDisagrees`), we have in `ℚ`:
    `Pr[realWins] - Pr[simWins] ≤ q / r`, equivalently `Pr[simWins] ≥ Pr[realWins] - q / r`! -/
theorem strong_twin_dh_to_cdh_advantage_bound {q : ℕ} (P : G) (hord : r • P = 0) (hP : P ≠ 0)
    (x1 x2 : ZMod r) (queries : Fin q → TwinDDHQuery r)
    (realWins simWins : ZMod r → Prop)
    (hagree : ∀ u : ZMod r, (¬ ∃ i : Fin q, oracleDisagrees P x1 x2 u (queries i)) →
      (realWins u ↔ simWins u)) :
    ((Finset.univ.filter (fun u : ZMod r => realWins u)).card : ℚ) / (r : ℚ) -
    ((Finset.univ.filter (fun u : ZMod r => simWins u)).card : ℚ) / (r : ℚ) ≤
    (q : ℚ) / (r : ℚ) := by
  have hr_pos : (0 : ℚ) < (r : ℚ) := Nat.cast_pos.mpr (Fact.out : r.Prime).pos
  let Sreal := Finset.univ.filter (fun u : ZMod r => realWins u)
  let Ssim := Finset.univ.filter (fun u : ZMod r => simWins u)
  let Sbad := Finset.univ.filter (fun u : ZMod r => ∃ i : Fin q, oracleDisagrees P x1 x2 u (queries i))
  have hsub : Sreal ⊆ Ssim ∪ Sbad := by
    rw [Finset.subset_iff]
    intro u hu
    rcases Finset.mem_filter.mp hu with ⟨_, hrw⟩
    by_cases hb : ∃ i : Fin q, oracleDisagrees P x1 x2 u (queries i)
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ u, hb⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ u, (hagree u hb).mp hrw⟩)
  have hnat : Sreal.card ≤ Ssim.card + Sbad.card :=
    (Finset.card_le_card hsub).trans (Finset.card_union_le Ssim Sbad)
  have hbad : Sbad.card ≤ q := q_query_simulation_error_card_le_q P hord hP x1 x2 queries
  have hq : (Sreal.card : ℚ) - (Ssim.card : ℚ) ≤ (q : ℚ) := by
    have h1 : (Sreal.card : ℚ) ≤ (Ssim.card : ℚ) + (Sbad.card : ℚ) := by exact_mod_cast hnat
    have h2 : (Sbad.card : ℚ) ≤ (q : ℚ) := by exact_mod_cast hbad
    linarith
  rw [← sub_div]
  exact div_le_div_of_nonneg_right hq (le_of_lt hr_pos)

end StrongTwinDHToCDH

-- ============================================================================
-- Section 4: Hashed Twin-ElGamal KEM & Random Self-Reducibility
-- ============================================================================

section TwinElGamalKEM

variable {r : ℕ} [Fact r.Prime]
variable {G : Type*} [AddCommGroup G]

/-- Twin-ElGamal public key `(X1, X2) = ([x1]P, [x2]P)`. -/
def twinPK (P : G) (x1 x2 : ZMod r) : G × G := (ecMul x1 P, ecMul x2 P)

/-- Twin-ElGamal KEM encapsulation: ciphertext `C = [y]P` and Twin-DH key input `(Z1, Z2)`. -/
def twinEncaps (P : G) (X1 X2 : G) (y : ZMod r) : G × (G × G) :=
  (ecMul y P, (ecMul y X1, ecMul y X2))

/-- Twin-ElGamal KEM decapsulation recovering `(Z1, Z2) = ([x1]C, [x2]C)`. -/
def twinDecaps (x1 x2 : ZMod r) (C : G) : G × G :=
  (ecMul x1 C, ecMul x2 C)

/-- **Hashed Twin-ElGamal KEM Completeness**:
    Decapsulating `C = [y]P` with `(x1, x2)` recovers the exact Twin-DH key pair
    `([y]X1, [y]X2) = ([x1*y]P, [x2*y]P)`. -/
theorem twin_elgamal_kem_completeness (P : G) (hord : r • P = 0) (x1 x2 y : ZMod r) :
    let pk := twinPK P x1 x2
    let enc := twinEncaps P pk.1 pk.2 y
    twinDecaps x1 x2 enc.1 = enc.2 ∧
    isTwinDH P x1 x2 y enc.2.1 enc.2.2 := by
  dsimp only [twinPK, twinEncaps, twinDecaps, isTwinDH]
  have h1 : ecMul x1 (ecMul y P) = ecMul y (ecMul x1 P) := by
    rw [← ecMul_mul P hord x1 y, ← ecMul_mul P hord y x1, mul_comm]
  have h2 : ecMul x2 (ecMul y P) = ecMul y (ecMul x2 P) := by
    rw [← ecMul_mul P hord x2 y, ← ecMul_mul P hord y x2, mul_comm]
  have h3 : ecMul y (ecMul x1 P) = ecMul (x1 * y) P := by
    rw [← ecMul_mul P hord y x1, mul_comm]
  have h4 : ecMul y (ecMul x2 P) = ecMul (x2 * y) P := by
    rw [← ecMul_mul P hord y x2, mul_comm]
  exact ⟨Prod.ext h1 h2, ⟨h3, h4⟩⟩

/-- **Trapdoor Decapsulation Consistency**:
    Every honestly encapsulated ciphertext `(C, Z1, Z2)` passes the trapdoor verification test
    `Z2 = [u]Z1 + [s]C` for every valid trapdoor reparameterization `(u, s = x2 - u*x1)`. -/
theorem twin_elgamal_trapdoor_decaps_completeness (P : G) (hord : r • P = 0)
    (x1 x2 y u : ZMod r) :
    let pk := twinPK P x1 x2
    let enc := twinEncaps P pk.1 pk.2 y
    trapdoorTest P x1 x2 u enc.1 enc.2.1 enc.2.2 := by
  have htwin := (twin_elgamal_kem_completeness P hord x1 x2 y).2
  exact trapdoor_test_completeness P hord x1 x2 y u _ _ htwin

/-- **Exact Zero-TVD ROM Message Hiding for Hashed Twin-ElGamal KEM**:
    Masking any message `M : ZMod r` with a uniform ROM-derived key `k ∈ ZMod r`
    produces exact zero-TVD indistinguishability (`TVD = 0` in `ℚ`) between any two messages `M0, M1`. -/
theorem twin_elgamal_kem_zero_tvd_rom_hiding (M0 M1 : ZMod r) (D : ZMod r → Bool) :
    |(((Finset.univ.filter (fun k : ZMod r => D (M0 + k) = true)).card : ℚ) / (r : ℚ)) -
     (((Finset.univ.filter (fun k : ZMod r => D (M1 + k) = true)).card : ℚ) / (r : ℚ))| = 0 := by
  have hcard :
      (Finset.univ.filter (fun k : ZMod r => D (M0 + k) = true)).card =
      (Finset.univ.filter (fun k : ZMod r => D (M1 + k) = true)).card := by
    refine Finset.card_bij (fun k _ => k + (M0 - M1)) ?_ ?_ ?_
    · intro k hk
      rcases Finset.mem_filter.mp hk with ⟨_, hDk⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have harg : M1 + (k + (M0 - M1)) = M0 + k := by ring
      rw [harg]
      exact hDk
    · intro a _ b _ hab
      exact add_right_cancel hab
    · intro k' hk'
      rcases Finset.mem_filter.mp hk' with ⟨_, hDk'⟩
      refine ⟨k' - (M0 - M1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, by ring⟩
      have harg : M0 + (k' - (M0 - M1)) = M1 + k' := by ring
      rw [harg]
      exact hDk'
  rw [hcard, sub_self, abs_zero]

/-- **Cash-Kiltz-Shoup Twin-DH Random Self-Reducibility**:
    Re-randomizing `(X1, X2, Y) ↦ ([a1]X1 + [b1]P, [a2]X2 + [b2]P, [c]Y + [d]P)` with
    nonzero multipliers `a1, a2, c ≠ 0` preserves Twin-DH and allows exact algebraic
    recovery of the original Twin-DH solution `(Z1, Z2) = ([x1*y]P, [x2*y]P)` from any
    re-randomized solution `(Z1', Z2')`! -/
theorem twin_dh_random_self_reducibility (P : G) (hord : r • P = 0)
    (x1 x2 y a1 b1 a2 b2 c d : ZMod r)
    (ha1 : a1 ≠ 0) (ha2 : a2 ≠ 0) (hc : c ≠ 0)
    (Z1' Z2' : G)
    (htwin' : isTwinDH P (a1 * x1 + b1) (a2 * x2 + b2) (c * y + d) Z1' Z2') :
    let X1 := ecMul x1 P
    let X2 := ecMul x2 P
    let Y := ecMul y P
    let Z1 := ecMul (a1 * c)⁻¹ (Z1' - ecMul (a1 * d) X1 - ecMul (b1 * c) Y - ecMul (b1 * d) P)
    let Z2 := ecMul (a2 * c)⁻¹ (Z2' - ecMul (a2 * d) X2 - ecMul (b2 * c) Y - ecMul (b2 * d) P)
    isTwinDH P x1 x2 y Z1 Z2 := by
  rcases htwin' with ⟨hZ1', hZ2'⟩
  dsimp only [isTwinDH]
  have ha1c : a1 * c ≠ 0 := mul_ne_zero ha1 hc
  have ha2c : a2 * c ≠ 0 := mul_ne_zero ha2 hc
  constructor
  · rw [hZ1', ← ecMul_mul P hord (a1 * d) x1, ← ecMul_mul P hord (b1 * c) y,
        ← ecMul_sub P hord, ← ecMul_sub P hord, ← ecMul_sub P hord, ← ecMul_mul P hord]
    congr 1
    have hnum : (a1 * x1 + b1) * (c * y + d) - a1 * d * x1 - b1 * c * y - b1 * d =
        (a1 * c) * (x1 * y) := by ring
    rw [hnum, ← mul_assoc, inv_mul_cancel₀ ha1c, one_mul]
  · rw [hZ2', ← ecMul_mul P hord (a2 * d) x2, ← ecMul_mul P hord (b2 * c) y,
        ← ecMul_sub P hord, ← ecMul_sub P hord, ← ecMul_sub P hord, ← ecMul_mul P hord]
    congr 1
    have hnum : (a2 * x2 + b2) * (c * y + d) - a2 * d * x2 - b2 * c * y - b2 * d =
        (a2 * c) * (x2 * y) := by ring
    rw [hnum, ← mul_assoc, inv_mul_cancel₀ ha2c, one_mul]

end TwinElGamalKEM

end TwinDiffieHellman
