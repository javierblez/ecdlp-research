import Mathlib

/-!
# T-7695 (R979): Input-Contract & Auxiliary-Relation Scope Barrier for General ECDLP

Standalone Lean 4 + Mathlib formalization supporting the T-7695 dichotomy report:
1. `affine_span_hits_sq_card_le_two`: Over `ZMod r` (`r` prime), for any fixed affine coefficients
   `c0, c1`, the quadratic equation `a^2 = c1 * a + c0` has at most 2 solutions `a : ZMod r`, so
   no fixed affine combination `c0 • P + c1 • ([a]P)` can synthesize `[a^2]P` on more than `2 / r`
   of secret scalars (and always misses at least `r - 2` scalars when `r > 2`).
2. `scdh_cdh_polarization`: In any `ZMod r`-module (prime `r > 2`), a squaring oracle
   `a • P ↦ a^2 • P` algebraically determines the Diffie-Hellman product `(a * b) • P` via exact
   polarization `((a + b)^2 - a^2 - b^2) • P = (2 * a * b) • P` and multiplication by `(2 : ZMod r)⁻¹`.
3. `cheon_d2_collision_iff`: Exact Cheon `d = 2` collision soundness `(a - j)^2 = (i * u)^2 ↔
   a = j + i * u ∨ a = j - i * u` in `ZMod r`.
4. `linear_relation_extracts_secret`: Any non-trivial linear relation `d1 * a + d2 = 0` (`d1 ≠ 0`)
   in `ZMod r` uniquely determines `a = -(d2 * d1⁻¹)`.
5. `ggm_deg2_collision_budget`: Elementary combinatorial bound linking generic-group query count
   `q` to the degree-2/collision failure budget `q * (q - 1) / 2 + 2 * q < r`.
-/

namespace ECDLP.R979.Scope

open Polynomial

/-- Helper: in any integral domain, the quadratic `X^2 - C c1 * X - C c0` is nonzero and has
at most 2 roots. -/
theorem quad_poly_ne_zero {F : Type*} [Field F] (c0 c1 : F) :
    (X ^ 2 - C c1 * X - C c0 : Polynomial F) ≠ 0 := by
  intro h
  have h2 := congrArg (fun p : Polynomial F => p.coeff 2) h
  simp [coeff_X_pow] at h2

theorem quad_poly_natDegree_le_two {F : Type*} [Field F] (c0 c1 : F) :
    (X ^ 2 - C c1 * X - C c0 : Polynomial F).natDegree ≤ 2 := by
  have hcx : (C c1 * X : Polynomial F).natDegree ≤ 1 := by
    calc (C c1 * X : Polynomial F).natDegree
        ≤ (C c1 : Polynomial F).natDegree + (X : Polynomial F).natDegree := natDegree_mul_le
      _ ≤ 0 + 1 := by simp
  have h1 : (X ^ 2 - C c1 * X : Polynomial F).natDegree ≤ 2 :=
    le_trans (natDegree_sub_le _ _) (max_le (by simp) (by omega))
  exact le_trans (natDegree_sub_le _ _) (max_le h1 (by simp))

/-- **Affine-span quadratic barrier**: for prime `r` and any fixed affine linear combination
`c0 + c1 * a`, at most 2 values of `a : ZMod r` satisfy `a^2 = c1 * a + c0`. -/
theorem affine_span_hits_sq_card_le_two (r : ℕ) [Fact (Nat.Prime r)] (c0 c1 : ZMod r) :
    (Finset.univ.filter (fun a : ZMod r => a ^ 2 = c1 * a + c0)).card ≤ 2 := by
  let p : Polynomial (ZMod r) := X ^ 2 - C c1 * X - C c0
  have hp_ne : p ≠ 0 := quad_poly_ne_zero c0 c1
  have hp_deg : p.natDegree ≤ 2 := quad_poly_natDegree_le_two c0 c1
  have hsub :
      Finset.univ.filter (fun a : ZMod r => a ^ 2 = c1 * a + c0) ⊆ p.roots.toFinset := by
    intro a ha
    rw [Finset.mem_filter] at ha
    rw [Multiset.mem_toFinset, mem_roots hp_ne, IsRoot]
    simp only [p, eval_sub, eval_pow, eval_X, eval_mul, eval_C]
    rw [ha.2]
    ring
  calc
    (Finset.univ.filter (fun a : ZMod r => a ^ 2 = c1 * a + c0)).card
        ≤ p.roots.toFinset.card := Finset.card_le_card hsub
    _ ≤ p.roots.card := Multiset.toFinset_card_le p.roots
    _ ≤ p.natDegree := Polynomial.card_roots' p
    _ ≤ 2 := hp_deg

/-- Corollary: whenever `r > 2`, every fixed affine combination misses at least `r - 2 ≥ 1`
secret scalars `a : ZMod r`, so no affine linear formula in `(P, [a]P)` synthesizes `[a^2]P`. -/
theorem affine_span_misses_sq_exists (r : ℕ) [Fact (Nat.Prime r)] (hr : 2 < r)
    (c0 c1 : ZMod r) :
    ∃ a : ZMod r, a ^ 2 ≠ c1 * a + c0 := by
  by_contra h
  push Not at h
  have hall : (Finset.univ.filter (fun a : ZMod r => a ^ 2 = c1 * a + c0)) = Finset.univ := by
    ext a
    simp [h a]
  have hle := affine_span_hits_sq_card_le_two r c0 c1
  rw [hall, Finset.card_univ, ZMod.card] at hle
  omega

/-- Exponent uniqueness in a prime-order `ZMod r`-module: if `P ≠ 0` and `c • P = c' • P`,
then `c = c'` in `ZMod r`. -/
theorem scalar_eq_of_smul_eq {r : ℕ} [Fact (Nat.Prime r)] {G : Type*} [AddCommGroup G]
    [Module (ZMod r) G] {P : G} (hP : P ≠ 0) {c c' : ZMod r}
    (heq : c • P = c' • P) : c = c' := by
  by_contra hne
  have hsub : (c - c') • P = 0 := by rw [sub_smul, heq, sub_self]
  have hnz : c - c' ≠ 0 := sub_ne_zero.mpr hne
  have h1 : P = 0 := by
    calc
      P = (1 : ZMod r) • P := (one_smul (ZMod r) P).symm
      _ = ((c - c')⁻¹ * (c - c')) • P := by rw [inv_mul_cancel₀ hnz]
      _ = (c - c')⁻¹ • ((c - c') • P) := mul_smul _ _ _
      _ = (c - c')⁻¹ • 0 := by rw [hsub]
      _ = 0 := smul_zero _
  exact hP h1

/-- **Group-level affine-span barrier**: for any nonzero base point `P` in a prime-order
`ZMod r`-module, any fixed affine combination `c0 • P + c1 • (a • P)` matches `(a^2) • P` for
at most 2 scalars `a : ZMod r`. -/
theorem group_affine_hits_sq_card_le_two {r : ℕ} [Fact (Nat.Prime r)] {G : Type*}
    [AddCommGroup G] [DecidableEq G] [Module (ZMod r) G] {P : G} (hP : P ≠ 0) (c0 c1 : ZMod r) :
    (Finset.univ.filter (fun a : ZMod r => (a ^ 2) • P = c0 • P + c1 • (a • P))).card ≤ 2 := by
  have heq :
      Finset.univ.filter (fun a : ZMod r => (a ^ 2) • P = c0 • P + c1 • (a • P)) =
      Finset.univ.filter (fun a : ZMod r => a ^ 2 = c1 * a + c0) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h
      apply scalar_eq_of_smul_eq hP
      rw [h, add_smul, mul_smul, add_comm]
    · intro h
      rw [h, add_smul, mul_smul, add_comm]
  rw [heq]
  exact affine_span_hits_sq_card_le_two r c0 c1

/-- **SCDH ↔ CDH exact algebraic polarization**: in any prime-order `ZMod r`-module with `r > 2`
(so `2 ≠ 0` in `ZMod r`), the square-DH points `(a^2)•P`, `(b^2)•P`, `((a+b)^2)•P` recover the
exact CDH point `(a*b)•P` via `(2 : ZMod r)⁻¹ • (((a+b)^2)•P - (a^2)•P - (b^2)•P)`. -/
theorem scdh_to_cdh_polarization {r : ℕ} [Fact (Nat.Prime r)] (hr : 2 < r) {G : Type*}
    [AddCommGroup G] [Module (ZMod r) G] (P : G) (a b : ZMod r) :
    ((2 : ZMod r)⁻¹) • (((a + b) ^ 2) • P - (a ^ 2) • P - (b ^ 2) • P) = (a * b) • P := by
  have h2ne : (2 : ZMod r) ≠ 0 := by
    intro h2
    have hdvd : r ∣ 2 := (ZMod.natCast_eq_zero_iff 2 r).mp (by simpa using h2)
    have hle : r ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    omega
  have hpol : ((a + b) ^ 2) • P - (a ^ 2) • P - (b ^ 2) • P = (2 * (a * b)) • P := by
    rw [← sub_smul, ← sub_smul]
    congr 1
    ring
  rw [hpol, ← mul_smul, ← mul_assoc, inv_mul_cancel₀ h2ne, one_mul]

/-- Reverse direction (CDH → SCDH): instantiating a CDH oracle at `(A, A)` immediately yields
the SCDH point `(a^2) • P`. -/
theorem cdh_to_scdh_trivial {r : ℕ} [Fact (Nat.Prime r)] {G : Type*}
    [AddCommGroup G] [Module (ZMod r) G] (P : G) (a : ZMod r) :
    (a * a) • P = (a ^ 2) • P := by
  rw [sq]

/-- **Cheon `d = 2` collision soundness**: in `ZMod r` (`r` prime), `(a - j)^2 = (i * u)^2`
holds if and only if `a = j + i * u` or `a = j - i * u`. -/
theorem cheon_d2_collision_iff {r : ℕ} [Fact (Nat.Prime r)] (a j i u : ZMod r) :
    (a - j) ^ 2 = (i * u) ^ 2 ↔ a = j + i * u ∨ a = j - i * u := by
  constructor
  · intro h
    have hmul : (a - j - i * u) * (a - j + i * u) = 0 := by
      calc
        (a - j - i * u) * (a - j + i * u) = (a - j) ^ 2 - (i * u) ^ 2 := by ring
        _ = 0 := sub_eq_zero.mpr h
    rcases mul_eq_zero.mp hmul with h1 | h2
    · left; exact eq_of_sub_eq_zero (by linear_combination h1)
    · right; exact eq_of_sub_eq_zero (by linear_combination h2)
  · rintro (rfl | rfl) <;> ring

/-- **Linear-relation secret extraction**: any non-trivial auxiliary linear relation
`d1 * a + d2 = 0` (`d1 ≠ 0`) in `ZMod r` uniquely determines `a = -(d2 * d1⁻¹)`. -/
theorem linear_relation_extracts_secret {r : ℕ} [Fact (Nat.Prime r)]
    {d1 d2 a : ZMod r} (hd1 : d1 ≠ 0) (hrel : d1 * a + d2 = 0) :
    a = -(d2 * d1⁻¹) := by
  have h1 : d1 * a = -d2 := eq_neg_of_add_eq_zero_left hrel
  calc
    a = d1⁻¹ * (d1 * a) := by rw [← mul_assoc, inv_mul_cancel₀ hd1, one_mul]
    _ = d1⁻¹ * (-d2) := by rw [h1]
    _ = -(d2 * d1⁻¹) := by ring

/-- **GGM degree-2 query-budget bound**: if `q` generic-group queries satisfy `q^2 + 3*q < 2*r`,
then the combined pairwise-collision and quadratic-match numerator `q*(q-1)/2 + 2*q` is strictly
smaller than `r`, matching the `Ω(√r)` generic-group lower-bound scaling. -/
theorem ggm_deg2_query_budget (q r : ℕ) (h : q ^ 2 + 3 * q < 2 * r) :
    q * (q - 1) / 2 + 2 * q < r := by
  have hsum : q * (q - 1) + 4 * q < 2 * r := by
    cases q with
    | zero => simp at h ⊢; omega
    | succ k =>
      have hk : (k + 1) * k + 4 * (k + 1) = (k + 1) ^ 2 + 3 * (k + 1) := by ring
      simpa [Nat.succ_sub_one, hk] using h
  omega

/-- Packaged T-7695 scope barrier theorem combining the affine-span barrier, SCDH↔CDH
polarization equivalence, Cheon `d = 2` collision soundness, and linear-relation extraction. -/
theorem main (r : ℕ) [Fact (Nat.Prime r)] (hr : 2 < r) {G : Type*} [AddCommGroup G]
    [DecidableEq G] [Module (ZMod r) G] {P : G} (hP : P ≠ 0) :
    (∀ c0 c1 : ZMod r,
      (Finset.univ.filter (fun a : ZMod r => (a ^ 2) • P = c0 • P + c1 • (a • P))).card ≤ 2) ∧
    (∀ a b : ZMod r,
      ((2 : ZMod r)⁻¹) • (((a + b) ^ 2) • P - (a ^ 2) • P - (b ^ 2) • P) = (a * b) • P) ∧
    (∀ a j i u : ZMod r,
      (a - j) ^ 2 = (i * u) ^ 2 ↔ a = j + i * u ∨ a = j - i * u) ∧
    (∀ d1 d2 a : ZMod r, d1 ≠ 0 → d1 * a + d2 = 0 → a = -(d2 * d1⁻¹)) := by
  refine ⟨fun c0 c1 => group_affine_hits_sq_card_le_two hP c0 c1,
          fun a b => scdh_to_cdh_polarization hr P a b,
          fun a j i u => cheon_d2_collision_iff a j i u,
          fun d1 d2 a hd1 hrel => linear_relation_extracts_secret hd1 hrel⟩

end ECDLP.R979.Scope
