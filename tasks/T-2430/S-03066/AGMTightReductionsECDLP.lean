import Mathlib

/-!
# T-2430: Algebraic Group Model (AGM) Tight ECDLP Reductions, Pedersen Commitments,
and Exact Sigma-Protocol HVZK Bijections over Prime-Order Fields `ZMod r`

All theorems are proved cleanly over `ZMod r` for a prime `r` (`[Fact (Nat.Prime r)]`),
with core algebraic lemmas stated over arbitrary fields `K` and instantiated at `ZMod r`.
Strictly standard core axioms only (`propext`, `Classical.choice`, `Quot.sound`).

Sections:
1. Polynomial root cardinality bound over finite fields (`ZMod r`)
2. AGM tight CDH -> ECDLP reduction (full linear AGM output `Z = [a]P + [b]X + [c]Y`
   and scalar specialization, degree <= 2, nonzero for `r1 != 0`, <= 2 roots containing `x`)
3. AGM tight t-SDH -> t-DLOG reduction (`Q(X) = (X + C c) * R(X) - 1`, degree <= t + 1,
   unconditionally nonzero, <= t + 1 roots containing `x`, plus explicit AGM vector sum)
4. AGM tight single-run non-rewinding Schnorr extraction (`x = (s - gamma0) / (gamma1 + e)`,
   exact singleton bad challenge `{-gamma1}`, exact `1/r` probability, `Pr[extract] >= Pr[accept] - 1/r`)
5. Pedersen commitments: full `Function.Bijective` hiding, explicit `Equiv`, exact fiber card = 1,
   zero statistical distance between any two messages, and exact binding -> ECDLP extraction
6. Chaum-Pedersen DDH Sigma-protocol: completeness, 2-transcript special soundness, exact
   accepting-challenge cardinality `= 1` (hence `<= 1` and soundness error `<= 1/r`) on every
   non-DDH tuple `(x, y, z)` with `z != x * y`
7. Exact zero-statistical-distance HVZK bijections and full transcript distribution equalities
   for Schnorr `(a, e, s)`, Chaum-Pedersen `(a, b, e, s)`, and 2-component Okamoto `(a, e, s1, s2)`
   plus Okamoto witness indistinguishability
-/

open Polynomial Finset

namespace AGMTightECDLP

/-! ## 1. Finite-Field Polynomial Root Cardinality Bound -/

section RootBound

variable {K : Type*} [Field K] [DecidableEq K]

/-- Every nonzero polynomial of degree at most `d` over a field has at most `d` roots. -/
theorem roots_toFinset_card_le (p : K[X]) (_hp : p ≠ 0) (d : ℕ) (hd : p.natDegree ≤ d) :
    p.roots.toFinset.card ≤ d :=
  calc p.roots.toFinset.card ≤ p.roots.card := Multiset.toFinset_card_le _
    _ ≤ p.natDegree := Polynomial.card_roots' p
    _ ≤ d := hd

/-- The filtered finset of evaluations vanishing on `p` has cardinality at most `d`. -/
theorem card_eval_zero_le [Fintype K] (p : K[X]) (hp : p ≠ 0) (d : ℕ) (hd : p.natDegree ≤ d) :
    (Finset.univ.filter (fun x : K => p.eval x = 0)).card ≤ d := by
  classical
  have hsub : Finset.univ.filter (fun x : K => p.eval x = 0) ⊆ p.roots.toFinset := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hp]
    exact hx
  exact le_trans (Finset.card_le_card hsub) (roots_toFinset_card_le p hp d hd)

end RootBound

/-! ## 2. AGM Tight CDH -> ECDLP Reduction -/

section AGM_CDH

variable {r : ℕ} [Fact (Nat.Prime r)]

/-- Full AGM CDH quadratic polynomial under single-variable re-randomization
`Y = [r0]P + [r1]X = [r0 + r1 * x]P` and algebraic adversary output
`Z = [a]P + [b]X + [c]Y = [(a + c * r0) + (b + c * r1) * x]P`.
The CDH relation `x * (r0 + r1 * x) = a + b * x + c * (r0 + r1 * x)` holds iff
`agmCDHPoly r0 r1 a b c` vanishes at `x`. -/
noncomputable def agmCDHPoly (r0 r1 a b c : ZMod r) : (ZMod r)[X] :=
  C r1 * X ^ 2 + C (r0 - b - c * r1) * X - C (a + c * r0)

/-- Scalar-output specialization `b = 0, c = 0, a = z`: `C r1 * X^2 + C r0 * X - C z`. -/
noncomputable def cdhPoly (r0 r1 z : ZMod r) : (ZMod r)[X] :=
  agmCDHPoly r0 r1 z 0 0

theorem cdhPoly_eq (r0 r1 z : ZMod r) :
    cdhPoly r0 r1 z = C r1 * X ^ 2 + C r0 * X - C z := by
  simp [cdhPoly, agmCDHPoly]

theorem agmCDHPoly_natDegree_le (r0 r1 a b c : ZMod r) :
    (agmCDHPoly r0 r1 a b c).natDegree ≤ 2 := by
  unfold agmCDHPoly
  have h1 : (C r1 * X ^ 2 : (ZMod r)[X]).natDegree ≤ 2 :=
    calc (C r1 * X ^ 2 : (ZMod r)[X]).natDegree
        ≤ (C r1 : (ZMod r)[X]).natDegree + (X ^ 2 : (ZMod r)[X]).natDegree :=
          Polynomial.natDegree_mul_le
      _ ≤ 0 + 2 := Nat.add_le_add (by rw [Polynomial.natDegree_C]) (Polynomial.natDegree_X_pow_le 2)
      _ = 2 := rfl
  have h2 : (C (r0 - b - c * r1) * X : (ZMod r)[X]).natDegree ≤ 2 :=
    calc (C (r0 - b - c * r1) * X : (ZMod r)[X]).natDegree
        ≤ (C (r0 - b - c * r1) : (ZMod r)[X]).natDegree + (X : (ZMod r)[X]).natDegree :=
          Polynomial.natDegree_mul_le
      _ ≤ 0 + 1 := Nat.add_le_add (by rw [Polynomial.natDegree_C]) Polynomial.natDegree_X_le
      _ ≤ 2 := by omega
  have h3 : (C (a + c * r0) : (ZMod r)[X]).natDegree ≤ 2 := by
    rw [Polynomial.natDegree_C]; omega
  exact le_trans (Polynomial.natDegree_sub_le _ _)
    (max_le (le_trans (Polynomial.natDegree_add_le _ _) (max_le h1 h2)) h3)

theorem agmCDHPoly_coeff_two (r0 r1 a b c : ZMod r) :
    (agmCDHPoly r0 r1 a b c).coeff 2 = r1 := by
  simp [agmCDHPoly, Polynomial.coeff_C_mul]

theorem agmCDHPoly_ne_zero (r0 r1 a b c : ZMod r) (hr1 : r1 ≠ 0) :
    agmCDHPoly r0 r1 a b c ≠ 0 := by
  intro h
  have h0 : (agmCDHPoly r0 r1 a b c).coeff 2 = 0 := by rw [h]; simp
  rw [agmCDHPoly_coeff_two] at h0
  exact hr1 h0

theorem agmCDHPoly_eval_eq_zero_iff (r0 r1 a b c x : ZMod r) :
    (agmCDHPoly r0 r1 a b c).eval x = 0 ↔
      x * (r0 + r1 * x) = a + b * x + c * (r0 + r1 * x) := by
  have hev : (agmCDHPoly r0 r1 a b c).eval x =
      r1 * x ^ 2 + (r0 - b - c * r1) * x - (a + c * r0) := by
    simp [agmCDHPoly]
  rw [hev]
  constructor
  · intro h; linear_combination h
  · intro h; linear_combination h

/-- The set of candidate ECDLP secrets extracted from an algebraic CDH output has
cardinality at most 2 whenever `r1 != 0`. -/
theorem agmCDHPoly_roots_card_le_two (r0 r1 a b c : ZMod r) (hr1 : r1 ≠ 0) :
    (Finset.univ.filter (fun x : ZMod r => (agmCDHPoly r0 r1 a b c).eval x = 0)).card ≤ 2 :=
  card_eval_zero_le (agmCDHPoly r0 r1 a b c) (agmCDHPoly_ne_zero r0 r1 a b c hr1) 2
    (agmCDHPoly_natDegree_le r0 r1 a b c)

/-- Every valid AGM CDH solution yields a root set of size <= 2 containing the true secret `x`. -/
theorem agm_cdh_tight_extraction (r0 r1 a b c x : ZMod r) (hr1 : r1 ≠ 0)
    (hcdh : x * (r0 + r1 * x) = a + b * x + c * (r0 + r1 * x)) :
    x ∈ Finset.univ.filter (fun t : ZMod r => (agmCDHPoly r0 r1 a b c).eval t = 0) ∧
    (Finset.univ.filter (fun t : ZMod r => (agmCDHPoly r0 r1 a b c).eval t = 0)).card ≤ 2 := by
  refine ⟨?_, agmCDHPoly_roots_card_le_two r0 r1 a b c hr1⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact (agmCDHPoly_eval_eq_zero_iff r0 r1 a b c x).mpr hcdh

theorem cdhPoly_tight_extraction (r0 r1 z x : ZMod r) (hr1 : r1 ≠ 0)
    (hcdh : x * (r0 + r1 * x) = z) :
    x ∈ Finset.univ.filter (fun t : ZMod r => (cdhPoly r0 r1 z).eval t = 0) ∧
    (Finset.univ.filter (fun t : ZMod r => (cdhPoly r0 r1 z).eval t = 0)).card ≤ 2 := by
  apply agm_cdh_tight_extraction r0 r1 z 0 0 x hr1
  simpa using hcdh

end AGM_CDH

/-! ## 3. AGM Tight t-SDH -> t-DLOG Reduction -/

section AGM_tSDH

variable {r : ℕ} [Fact (Nat.Prime r)]

/-- The polynomial `Q(X) = (X + C c) * R(X) - 1` associated to a t-SDH response `(c, W)`
with algebraic representation polynomial `R(X)` of degree `<= t`. -/
noncomputable def tsdhPoly (c : ZMod r) (R : (ZMod r)[X]) : (ZMod r)[X] :=
  (X + C c) * R - 1

/-- Algebraic representation polynomial built from a vector of AGM coefficients `a : Fin (t + 1) -> ZMod r`. -/
noncomputable def agmPowerPoly {t : ℕ} (a : Fin (t + 1) → ZMod r) : (ZMod r)[X] :=
  ∑ i : Fin (t + 1), C (a i) * X ^ (i.1)

theorem agmPowerPoly_eval {t : ℕ} (a : Fin (t + 1) → ZMod r) (x : ZMod r) :
    (agmPowerPoly a).eval x = ∑ i : Fin (t + 1), a i * x ^ (i.1) := by
  unfold agmPowerPoly
  change (Polynomial.evalRingHom x) (∑ i : Fin (t + 1), C (a i) * X ^ (i.1)) = _
  rw [map_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  simp

theorem agmPowerPoly_natDegree_le {t : ℕ} (a : Fin (t + 1) → ZMod r) :
    (agmPowerPoly a).natDegree ≤ t := by
  unfold agmPowerPoly
  have hgen : ∀ s : Finset (Fin (t + 1)),
      (∑ i ∈ s, C (a i) * (X : (ZMod r)[X]) ^ (i.1)).natDegree ≤ t := by
    intro s
    classical
    refine Finset.induction_on s ?_ ?_
    · simp
    · intro i s' hi ih
      rw [Finset.sum_insert hi]
      refine le_trans (Polynomial.natDegree_add_le _ _) (max_le ?_ ih)
      calc (C (a i) * (X : (ZMod r)[X]) ^ (i.1)).natDegree
          ≤ (C (a i) : (ZMod r)[X]).natDegree + ((X : (ZMod r)[X]) ^ (i.1)).natDegree :=
            Polynomial.natDegree_mul_le
        _ ≤ 0 + i.1 := Nat.add_le_add (by rw [Polynomial.natDegree_C])
            (Polynomial.natDegree_X_pow_le i.1)
        _ ≤ t := by have := i.2; omega
  exact hgen Finset.univ

theorem tsdhPoly_natDegree_le (c : ZMod r) (R : (ZMod r)[X]) (t : ℕ) (hR : R.natDegree ≤ t) :
    (tsdhPoly c R).natDegree ≤ t + 1 := by
  unfold tsdhPoly
  refine le_trans (Polynomial.natDegree_sub_le _ _) (max_le ?_ (by simp))
  refine le_trans Polynomial.natDegree_mul_le ?_
  have hlin : (X + C c : (ZMod r)[X]).natDegree ≤ 1 :=
    le_trans (Polynomial.natDegree_add_le _ _) (by simp)
  omega

/-- `Q(X) = (X + C c) * R(X) - 1` is unconditionally nonzero, since `Q(-c) = -1 != 0`. -/
theorem tsdhPoly_ne_zero (c : ZMod r) (R : (ZMod r)[X]) : tsdhPoly c R ≠ 0 := by
  intro h
  have hev := congrArg (fun p : (ZMod r)[X] => p.eval (-c)) h
  simp [tsdhPoly] at hev

theorem tsdhPoly_eval_eq_zero_iff (c : ZMod r) (R : (ZMod r)[X]) (x : ZMod r) :
    (tsdhPoly c R).eval x = 0 ↔ (x + c) * R.eval x = 1 := by
  have hev : (tsdhPoly c R).eval x = (x + c) * R.eval x - 1 := by
    simp [tsdhPoly]
  rw [hev, sub_eq_zero]

/-- The candidate secret set for an AGM t-SDH response has cardinality at most `t + 1`. -/
theorem tsdhPoly_roots_card_le (c : ZMod r) (R : (ZMod r)[X]) (t : ℕ) (hR : R.natDegree ≤ t) :
    (Finset.univ.filter (fun x : ZMod r => (tsdhPoly c R).eval x = 0)).card ≤ t + 1 :=
  card_eval_zero_le (tsdhPoly c R) (tsdhPoly_ne_zero c R) (t + 1) (tsdhPoly_natDegree_le c R t hR)

/-- Full AGM t-SDH -> t-DLOG tight extraction theorem from explicit AGM coefficients `a`. -/
theorem agm_tsdh_tight_extraction {t : ℕ} (c x : ZMod r) (a : Fin (t + 1) → ZMod r)
    (hsucc : (x + c) * (∑ i : Fin (t + 1), a i * x ^ (i.1)) = 1) :
    x ∈ Finset.univ.filter (fun u : ZMod r => (tsdhPoly c (agmPowerPoly a)).eval u = 0) ∧
    (Finset.univ.filter (fun u : ZMod r => (tsdhPoly c (agmPowerPoly a)).eval u = 0)).card ≤ t + 1 := by
  refine ⟨?_, tsdhPoly_roots_card_le c (agmPowerPoly a) t (agmPowerPoly_natDegree_le a)⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [tsdhPoly_eval_eq_zero_iff, agmPowerPoly_eval]
  exact hsucc

end AGM_tSDH

/-! ## 4. AGM Tight Single-Run Non-Rewinding Schnorr Extraction -/

section AGM_Schnorr

variable {r : ℕ} [Fact (Nat.Prime r)]

/-- Single-run algebraic extraction: given commitment `A = [gamma0]P + [gamma1]X`,
challenge `e`, and valid response `s = gamma0 + (gamma1 + e) * x`, whenever `gamma1 + e != 0`
the secret `x` is recovered deterministically in a single run without rewinding. -/
theorem schnorr_single_run_extract (γ0 γ1 e s x : ZMod r)
    (hver : s = γ0 + γ1 * x + e * x) (hne : γ1 + e ≠ 0) :
    (s - γ0) / (γ1 + e) = x := by
  rw [hver]
  have hrew : γ0 + γ1 * x + e * x - γ0 = (γ1 + e) * x := by ring
  rw [hrew, mul_div_cancel_left₀ x hne]

/-- The set of unextractable challenges for fixed commitment coefficient `gamma1` is
literally the singleton `{-gamma1}`. -/
theorem schnorr_bad_challenges_eq_singleton (γ1 : ZMod r) :
    Finset.univ.filter (fun e : ZMod r => γ1 + e = 0) = {-γ1} := by
  ext e
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · intro h; linear_combination h
  · intro h; rw [h]; ring

theorem schnorr_bad_challenges_card_eq_one (γ1 : ZMod r) :
    (Finset.univ.filter (fun e : ZMod r => γ1 + e = 0)).card = 1 := by
  rw [schnorr_bad_challenges_eq_singleton, Finset.card_singleton]

/-- Exact unextractable challenge probability `1 / r` over uniform `e in ZMod r`. -/
theorem schnorr_bad_challenge_prob_eq_inv (γ1 : ZMod r) :
    ((Finset.univ.filter (fun e : ZMod r => γ1 + e = 0)).card : ℝ) / (r : ℝ) = 1 / (r : ℝ) := by
  rw [schnorr_bad_challenges_card_eq_one]
  norm_num

/-- Exact extractable challenge count `r - 1` over `ZMod r`. -/
theorem schnorr_good_challenges_card (γ1 : ZMod r) :
    (Finset.univ.filter (fun e : ZMod r => γ1 + e ≠ 0)).card = r - 1 := by
  have heq : Finset.univ.filter (fun e : ZMod r => γ1 + e ≠ 0) =
      (Finset.univ : Finset (ZMod r)).erase (-γ1) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
    constructor
    · intro h he; apply h; rw [he]; ring
    · intro h he; apply h; linear_combination he
  rw [heq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]

/-- Tight non-rewinding advantage preservation: for any set `S` of accepting challenges
associated with a commitment `(gamma0, gamma1)`, at least `|S| - 1` challenges yield
immediate single-run extraction (giving `Pr[extract] >= Pr[accept] - 1/r`, with NO
square-root forking loss). -/
theorem schnorr_tight_extractable_subset (γ1 : ZMod r) (S : Finset (ZMod r)) :
    S.card ≤ (S.filter (fun e => γ1 + e ≠ 0)).card + 1 := by
  have heq : S.filter (fun e => γ1 + e ≠ 0) = S.erase (-γ1) := by
    ext e
    simp only [Finset.mem_filter, Finset.mem_erase]
    constructor
    · rintro ⟨heS, hne⟩
      exact ⟨fun h => hne (by rw [h]; ring), heS⟩
    · rintro ⟨hne, heS⟩
      exact ⟨heS, fun h => hne (by linear_combination h)⟩
  rw [heq]
  by_cases hmem : -γ1 ∈ S
  · have hc := Finset.card_erase_add_one hmem
    omega
  · rw [Finset.erase_eq_of_notMem hmem]
    omega

theorem schnorr_tight_advantage_real (γ1 : ZMod r) (S : Finset (ZMod r)) :
    ((S.card : ℝ) / (r : ℝ)) - 1 / (r : ℝ) ≤
      ((S.filter (fun e => γ1 + e ≠ 0)).card : ℝ) / (r : ℝ) := by
  have hr : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (Nat.Prime.pos Fact.out)
  have hcard : (S.card : ℝ) ≤ ((S.filter (fun e => γ1 + e ≠ 0)).card : ℝ) + 1 := by
    exact_mod_cast schnorr_tight_extractable_subset γ1 S
  rw [← sub_div]
  exact (div_le_div_iff_of_pos_right hr).mpr (by linarith)

end AGM_Schnorr

/-! ## 5. Pedersen Commitment Perfect Hiding Bijection and Binding -> ECDLP -/

section Pedersen

variable {r : ℕ} [Fact (Nat.Prime r)]

/-- Scalar-exponent view of a Pedersen commitment `C = [m]P + [rho]H = [m + rho * d]P`
where `H = [d]P` with `d != 0`. -/
def pedersenCommit (d m ρ : ZMod r) : ZMod r := m + ρ * d

/-- Explicit bijection (`Equiv`) `rho |-> m + rho * d` for `d != 0`. -/
def pedersenHidingEquiv (d m : ZMod r) (hd : d ≠ 0) : ZMod r ≃ ZMod r where
  toFun ρ := pedersenCommit d m ρ
  invFun c := (c - m) / d
  left_inv ρ := by
    simp only [pedersenCommit]
    have h : m + ρ * d - m = ρ * d := by ring
    rw [h, mul_div_cancel_right₀ ρ hd]
  right_inv c := by
    simp only [pedersenCommit]
    rw [div_mul_cancel₀ (c - m) hd]
    ring

/-- Full `Function.Bijective` hiding theorem for Pedersen commitments. -/
theorem pedersen_hiding_bijective (d m : ZMod r) (hd : d ≠ 0) :
    Function.Bijective (pedersenCommit d m) :=
  (pedersenHidingEquiv d m hd).bijective

/-- Exact singleton fiber: for every message `m` and target commitment `c`, there is a
unique blinding scalar `rho = (c - m) / d` opening `c` to `m`. -/
theorem pedersen_hiding_fiber_eq_singleton (d m c : ZMod r) (hd : d ≠ 0) :
    Finset.univ.filter (fun ρ : ZMod r => pedersenCommit d m ρ = c) = {(c - m) / d} := by
  ext ρ
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  dsimp only [pedersenCommit]
  constructor
  · intro h
    have h1 : ρ * d = c - m := by linear_combination h
    rw [← h1, mul_div_cancel_right₀ ρ hd]
  · intro h
    rw [h, div_mul_cancel₀ (c - m) hd]
    ring

/-- Exact fiber cardinality `== 1` (perfect hiding). -/
theorem pedersen_hiding_fiber_card_eq_one (d m c : ZMod r) (hd : d ≠ 0) :
    (Finset.univ.filter (fun ρ : ZMod r => pedersenCommit d m ρ = c)).card = 1 := by
  rw [pedersen_hiding_fiber_eq_singleton d m c hd, Finset.card_singleton]

/-- Zero statistical distance: any two messages `m1, m2` induce the exact same uniform
commitment distribution over `ZMod r`. -/
theorem pedersen_perfect_hiding_dist_eq (d m1 m2 c : ZMod r) (hd : d ≠ 0) :
    (Finset.univ.filter (fun ρ : ZMod r => pedersenCommit d m1 ρ = c)).card =
    (Finset.univ.filter (fun ρ : ZMod r => pedersenCommit d m2 ρ = c)).card := by
  rw [pedersen_hiding_fiber_card_eq_one d m1 c hd, pedersen_hiding_fiber_card_eq_one d m2 c hd]

/-- Exact Pedersen binding -> ECDLP extraction: any colliding pair of openings
`(m1, rho1)` and `(m2, rho2)` with `m1 != m2` forces `rho2 - rho1 != 0` and
deterministically extracts `d = (m1 - m2) / (rho2 - rho1)`. -/
theorem pedersen_binding_extract (d m1 m2 ρ1 ρ2 : ZMod r)
    (hcol : pedersenCommit d m1 ρ1 = pedersenCommit d m2 ρ2) (hm : m1 ≠ m2) :
    ρ2 - ρ1 ≠ 0 ∧ (m1 - m2) / (ρ2 - ρ1) = d := by
  unfold pedersenCommit at hcol
  have hdiff : (ρ2 - ρ1) * d = m1 - m2 := by linear_combination -hcol
  have hρ : ρ2 - ρ1 ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hdiff
    exact hm (sub_eq_zero.mp hdiff.symm)
  refine ⟨hρ, ?_⟩
  rw [← hdiff, mul_div_cancel_left₀ d hρ]

end Pedersen

/-! ## 6. Chaum-Pedersen DDH Sigma-Protocol: Completeness, Special Soundness, and Exact <= 1/r Non-DDH Soundness -/

section ChaumPedersen

open scoped Classical

variable {r : ℕ} [Fact (Nat.Prime r)]

/-- Scalar-exponent Chaum-Pedersen verification for statement `(P, X=[x]P, Y=[y]P, Z=[z]P)`,
first message `(A=[a]P, B=[b]P)`, challenge `e`, and response `s`:
`[s]P = A + [e]X` and `[s]Y = B + [e]Z`. -/
def cpVerify (x y z a b e s : ZMod r) : Prop :=
  s = a + e * x ∧ s * y = b + e * z

/-- Chaum-Pedersen completeness for every valid DDH tuple `z = x * y`. -/
theorem cp_completeness (x y z k e : ZMod r) (hz : z = x * y) :
    cpVerify x y z k (k * y) e (k + e * x) := by
  refine ⟨rfl, ?_⟩
  rw [hz]
  ring

/-- Chaum-Pedersen 2-transcript special soundness: two accepting transcripts with the same
commitment `(a, b)` and distinct challenges `e1 != e2` extract `x = (s1 - s2) / (e1 - e2)`
and certify `z = x * y`. -/
theorem cp_special_soundness (x y z a b e1 e2 s1 s2 : ZMod r) (hne : e1 ≠ e2)
    (h1 : cpVerify x y z a b e1 s1) (h2 : cpVerify x y z a b e2 s2) :
    (s1 - s2) / (e1 - e2) = x ∧ z = x * y := by
  have hed : e1 - e2 ≠ 0 := sub_ne_zero.mpr hne
  have hs : s1 - s2 = (e1 - e2) * x := by
    rw [h1.1, h2.1]; ring
  have hx : (s1 - s2) / (e1 - e2) = x := by
    rw [hs, mul_div_cancel_left₀ x hed]
  have hsy : (s1 - s2) * y = (e1 - e2) * z := by
    linear_combination h1.2 - h2.2
  have hzmul : (e1 - e2) * (x * y) = (e1 - e2) * z := by
    calc (e1 - e2) * (x * y) = ((e1 - e2) * x) * y := by ring
      _ = (s1 - s2) * y := by rw [← hs]
      _ = (e1 - e2) * z := hsy
  exact ⟨hx, (mul_left_cancel₀ hed hzmul).symm⟩

/-- Exact unique accepting challenge characterization on any non-DDH tuple (`z != x * y`):
for fixed first message `(a, b)`, a challenge `e` admits an accepting response `s` iff
`e = (a * y - b) / (z - x * y)`. -/
theorem cp_nonddh_accepting_iff (x y z a b e : ZMod r) (hnddh : z ≠ x * y) :
    (∃ s : ZMod r, cpVerify x y z a b e s) ↔ e = (a * y - b) / (z - x * y) := by
  have hden : z - x * y ≠ 0 := sub_ne_zero.mpr hnddh
  constructor
  · rintro ⟨s, h1, h2⟩
    have heq : e * (z - x * y) = a * y - b := by
      rw [h1] at h2
      linear_combination -h2
    rw [← heq, mul_div_cancel_right₀ e hden]
  · intro he
    refine ⟨a + e * x, rfl, ?_⟩
    have heq : e * (z - x * y) = a * y - b := by
      rw [he, div_mul_cancel₀ (a * y - b) hden]
    linear_combination -heq

/-- Exact singleton set of accepting challenges on any non-DDH tuple. -/
theorem cp_nonddh_accepting_eq_singleton (x y z a b : ZMod r) (hnddh : z ≠ x * y) :
    Finset.univ.filter (fun e : ZMod r => ∃ s : ZMod r, cpVerify x y z a b e s) =
      {(a * y - b) / (z - x * y)} := by
  ext e
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  exact cp_nonddh_accepting_iff x y z a b e hnddh

/-- Exact cardinality `= 1` (hence `<= 1`) of accepting challenges on any non-DDH tuple. -/
theorem cp_nonddh_accepting_card_eq_one (x y z a b : ZMod r) (hnddh : z ≠ x * y) :
    (Finset.univ.filter (fun e : ZMod r => ∃ s : ZMod r, cpVerify x y z a b e s)).card = 1 := by
  rw [cp_nonddh_accepting_eq_singleton x y z a b hnddh, Finset.card_singleton]

theorem cp_nonddh_accepting_card_le_one (x y z a b : ZMod r) (hnddh : z ≠ x * y) :
    (Finset.univ.filter (fun e : ZMod r => ∃ s : ZMod r, cpVerify x y z a b e s)).card ≤ 1 :=
  le_of_eq (cp_nonddh_accepting_card_eq_one x y z a b hnddh)

/-- Exact `<= 1/r` (in fact `= 1/r`) soundness error over a uniformly random challenge
`e in ZMod r` for every non-DDH tuple `(x, y, z)` and every prover first message `(a, b)`. -/
theorem cp_nonddh_soundness_error_le_inv (x y z a b : ZMod r) (hnddh : z ≠ x * y) :
    ((Finset.univ.filter (fun e : ZMod r => ∃ s : ZMod r, cpVerify x y z a b e s)).card : ℝ) /
      (r : ℝ) ≤ 1 / (r : ℝ) := by
  rw [cp_nonddh_accepting_card_eq_one x y z a b hnddh]
  simp

end ChaumPedersen

/-! ## 7. Exact Zero-Distance HVZK Bijections for Schnorr, Chaum-Pedersen, and 2-Component Okamoto -/

section HVZK

variable {r : ℕ} [Fact (Nat.Prime r)]

/-- Helper: any equivalence `e : α ≃ β` relating `f : α -> γ` and `g : β -> γ` via `f = g ∘ e`
induces identical fiber cardinalities over `Finset.univ` (hence zero statistical distance). -/
theorem card_filter_eq_of_equiv {α β γ : Type*} [Fintype α] [Fintype β] [DecidableEq γ]
    (e : α ≃ β) (f : α → γ) (g : β → γ) (hfg : ∀ a, f a = g (e a)) (c : γ) :
    (Finset.univ.filter (fun a : α => f a = c)).card =
    (Finset.univ.filter (fun b : β => g b = c)).card := by
  refine Finset.card_bij (fun a _ => e a) ?_ ?_ ?_
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    rw [← hfg a]
    exact ha
  · intro a1 _ a2 _ h
    exact e.injective h
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
    refine ⟨e.symm b, ?_, e.apply_symm_apply b⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hfg (e.symm b), e.apply_symm_apply b]
    exact hb

/-! ### 7a. Schnorr HVZK -/

/-- Honest Schnorr transcript `(a, e, s)` from `(k, e)`. -/
def schnorrReal (x : ZMod r) (ke : ZMod r × ZMod r) : ZMod r × ZMod r × ZMod r :=
  (ke.1, ke.2, ke.1 + ke.2 * x)

/-- Simulated Schnorr transcript `(a, e, s)` from `(s, e)`. -/
def schnorrSim (x : ZMod r) (se : ZMod r × ZMod r) : ZMod r × ZMod r × ZMod r :=
  (se.1 - se.2 * x, se.2, se.1)

/-- Explicit bijection `(k, e) |-> (k + e * x, e)` on `ZMod r x ZMod r`. -/
def schnorrHVZKEquiv (x : ZMod r) : (ZMod r × ZMod r) ≃ (ZMod r × ZMod r) where
  toFun ke := (ke.1 + ke.2 * x, ke.2)
  invFun se := (se.1 - se.2 * x, se.2)
  left_inv ke := Prod.ext (by dsimp; ring) rfl
  right_inv se := Prod.ext (by dsimp; ring) rfl

theorem schnorr_hvzk_bijective (x : ZMod r) :
    Function.Bijective (fun ke : ZMod r × ZMod r => (ke.1 + ke.2 * x, ke.2)) :=
  (schnorrHVZKEquiv x).bijective

theorem schnorr_hvzk_fixed_challenge_bijective (e x : ZMod r) :
    Function.Bijective (fun k : ZMod r => k + e * x) := by
  refine ⟨fun k1 k2 h => by linear_combination h, fun s => ⟨s - e * x, by ring⟩⟩

/-- Exact zero-distance Schnorr HVZK: real and simulated transcript counts match identically
for every triple `(a, e, s)`. -/
theorem schnorr_hvzk_transcript_dist_eq (x : ZMod r) (tr : ZMod r × ZMod r × ZMod r) :
    (Finset.univ.filter (fun ke : ZMod r × ZMod r => schnorrReal x ke = tr)).card =
    (Finset.univ.filter (fun se : ZMod r × ZMod r => schnorrSim x se = tr)).card := by
  refine card_filter_eq_of_equiv (schnorrHVZKEquiv x) (schnorrReal x) (schnorrSim x) ?_ tr
  intro ⟨k, e⟩
  simp only [schnorrReal, schnorrSim, schnorrHVZKEquiv, Equiv.coe_fn_mk]
  exact Prod.ext (by ring) (Prod.ext rfl rfl)

/-! ### 7b. Chaum-Pedersen HVZK -/

/-- Honest Chaum-Pedersen transcript `(a, b, e, s)` from `(k, e)`. -/
def cpReal (x y : ZMod r) (ke : ZMod r × ZMod r) : ZMod r × ZMod r × ZMod r × ZMod r :=
  (ke.1, ke.1 * y, ke.2, ke.1 + ke.2 * x)

/-- Simulated Chaum-Pedersen transcript `(a, b, e, s)` from `(s, e)`. -/
def cpSim (x y z : ZMod r) (se : ZMod r × ZMod r) : ZMod r × ZMod r × ZMod r × ZMod r :=
  (se.1 - se.2 * x, se.1 * y - se.2 * z, se.2, se.1)

theorem cp_hvzk_bijective (x : ZMod r) :
    Function.Bijective (fun ke : ZMod r × ZMod r => (ke.1 + ke.2 * x, ke.2)) :=
  schnorr_hvzk_bijective x

/-- Exact zero-distance Chaum-Pedersen HVZK: for every valid DDH tuple `z = x * y` and every
4-tuple transcript `(a, b, e, s)`, the real and simulated transcript multiplicities are identical. -/
theorem cp_hvzk_transcript_dist_eq (x y z : ZMod r) (hz : z = x * y)
    (tr : ZMod r × ZMod r × ZMod r × ZMod r) :
    (Finset.univ.filter (fun ke : ZMod r × ZMod r => cpReal x y ke = tr)).card =
    (Finset.univ.filter (fun se : ZMod r × ZMod r => cpSim x y z se = tr)).card := by
  refine card_filter_eq_of_equiv (schnorrHVZKEquiv x) (cpReal x y) (cpSim x y z) ?_ tr
  intro ⟨k, e⟩
  simp only [cpReal, cpSim, schnorrHVZKEquiv, Equiv.coe_fn_mk, hz]
  refine Prod.ext (by ring) (Prod.ext (by ring) (Prod.ext rfl rfl))

/-! ### 7c. 2-Component Okamoto HVZK & Witness Indistinguishability -/

/-- Honest 2-component Okamoto transcript `(a, e, s1, s2)` for public key `Q = [x1]P + [x2]H`
(`H = [d]P`), prover nonces `(k1, k2)`, commitment `a = k1 + k2 * d`, challenge `e`, and
2-component response `(s1, s2) = (k1 + e * x1, k2 + e * x2)`. -/
def okamotoReal (d x1 x2 : ZMod r) (p : ZMod r × ZMod r × ZMod r) :
    ZMod r × ZMod r × ZMod r × ZMod r :=
  (p.1 + p.2.1 * d, p.2.2, p.1 + p.2.2 * x1, p.2.1 + p.2.2 * x2)

/-- Simulator for 2-component Okamoto taking `(s1, s2, e)` and public value `q = x1 + x2 * d`
(notice the simulator depends ONLY on the public scalar `q`, not on the individual witness
`(x1, x2)`). -/
def okamotoSim (d q : ZMod r) (u : ZMod r × ZMod r × ZMod r) :
    ZMod r × ZMod r × ZMod r × ZMod r :=
  ((u.1 + u.2.1 * d) - u.2.2 * q, u.2.2, u.1, u.2.1)

/-- Explicit 2-component Okamoto HVZK bijection `(k1, k2, e) |-> (k1 + e*x1, k2 + e*x2, e)`. -/
def okamotoHVZKEquiv (x1 x2 : ZMod r) :
    (ZMod r × ZMod r × ZMod r) ≃ (ZMod r × ZMod r × ZMod r) where
  toFun p := (p.1 + p.2.2 * x1, p.2.1 + p.2.2 * x2, p.2.2)
  invFun u := (u.1 - u.2.2 * x1, u.2.1 - u.2.2 * x2, u.2.2)
  left_inv p := by
    refine Prod.ext (by dsimp; ring) (Prod.ext (by dsimp; ring) rfl)
  right_inv u := by
    refine Prod.ext (by dsimp; ring) (Prod.ext (by dsimp; ring) rfl)

/-- Fixed-challenge 2-component Okamoto response bijection `(k1, k2) |-> (k1 + e*x1, k2 + e*x2)`
on `ZMod r x ZMod r`. -/
theorem okamoto_hvzk_2d_bijective (e x1 x2 : ZMod r) :
    Function.Bijective (fun k : ZMod r × ZMod r => (k.1 + e * x1, k.2 + e * x2)) := by
  constructor
  · rintro ⟨a1, a2⟩ ⟨b1, b2⟩ h
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (by linear_combination h.1) (by linear_combination h.2)
  · rintro ⟨s1, s2⟩
    exact ⟨(s1 - e * x1, s2 - e * x2), Prod.ext (by ring) (by ring)⟩

theorem okamoto_hvzk_full_bijective (x1 x2 : ZMod r) :
    Function.Bijective (okamotoHVZKEquiv x1 x2) :=
  (okamotoHVZKEquiv x1 x2).bijective

/-- Exact zero-distance 2-component Okamoto HVZK: real and simulated transcript counts
agree identically on every 4-tuple `(a, e, s1, s2)`. -/
theorem okamoto_hvzk_transcript_dist_eq (d x1 x2 : ZMod r)
    (tr : ZMod r × ZMod r × ZMod r × ZMod r) :
    (Finset.univ.filter (fun p : ZMod r × ZMod r × ZMod r => okamotoReal d x1 x2 p = tr)).card =
    (Finset.univ.filter (fun u : ZMod r × ZMod r × ZMod r =>
      okamotoSim d (x1 + x2 * d) u = tr)).card := by
  refine card_filter_eq_of_equiv (okamotoHVZKEquiv x1 x2)
    (okamotoReal d x1 x2) (okamotoSim d (x1 + x2 * d)) ?_ tr
  intro ⟨k1, k2, e⟩
  simp only [okamotoReal, okamotoSim, okamotoHVZKEquiv, Equiv.coe_fn_mk]
  refine Prod.ext (by ring) (Prod.ext rfl (Prod.ext rfl rfl))

/-- Exact Okamoto witness indistinguishability: any two distinct representations `(x1, x2)`
and `(x1', x2')` of the same public key `Q = [x1 + x2 * d]P = [x1' + x2' * d]P` produce
literally identical transcript distributions over `(a, e, s1, s2)`. -/
theorem okamoto_witness_indistinguishable (d x1 x2 x1' x2' : ZMod r)
    (hq : x1 + x2 * d = x1' + x2' * d) (tr : ZMod r × ZMod r × ZMod r × ZMod r) :
    (Finset.univ.filter (fun p : ZMod r × ZMod r × ZMod r => okamotoReal d x1 x2 p = tr)).card =
    (Finset.univ.filter (fun p : ZMod r × ZMod r × ZMod r => okamotoReal d x1' x2' p = tr)).card := by
  rw [okamoto_hvzk_transcript_dist_eq d x1 x2 tr,
      okamoto_hvzk_transcript_dist_eq d x1' x2' tr, hq]

end HVZK

end AGMTightECDLP
