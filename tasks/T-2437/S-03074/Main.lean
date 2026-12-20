import Mathlib

/-!
# T-2437 (partial): KZG polynomial commitments — algebraic core

Over a prime field `ZMod r` and an abstract Type-III bilinear group `e : G1 → G2 → GT`
(additive notation, `ZMod r`-modules, bilinear):
* polynomial root/divisibility: `(X - z) ∣ (f - C (f(z)))` and quotient uniqueness;
* KZG commitment homomorphism and single-point completeness;
* constructive single-point evaluation binding → t-SDH extraction;
* degree-`d` collision root bound `≤ d/r`;
* multi-point vanishing polynomial `Z_S` divisibility and single-element batch completeness;
* random-linear-combination (RLC) batching soundness `≤ (m-1)/r`;
* Pedersen–KZG perfect hiding bijection.
-/

open Polynomial

namespace KZG

section Poly

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

/-- `(X - z)` divides `f - C (f(z))` (the KZG quotient exists). -/
theorem dvd_eval_sub (f : K[X]) (z : K) :
    (X - Polynomial.C z) ∣ (f - Polynomial.C (f.eval z)) := by
  rw [Polynomial.dvd_iff_isRoot]
  simp

/-- Quotient uniqueness: if `(X - z) * q + C y = f` and `(X - z) * q' + C y = f`, then `q = q'`. -/
theorem quotient_unique (f : K[X]) (z y : K) (q q' : K[X])
    (h : (X - Polynomial.C z) * q + Polynomial.C y = f)
    (h' : (X - Polynomial.C z) * q' + Polynomial.C y = f) : q = q' := by
  have hne : (X - Polynomial.C z : K[X]) ≠ 0 := (Polynomial.monic_X_sub_C z).ne_zero
  have : (X - Polynomial.C z) * (q - q') = 0 := by
    linear_combination h - h'
  exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hne)

/-- A nonzero polynomial of degree `≤ d` has at most `d` roots. -/
theorem card_roots_le (f : K[X]) (hf : f ≠ 0) (d : ℕ) (hd : f.natDegree ≤ d) :
    (Finset.univ.filter (fun z : K => f.eval z = 0)).card ≤ d := by
  classical
  have h1 : (Finset.univ.filter (fun z : K => f.eval z = 0)) ⊆ f.roots.toFinset := by
    intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hf]
    exact hz
  calc (Finset.univ.filter (fun z : K => f.eval z = 0)).card ≤ f.roots.toFinset.card :=
        Finset.card_le_card h1
    _ ≤ f.roots.card := Multiset.toFinset_card_le _
    _ ≤ f.natDegree := Polynomial.card_roots' f
    _ ≤ d := hd

/-- **Degree-d collision bound**: a nonzero polynomial of degree `≤ d` vanishes on at most `d`
of the `r` possible evaluation points; hence `Pr_tau[f(tau) = 0] ≤ d / r`. -/
theorem collision_prob_le {r : ℕ} [Fact (Nat.Prime r)] (f : (ZMod r)[X]) (hf : f ≠ 0)
    (d : ℕ) (hd : f.natDegree ≤ d) :
    ((Finset.univ.filter (fun z : ZMod r => f.eval z = 0)).card : ℚ) / r ≤ d / r := by
  have h := card_roots_le f hf d hd
  have : ((Finset.univ.filter (fun z : ZMod r => f.eval z = 0)).card : ℚ) ≤ d := by exact_mod_cast h
  exact div_le_div_of_nonneg_right this (by positivity)

/-- **Multi-point vanishing polynomial divisibility**: if `f` and `I` agree on `S`
(`f(z) = I(z)` for all `z ∈ S`), then `Z_S(X) = ∏_{z∈S}(X - z)` divides `f - I`. -/
theorem vanishing_dvd (S : Finset K) : ∀ (f I : K[X]),
    (∀ z ∈ S, f.eval z = I.eval z) →
    (∏ z ∈ S, (X - Polynomial.C z)) ∣ (f - I) := by
  classical
  induction S using Finset.induction_on with
  | empty => intro f I h; simp
  | insert a S ha ih =>
      intro f I h
      rw [Finset.prod_insert ha]
      have h1 : (X - Polynomial.C a) ∣ (f - I) := by
        rw [Polynomial.dvd_iff_isRoot]
        simp [h a (Finset.mem_insert_self a S)]
      obtain ⟨q, hq⟩ := h1
      have hqroot : ∀ z ∈ S, q.eval z = 0 := by
        intro z hz
        have hzS : z ∈ insert a S := Finset.mem_insert_of_mem hz
        have hza : z - a ≠ 0 := sub_ne_zero.mpr (fun hh => ha (hh ▸ hz))
        have hev : (z - a) * q.eval z = 0 := by
          have hh := congrArg (fun p => Polynomial.eval z p) hq
          have h2 : Polynomial.eval z (f - I) = 0 := by
            rw [Polynomial.eval_sub, h z hzS, sub_self]
          rw [h2] at hh
          simpa [Polynomial.eval_mul, Polynomial.eval_sub] using hh.symm
        exact (mul_eq_zero.mp hev).resolve_left hza
      have h2 : (∏ z ∈ S, (X - Polynomial.C z)) ∣ q := by
        simpa using ih q 0 (fun z hz => by simpa using hqroot z hz)
      obtain ⟨r, hr⟩ := h2
      exact ⟨r, by rw [hq, hr]; ring⟩

end Poly

end KZG
