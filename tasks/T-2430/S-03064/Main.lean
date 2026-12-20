import Mathlib

/-!
# T-2430 (partial): Algebraic Group Model tight reductions, Pedersen commitments, and
# Sigma-protocol exact algebra over prime-order fields

Over a field `K` (instantiated at `ZMod r` for prime `r`):
* polynomial root bound `≤ d` for nonzero degree-`≤ d` polynomials;
* AGM tight CDH → ECDLP: the re-randomized CDH polynomial `r1 X^2 + r0 X - z` has degree ≤ 2
  and at most 2 roots, one of which is the ECDLP secret `x`;
* AGM tight t-SDH → t-DLOG: `(X + c) R(X) - 1` is nonzero of degree ≤ t+1 with ≤ t+1 roots;
* single-run non-rewinding Schnorr extraction `x = (s - γ0)/(γ1 + e)` and ≤ 1 bad challenge;
* Pedersen perfect-hiding bijection and binding → ECDLP extraction;
* Chaum–Pedersen completeness, 2-transcript special soundness, ≤ 1/r soundness on non-DDH
  tuples, and exact HVZK bijections for Chaum–Pedersen, Schnorr and Okamoto.
-/

open Polynomial

namespace AGM

section RootBound

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

/-- A nonzero polynomial of degree `≤ d` has at most `d` roots. -/
theorem roots_le_of_natDegree_le (p : K[X]) (hp : p ≠ 0) (d : ℕ) (hd : p.natDegree ≤ d) :
    p.roots.toFinset.card ≤ d := by
  calc p.roots.toFinset.card ≤ p.roots.card := Multiset.toFinset_card_le _
    _ ≤ p.natDegree := Polynomial.card_roots' p
    _ ≤ d := hd

/-- The number of `x ∈ K` with `p.eval x = 0` is at most `d`. -/
theorem card_roots_le (p : K[X]) (hp : p ≠ 0) (d : ℕ) (hd : p.natDegree ≤ d) :
    (Finset.univ.filter (fun x : K => p.eval x = 0)).card ≤ d := by
  classical
  have h1 : (Finset.univ.filter (fun x : K => p.eval x = 0)) ⊆ p.roots.toFinset := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hp]
    exact hx
  calc (Finset.univ.filter (fun x : K => p.eval x = 0)).card ≤ p.roots.toFinset.card :=
        Finset.card_le_card h1
    _ ≤ d := roots_le_of_natDegree_le p hp d hd

end RootBound

section AGM

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

/-- **AGM tight CDH → ECDLP**: the re-randomized CDH polynomial
`cdhPoly r0 r1 z = C r1 * X^2 + C r0 * X - C z` has degree ≤ 2, is nonzero when `r1 ≠ 0`,
and `x` is a root iff `z = x * (r0 + r1 * x)` (the CDH answer). -/
noncomputable def cdhPoly (r0 r1 z : K) : K[X] := C r1 * X ^ 2 + C r0 * X - C z

theorem cdh_poly_props (r0 r1 z x : K) (hr1 : r1 ≠ 0) :
    (cdhPoly r0 r1 z).natDegree ≤ 2 ∧ cdhPoly r0 r1 z ≠ 0 ∧
      ((cdhPoly r0 r1 z).eval x = 0 ↔ z = x * (r0 + r1 * x)) := by
  have hdeg : (cdhPoly r0 r1 z).natDegree ≤ 2 := by
    unfold cdhPoly
    refine le_trans (Polynomial.natDegree_sub_le _ _) ?_
    refine max_le ?_ (by simp)
    refine le_trans (Polynomial.natDegree_add_le _ _) ?_
    refine max_le ?_ ?_
    · refine le_trans Polynomial.natDegree_mul_le ?_; simp
    · refine le_trans Polynomial.natDegree_mul_le ?_; simp
  have hne : cdhPoly r0 r1 z ≠ 0 := by
    intro h
    have h2 : (cdhPoly r0 r1 z).coeff 2 = 0 := by rw [h]; simp
    have hc : (cdhPoly r0 r1 z).coeff 2 = r1 := by
      simp [cdhPoly, Polynomial.coeff_C_mul]
    rw [hc] at h2
    exact hr1 h2
  have heval : (cdhPoly r0 r1 z).eval x = r1 * x ^ 2 + r0 * x - z := by
    simp [cdhPoly]
  refine ⟨hdeg, hne, ?_⟩
  rw [heval]
  constructor
  · intro h; linear_combination -h
  · intro h; rw [h]; ring

theorem cdh_roots_le_two (r0 r1 z : K) (hr1 : r1 ≠ 0) :
    (Finset.univ.filter (fun x : K => (cdhPoly r0 r1 z).eval x = 0)).card ≤ 2 :=
  card_roots_le (cdhPoly r0 r1 z) (cdh_poly_props r0 r1 z 0 hr1).2.1 2
    (cdh_poly_props r0 r1 z 0 hr1).1

/-- **AGM tight t-SDH → t-DLOG**: for a response polynomial `R` of degree `≤ t`,
`Q(X) = (X + C c) * R(X) - 1` is nonzero of degree `≤ t + 1`; `x` is a root iff
`(x + c) * R(x) = 1` (the t-SDH answer). -/
theorem tsdh_poly_props (c : K) (R : K[X]) (t : ℕ) (hR : R.natDegree ≤ t) :
    ((X + C c) * R - 1).natDegree ≤ t + 1 ∧ ((X + C c) * R - 1) ≠ 0 ∧
      (∀ x : K, ((X + C c) * R - 1).eval x = 0 ↔ (x + c) * R.eval x = 1) := by
  have hdeg : ((X + C c) * R - 1).natDegree ≤ t + 1 := by
    refine le_trans (Polynomial.natDegree_sub_le _ _) ?_
    refine max_le ?_ (by simp)
    refine le_trans (Polynomial.natDegree_mul_le) ?_
    have h1 : (X + C c : K[X]).natDegree ≤ 1 := by
      refine le_trans (Polynomial.natDegree_add_le _ _) ?_
      simp
    nlinarith
  have hne : ((X + C c) * R - 1) ≠ 0 := by
    intro h
    have h2 := congrArg (fun p => Polynomial.eval (-c) p) h
    simp at h2
  refine ⟨hdeg, hne, ?_⟩
  intro x
  have hev : ((X + C c) * R - 1).eval x = (x + c) * R.eval x - 1 := by
    simp [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub]
  rw [hev, sub_eq_zero]

theorem tsdh_roots_le (c : K) (R : K[X]) (t : ℕ) (hR : R.natDegree ≤ t) :
    (Finset.univ.filter (fun x : K => ((X + C c) * R - 1).eval x = 0)).card ≤ t + 1 :=
  card_roots_le _ (tsdh_poly_props c R t hR).2.1 (t + 1) (tsdh_poly_props c R t hR).1

/-- **Single-run non-rewinding Schnorr extraction**: if `s = γ0 + (γ1 + e) * x` and
`γ1 + e ≠ 0`, then `x = (s - γ0) / (γ1 + e)`; the bad challenges `e` (where `γ1 + e = 0`)
form a set of at most one element. -/
theorem schnorr_extract (γ0 γ1 e s x : K) (h : s = γ0 + (γ1 + e) * x) (hne : γ1 + e ≠ 0) :
    x = (s - γ0) / (γ1 + e) := by
  rw [h]
  field_simp
  ring

theorem schnorr_bad_challenges (γ1 : K) :
    (Finset.univ.filter (fun e : K => γ1 + e = 0)).card ≤ 1 := by
  classical
  have hsub : (Finset.univ.filter (fun e : K => γ1 + e = 0)) ⊆ {(-γ1 : K)} := by
    intro e he
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
    simp only [Finset.mem_singleton]
    linear_combination he
  calc (Finset.univ.filter (fun e : K => γ1 + e = 0)).card ≤ ({(-γ1 : K)} : Finset K).card :=
        Finset.card_le_card hsub
    _ = 1 := by simp

/-- **Pedersen perfect hiding bijection**: for `h ≠ 0`, the map `ρ ↦ m + ρ * h` is injective,
so every commitment value has exactly one opening randomness (fiber card 1). -/
theorem pedersen_hiding_bijective (h m : K) (hh : h ≠ 0) :
    Function.Injective (fun ρ : K => m + ρ * h) := by
  intro a b hab
  have : a * h = b * h := by linear_combination hab
  exact mul_right_cancel₀ hh this

/-- **Pedersen binding → ECDLP extraction**: two openings of the same commitment with
`m1 ≠ m2` yield the secret key `h = (m1 - m2) / (ρ2 - ρ1)`. -/
theorem pedersen_binding_extract (m1 m2 ρ1 ρ2 h : K)
    (h1 : m1 + ρ1 * h = m2 + ρ2 * h) (hne : ρ2 - ρ1 ≠ 0) :
    h = (m1 - m2) / (ρ2 - ρ1) := by
  field_simp
  first | linear_combination -2 * h1 | linear_combination -h1 | linear_combination h1

/-- **Chaum–Pedersen completeness**: if `z = x * y`, the honest transcript `(a = k, b = k*y,
e, s = k + e*x)` satisfies both verification equations. -/
theorem cp_complete (k e x y z : K) (hz : z = x * y) :
    (k + e * x) = k + e * x ∧ (k + e * x) * y = k * y + e * z := by
  constructor
  · rfl
  · rw [hz]; ring

/-- **Chaum–Pedersen 2-transcript special soundness**: two accepting transcripts with the
same first message `(a, b)` and distinct challenges `e1 ≠ e2` extract the witness. -/
theorem cp_special_soundness (a b e1 e2 s1 s2 x y z : K) (hne : e1 ≠ e2)
    (h1a : s1 = a + e1 * x) (h1b : s1 * y = b + e1 * z)
    (h2a : s2 = a + e2 * x) (h2b : s2 * y = b + e2 * z) :
    x = (s1 - s2) / (e1 - e2) ∧ (s1 - s2) * y = (e1 - e2) * z := by
  constructor
  · rw [h1a, h2a]; field_simp; ring
  · linear_combination h1b - h2b

/-- **Chaum–Pedersen soundness on non-DDH tuples**: two distinct accepting challenges for the
same first message force `z = x * y`; hence a non-DDH tuple admits at most one accepting
challenge (soundness error ≤ 1/r over a uniformly random challenge). -/
theorem cp_soundness_nonddh (a b e1 e2 s1 s2 x y z : K) (hne : e1 ≠ e2)
    (h1a : s1 = a + e1 * x) (h1b : s1 * y = b + e1 * z)
    (h2a : s2 = a + e2 * x) (h2b : s2 * y = b + e2 * z) :
    z = x * y := by
  have h := cp_special_soundness a b e1 e2 s1 s2 x y z hne h1a h1b h2a h2b
  have hs : s1 - s2 = (e1 - e2) * x := by
    rw [h.1]; field_simp
  have h2 : (e1 - e2) * x * y = (e1 - e2) * z := by rw [← hs]; exact h.2
  have hne' : e1 - e2 ≠ 0 := sub_ne_zero.mpr hne
  have h3 : (e1 - e2) * (x * y) = (e1 - e2) * z := by linear_combination h2
  exact (mul_left_cancel₀ hne' h3).symm

/-- **Chaum–Pedersen HVZK bijection**: for fixed challenge `e` and witness `x`, `k ↦ k + e*x`
is a bijection, so the simulator (random `s`, `a = s - e*x`) has exactly the real transcript
distribution (zero statistical distance). -/
theorem cp_hvzk_bijective (e x : K) : Function.Bijective (fun k : K => k + e * x) := by
  constructor
  · intro a b h; linear_combination h
  · intro s; exact ⟨s - e * x, by ring⟩

/-- **Schnorr HVZK bijection**. -/
theorem schnorr_hvzk_bijective (e x : K) : Function.Bijective (fun k : K => k + e * x) :=
  cp_hvzk_bijective e x

/-- **Okamoto HVZK bijection** (2-generator representation `x1 + w*x2`). -/
theorem okamoto_hvzk_bijective (e w x1 x2 : K) :
    Function.Bijective (fun k : K => k + e * (x1 + w * x2)) := by
  constructor
  · intro a b h; linear_combination h
  · intro s; exact ⟨s - e * (x1 + w * x2), by ring⟩

end AGM

end AGM
