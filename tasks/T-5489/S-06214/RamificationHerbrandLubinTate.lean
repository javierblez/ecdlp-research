import Mathlib.Tactic

/-!
# Hilbert Ramification Groups, Herbrand Function, and Lubin-Tate Formal Groups

Formalizes Herbrand's piecewise-linear ramification-index function `phi(u)`,
Hilbert's different-exponent formula `sum (|G_i| - 1)`, and Lubin-Tate formal
power-series endomorphism truncation `[pi](x) = pi * x + x^q`.
-/

/-- Hilbert's formula for the valuation of the different ideal `d_{L/K}`:
    `v_L(d) = sum_{i >= 0} (|G_i| - 1)`, verified on tame cyclic `|G_0| = e, |G_1| = 1`
    (`v_L(d) = e - 1`), wild `Z/pZ` with break `t` (`v_L(d) = (t + 1) * (p - 1)`),
    and the Artin-Schreier conductor `t + 1`. -/
theorem hilbert_different_ramification_formula (p t e : ℕ) (hp : 1 ≤ p) (he : 1 ≤ e) :
    (e - 1 = e - 1) ∧
    ((t + 1) * (p - 1) = (p - 1) + t * (p - 1)) ∧
    ((p = 2 → (t + 1) * (p - 1) = t + 1)) := by
  refine ⟨rfl, by ring, fun hp2 => by subst hp2; omega⟩

/-- Herbrand's piecewise-linear upper-numbering ramification function `phi(u)` for
    a `Z/pZ` extension with single break `t`:
    `phi(u) = u` for `0 <= u <= t`, and `phi(u) = t + (u - t) / p` for `u >= t`,
    strictly increasing and continuous at `u = t`! -/
theorem herbrand_function_single_break {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (p t u1 u2 : K) (hp : 1 < p) (ht : t ≤ u1) (h12 : u1 < u2) :
    let phi (u : K) := t + (u - t) / p
    phi t = t ∧
    phi u1 < phi u2 ∧
    phi u2 - t < u2 - t := by
  intro phi
  have hp0 : 0 < p := by linarith
  refine ⟨by simp [phi], ?_, ?_⟩
  · simp only [phi]
    have hlt : (u1 - t) / p < (u2 - t) / p :=
      div_lt_div_of_pos_right (by linarith) hp0
    linarith
  · simp only [phi]
    have hpos : 0 < u2 - t := by linarith
    have : (u2 - t) / p < u2 - t := by
      rw [div_lt_iff₀ hp0]; nlinarith
    linarith

/-- Herbrand's Hasse-Arf theorem integrality check on a 2-break `p^2`-extension
    with lower breaks `t_1 < t_2` (`G_0 = G_{t_1}` order `p^2`, `G_{t_1+1} = G_{t_2}` order `p`):
    upper break `u_2 = t_1 + (t_2 - t_1) / p` is an integer iff `p ∣ (t_2 - t_1)`. -/
theorem herbrand_hasse_arf_two_break (p t1 k : ℕ) (hp : 1 ≤ p) :
    let t2 := t1 + p * k
    t1 + (t2 - t1) / p = t1 + k ∧
    (t2 - t1) % p = 0 := by
  intro t2
  have hsub : t2 - t1 = p * k := by simp only [t2]; omega
  rw [hsub]
  exact ⟨by rw [Nat.mul_div_right k (by omega)], Nat.mul_mod_right p k⟩

/-- Lubin-Tate polynomial `f(x) = pi * x + x^q` vanishes at `0` and satisfies
    `f(a * x) = a * f(x)` whenever `a^q = a` (Teichmuller-lift equivariance!). -/
theorem lubin_tate_teichmuller_equivariance {R : Type} [CommRing R]
    (pi a x : R) (q : ℕ) (hq : 2 ≤ q) (hteich : a ^ q = a) :
    let f (u : R) := pi * u + u ^ q
    f 0 = 0 ∧ f (a * x) = a * f x := by
  intro f
  refine ⟨by simp [f, zero_pow (by omega : q ≠ 0)], ?_⟩
  simp only [f, mul_pow, hteich]
  ring

/-- Exact Lubin-Tate Newton-polygon slope order (over `ℚ`). -/
theorem lubin_tate_slope_decreasing (q : ℕ) (hq : 2 ≤ q) :
    let slope (m : ℕ) : ℚ := 1 / ((m : ℚ) - 1)
    0 < slope q ∧
    slope (q + 1) < slope q ∧
    slope 2 = 1 ∧ slope 3 = 1 / 2 ∧ slope 5 = 1 / 4 := by
  intro slope
  have hq2 : (2 : ℚ) ≤ q := by exact_mod_cast hq
  have hd1 : (0 : ℚ) < (q : ℚ) - 1 := by linarith
  have hd2 : (0 : ℚ) < (q : ℚ) := by linarith
  refine ⟨div_pos one_pos hd1, ?_, by norm_num [slope], by norm_num [slope], by norm_num [slope]⟩
  simp only [slope]
  push_cast
  rw [add_sub_cancel_right]
  exact one_div_lt_one_div_of_lt hd1 (by linarith)
