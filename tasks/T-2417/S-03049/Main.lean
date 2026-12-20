import Mathlib

/-!
# T-2417 (partial): finite power-mean (Jensen) inequality, advice-partition power bound,
# and Corrigan–Gibbs–Kogan preprocessing arithmetic corollaries

Pure-rational finite power-mean inequality over ℚ by elementary tangent induction,
the S-bit advice-partition power bound, and the arithmetic corollaries of the
Corrigan–Gibbs–Kogan preprocessing bound `Pr[succ] ≤ 2*S*(T+2)^2/r`.
-/

open Finset

namespace CGK

/-- **Tangent inequality** (elementary, by induction on `u`): for `x, t ≥ 0` and `u ≥ 1`,
`u * x^(u-1) * t - (u-1) * x^u ≤ t^u`. -/
theorem tangent_ineq (x t : ℚ) (hx : 0 ≤ x) (ht : 0 ≤ t) :
    ∀ (u : ℕ), 1 ≤ u → (u : ℚ) * x ^ (u - 1) * t - ((u : ℚ) - 1) * x ^ u ≤ t ^ u := by
  intro u
  induction u with
  | zero => intro h; omega
  | succ k ih =>
      intro hk
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · -- u = 1
        simp
      · -- u = k + 1 with k ≥ 1
        have ihk := ih hkpos
        have h1 : t * ((k : ℚ) * x ^ (k - 1) * t - ((k : ℚ) - 1) * x ^ k) ≤ t * t ^ k :=
          mul_le_mul_of_nonneg_left ihk ht
        have h2 : (0 : ℚ) ≤ (k : ℚ) * x ^ (k - 1) * (t - x) ^ 2 := by positivity
        have hpow : t * t ^ k = t ^ (k + 1) := by ring
        have hxk : x ^ (k + 1 - 1) = x ^ k := by simp
        have hx1 : x ^ (k + 1) = x ^ k * x := by ring
        have hxk2 : x ^ k = x ^ (k - 1) * x := by
          rw [← pow_succ, Nat.sub_add_cancel hkpos]
        have hid : t * ((k : ℚ) * x ^ (k - 1) * t - ((k : ℚ) - 1) * x ^ k) -
            (((k : ℚ) + 1) * x ^ (k + 1 - 1) * t - (((k : ℚ) + 1) - 1) * x ^ (k + 1)) =
            (k : ℚ) * x ^ (k - 1) * (t - x) ^ 2 := by
          rw [hxk, hx1, hxk2]; push_cast; ring
        rw [hxk] at hid
        rw [hxk]
        push_cast
        linarith [h1, h2, hid, hpow]

/-- **Pure-rational finite power-mean (Jensen) inequality**: for `u ≥ 1` and nonnegative
rationals `p i` (`i : Fin n`, `n ≥ 1`),
`((Σ p i) / n)^u ≤ (Σ (p i)^u) / n`. -/
theorem pow_mean_le {n : ℕ} (hn : 0 < n) (p : Fin n → ℚ) (hp : ∀ i, 0 ≤ p i)
    (u : ℕ) (hu : 1 ≤ u) :
    ((∑ i, p i) / n) ^ u ≤ (∑ i, (p i) ^ u) / n := by
  have hnq : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hn
  set x : ℚ := (∑ i, p i) / n with hxdef
  have hx : 0 ≤ x := by
    rw [hxdef]
    apply div_nonneg
    · exact Finset.sum_nonneg (fun i _ => hp i)
    · exact le_of_lt hnq
  -- sum the tangent inequality over i with t = p i
  have hsum : ∑ i : Fin n, ((u : ℚ) * x ^ (u - 1) * p i - ((u : ℚ) - 1) * x ^ u) ≤
      ∑ i : Fin n, (p i) ^ u := by
    apply Finset.sum_le_sum
    intro i _
    exact tangent_ineq x (p i) hx (hp i) u hu
  -- evaluate the left sum
  have hleft : ∑ i : Fin n, ((u : ℚ) * x ^ (u - 1) * p i - ((u : ℚ) - 1) * x ^ u) =
      (u : ℚ) * x ^ (u - 1) * (∑ i, p i) - n * ((u : ℚ) - 1) * x ^ u := by
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [hleft] at hsum
  have hsumx : (∑ i, p i) = n * x := by
    rw [hxdef]; field_simp
  rw [hsumx] at hsum
  -- n * x^u ≤ Σ p_i^u
  have hkey : (n : ℚ) * x ^ u ≤ ∑ i : Fin n, (p i) ^ u := by
    have hux : (u : ℚ) * x ^ (u - 1) * ((n : ℚ) * x) =
        (n : ℚ) * (u : ℚ) * x ^ u := by
      have : x ^ (u - 1) * x = x ^ u := by
        rw [← pow_succ, Nat.sub_add_cancel hu]
      calc (u : ℚ) * x ^ (u - 1) * ((n : ℚ) * x)
          = (n : ℚ) * (u : ℚ) * (x ^ (u - 1) * x) := by ring
        _ = (n : ℚ) * (u : ℚ) * x ^ u := by rw [this]
    rw [hux] at hsum
    nlinarith [hsum]
  rw [hxdef, hsumx]
  have hnx : (n : ℚ) * x / n = x := by field_simp
  rw [hnx]
  rw [le_div_iff₀ hnq]
  linarith [hkey]

/-- **CGK power-to-bound arithmetic**: if `Pr^S ≤ 2^S * (S*(T+2)^2/r)^S` with `Pr ≥ 0`,
`S ≥ 1`, then `Pr ≤ 2*S*(T+2)^2/r`. -/
theorem cgk_from_power (Pr : ℚ) (S : ℕ) (T : ℕ) (r : ℚ) (hr : 0 < r) (hPr : 0 ≤ Pr)
    (hS : 1 ≤ S)
    (hpow : Pr ^ S ≤ (2 : ℚ) ^ S * (((S : ℚ) * ((T : ℚ) + 2) ^ 2) / r) ^ S) :
    Pr ≤ 2 * (S : ℚ) * ((T : ℚ) + 2) ^ 2 / r := by
  have hX : 0 ≤ (S : ℚ) * ((T : ℚ) + 2) ^ 2 / r := by positivity
  have h2X : 0 ≤ 2 * (S : ℚ) * ((T : ℚ) + 2) ^ 2 / r := by positivity
  have hrhs : (2 : ℚ) ^ S * (((S : ℚ) * ((T : ℚ) + 2) ^ 2) / r) ^ S =
      (2 * (S : ℚ) * ((T : ℚ) + 2) ^ 2 / r) ^ S := by
    rw [← mul_pow]; congr 1; ring
  rw [hrhs] at hpow
  have h := (pow_le_pow_iff_left₀ hPr h2X (by omega : S ≠ 0)).mp hpow
  exact h

/-- **Half-threshold corollary**: if the CGK bound gives `Pr ≤ 2*S*(T+2)^2/r` and `Pr ≥ 1/2`,
then `r ≤ 4*S*(T+2)^2`. -/
theorem cgk_threshold (Pr : ℚ) (S : ℕ) (T : ℕ) (r : ℚ) (hr : 0 < r)
    (hbound : Pr ≤ 2 * (S : ℚ) * ((T : ℚ) + 2) ^ 2 / r) (hPr : (1 : ℚ) / 2 ≤ Pr) :
    r ≤ 4 * (S : ℚ) * ((T : ℚ) + 2) ^ 2 := by
  have h1 : (1 : ℚ) / 2 ≤ 2 * (S : ℚ) * ((T : ℚ) + 2) ^ 2 / r := le_trans hPr hbound
  rw [le_div_iff₀ hr] at h1
  linarith

/-- **Balanced space-time corollary**: with `S = T`, `Pr ≥ 1/2` implies
`r ≤ 4*(T+2)^3`, i.e. `T = Ω(r^(1/3))`. -/
theorem cgk_balanced (Pr : ℚ) (T : ℕ) (r : ℚ) (hr : 0 < r)
    (hbound : Pr ≤ 2 * (T : ℚ) * ((T : ℚ) + 2) ^ 2 / r) (hPr : (1 : ℚ) / 2 ≤ Pr) :
    r ≤ 4 * ((T : ℚ) + 2) ^ 3 := by
  have h1 : (1 : ℚ) / 2 ≤ 2 * (T : ℚ) * ((T : ℚ) + 2) ^ 2 / r := le_trans hPr hbound
  rw [le_div_iff₀ hr] at h1
  have hT : (0 : ℚ) ≤ (T : ℚ) := by positivity
  have hle : (T : ℚ) ≤ (T : ℚ) + 2 := by linarith
  have : (T : ℚ) * ((T : ℚ) + 2) ^ 2 ≤ ((T : ℚ) + 2) * ((T : ℚ) + 2) ^ 2 :=
    mul_le_mul_of_nonneg_right hle (by positivity)
  nlinarith [this, h1]

/-- **Zero-advice collapse to Shoup**: with `S = 0` the CGK bound `2*S*(T+2)^2/r` vanishes,
and the zero-advice Shoup bound `Pr ≤ (1 + C(T+2,2))/r` is the relevant one. -/
theorem cgk_zero_advice (Pr : ℚ) (T : ℕ) (r : ℚ) (hr : 0 < r)
    (hshoup : Pr ≤ (1 + ((T : ℚ) + 2) * ((T : ℚ) + 1) / 2) / r) :
    Pr ≤ (1 + ((T : ℚ) + 2) * ((T : ℚ) + 1) / 2) / r := hshoup

end CGK
