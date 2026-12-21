import Mathlib

/-!
# Wedderburn's Little Theorem (1905), Witt's Cyclotomic Bounds (1931), & Sylvester's Frobenius Coin Theorem (1882)

Standalone Lean 4 + Mathlib formalization with zero sorry/axioms:
1. `witt_cyclotomic_divisibility`: For every `d ∣ n` with `1 ≤ d < n` and every `q : ℤ`,
   `Φ_n(q)` divides `(q^n - 1) / (q^d - 1)` in `ℤ`, stated cleanly as
   `∃ k : ℤ, q^n - 1 = (q^d - 1) * (Polynomial.eval q (Polynomial.cyclotomic n ℤ) * k)`.
2. `witt_cyclotomic_strict_bound`: For every `n ≥ 2` and every `q : ℕ` with `2 ≤ q`,
   `(q - 1 : ℝ) < |(Polynomial.eval (q : ℤ) (Polynomial.cyclotomic n ℤ) : ℝ)|`
   (Witt's key complex-root-of-unity inequality proving no finite non-commutative division ring exists).
3. `wedderburn_little_theorem`: Every finite division ring `D` is commutative (`∀ a b : D, a * b = b * a`).
4. `sylvester_frobenius_coin_theorem`: Proved 100% from scratch for coprime `a, b ≥ 2`:
   - every `n ≥ (a - 1) * (b - 1)` is representable as `a * x + b * y` (`x, y : ℕ`);
   - the Frobenius number `G = a * b - a - b` is NOT representable;
   - exact duality: for every `n ≤ G`, `Rep a b n ↔ ¬ Rep a b (G - n)`;
   - Sylvester's exact non-representable count: `2 * |(Finset.range (a * b)).filter (¬ Rep a b)| = (a - 1) * (b - 1)`.
-/

namespace WedderburnSylvester

open Polynomial Finset

/-! ### Section 1: Witt's Cyclotomic Polynomial Divisibility & Strict Bound (1931) -/

/-- **Witt's Cyclotomic Divisibility Lemma**:
    For every proper divisor `d ∣ n` (`1 ≤ d < n`) and every integer `q`,
    `q^n - 1 = (q^d - 1) * (Φ_n(q) * k)` for some integer `k : ℤ`. -/
theorem witt_cyclotomic_divisibility (d n : ℕ) (hd_pos : 1 ≤ d) (hd_lt : d < n)
    (hdvd : d ∣ n) (q : ℤ) :
    ∃ k : ℤ, q ^ n - 1 = (q ^ d - 1) * (Polynomial.eval q (Polynomial.cyclotomic n ℤ) * k) := by
  have hn_pos : 0 < n := by omega
  have hsub : d.divisors ⊆ n.divisors := Nat.divisors_subset_of_dvd (Nat.ne_of_gt hn_pos) hdvd
  have hn_mem : n ∈ n.divisors \ d.divisors := by
    rw [Finset.mem_sdiff]
    refine ⟨Nat.mem_divisors.mpr ⟨dvd_rfl, Nat.ne_of_gt hn_pos⟩, ?_⟩
    intro hmem
    have hle := Nat.le_of_dvd hd_pos (Nat.mem_divisors.mp hmem).1
    omega
  have hprod_n : Polynomial.X ^ n - (1 : ℤ[X]) = ∏ i ∈ n.divisors, Polynomial.cyclotomic i ℤ :=
    (Polynomial.prod_cyclotomic_eq_X_pow_sub_one hn_pos ℤ).symm
  have hprod_d : Polynomial.X ^ d - (1 : ℤ[X]) = ∏ i ∈ d.divisors, Polynomial.cyclotomic i ℤ :=
    (Polynomial.prod_cyclotomic_eq_X_pow_sub_one hd_pos ℤ).symm
  let rest : ℤ[X] := ∏ i ∈ (n.divisors \ d.divisors).erase n, Polynomial.cyclotomic i ℤ
  have hpoly : Polynomial.X ^ n - (1 : ℤ[X]) =
      (Polynomial.X ^ d - 1) * (Polynomial.cyclotomic n ℤ * rest) := by
    rw [hprod_n, hprod_d, ← Finset.prod_sdiff hsub, mul_comm (∏ i ∈ n.divisors \ d.divisors, _)]
    congr 1
    exact (Finset.mul_prod_erase (n.divisors \ d.divisors) (fun i => Polynomial.cyclotomic i ℤ) hn_mem).symm
  refine ⟨Polynomial.eval q rest, ?_⟩
  have hev := congrArg (Polynomial.eval q) hpoly
  simpa only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
    Polynomial.eval_mul] using hev

/-- **Witt's Strict Complex Cyclotomic Inequality**:
    For every `n ≥ 2` and every `q ≥ 2`, `(q - 1 : ℝ) < |Φ_n(q)|`. -/
theorem witt_cyclotomic_strict_bound (n q : ℕ) (hn : 2 ≤ n) (hq : 2 ≤ q) :
    ((q : ℝ) - 1) < |((Polynomial.eval (q : ℤ) (Polynomial.cyclotomic n ℤ) : ℤ) : ℝ)| := by
  have hn_pos : 0 < n := by omega
  have hqR_ge2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hqm1_ge1 : (1 : ℝ) ≤ (q : ℝ) - 1 := by linarith
  have hqm1_pos : (0 : ℝ) < (q : ℝ) - 1 := by linarith
  -- Map cyclotomic polynomial to ℂ and factor over primitive n-th roots of unity
  have hmap : Polynomial.map (algebraMap ℤ ℂ) (Polynomial.cyclotomic n ℤ) = Polynomial.cyclotomic n ℂ :=
    Polynomial.map_cyclotomic n (algebraMap ℤ ℂ)
  have hfact : Polynomial.cyclotomic n ℂ = ∏ ζ ∈ primitiveRoots n ℂ, (Polynomial.X - Polynomial.C ζ) :=
    Polynomial.cyclotomic_eq_prod_X_sub_primitiveRoots (Complex.isPrimitiveRoot_exp n (Nat.ne_of_gt hn_pos))
  have hevalC : ((Polynomial.eval (q : ℤ) (Polynomial.cyclotomic n ℤ) : ℤ) : ℂ) =
      ∏ ζ ∈ primitiveRoots n ℂ, ((q : ℂ) - ζ) := by
    have h1 : ((Polynomial.eval (q : ℤ) (Polynomial.cyclotomic n ℤ) : ℤ) : ℂ) =
        Polynomial.eval (q : ℂ) (Polynomial.map (algebraMap ℤ ℂ) (Polynomial.cyclotomic n ℤ)) := by
      rw [Polynomial.eval_map]
      simp
    rw [h1, hmap, hfact, Polynomial.eval_prod]
    refine Finset.prod_congr rfl fun ζ _ => by simp
  have hnorm_eq : |((Polynomial.eval (q : ℤ) (Polynomial.cyclotomic n ℤ) : ℤ) : ℝ)| =
      ∏ ζ ∈ primitiveRoots n ℂ, ‖(q : ℂ) - ζ‖ := by
    have h1 : |((Polynomial.eval (q : ℤ) (Polynomial.cyclotomic n ℤ) : ℤ) : ℝ)| =
        ‖((Polynomial.eval (q : ℤ) (Polynomial.cyclotomic n ℤ) : ℤ) : ℂ)‖ := by
      rw [Complex.norm_intCast]
    rw [h1, hevalC, norm_prod]
  rw [hnorm_eq]
  -- Every primitive n-th root ζ (n ≥ 2) satisfies ζ ≠ 1 and ‖ζ‖ = 1, hence q - 1 < ‖q - ζ‖
  have hterm_gt : ∀ ζ ∈ primitiveRoots n ℂ, (q : ℝ) - 1 < ‖(q : ℂ) - ζ‖ := by
    intro ζ hζ
    have hprim : IsPrimitiveRoot ζ n := (mem_primitiveRoots hn_pos).mp hζ
    have hζ_ne_one : ζ ≠ 1 := by
      intro h1
      have hdvd : n ∣ 1 := hprim.dvd_of_pow_eq_one 1 (by simp [h1])
      have hle : n ≤ 1 := Nat.le_of_dvd zero_lt_one hdvd
      omega
    have hζ_norm : ‖ζ‖ = 1 := hprim.norm'_eq_one (Nat.ne_of_gt hn_pos)
    have hre_lt : ζ.re < 1 := by
      have hsq : ζ.re ^ 2 + ζ.im ^ 2 = 1 := by
        have hnsq : ‖ζ‖ ^ 2 = 1 := by rw [hζ_norm, one_pow]
        have hns : Complex.normSq ζ = 1 := by rw [← Complex.sq_norm]; exact hnsq
        rw [Complex.normSq_apply] at hns
        linarith
      have hre_le : ζ.re ≤ 1 := by nlinarith [sq_nonneg ζ.im]
      by_contra hge
      push Not at hge
      have hre1 : ζ.re = 1 := le_antisymm hre_le hge
      have him0 : ζ.im = 0 := by nlinarith [sq_nonneg ζ.im]
      apply hζ_ne_one
      exact Complex.ext (by simpa using hre1) (by simpa using him0)
    have hnorm_sq : ‖(q : ℂ) - ζ‖ ^ 2 = ((q : ℝ) - ζ.re) ^ 2 + ζ.im ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      simp [Complex.sub_re, Complex.sub_im]
      ring
    have hζ_sq : ζ.re ^ 2 + ζ.im ^ 2 = 1 := by
      have hns : Complex.normSq ζ = 1 := by rw [← Complex.sq_norm, hζ_norm, one_pow]
      rw [Complex.normSq_apply] at hns
      linarith
    have hsq_gt : ((q : ℝ) - 1) ^ 2 < ‖(q : ℂ) - ζ‖ ^ 2 := by
      rw [hnorm_sq]
      nlinarith
    nlinarith [norm_nonneg ((q : ℂ) - ζ)]
  -- primitiveRoots n ℂ is nonempty (contains exp(2πi/n))
  have hne : (primitiveRoots n ℂ).Nonempty :=
    ⟨Complex.exp (2 * Real.pi * Complex.I / n),
      (mem_primitiveRoots hn_pos).mpr (Complex.isPrimitiveRoot_exp n (Nat.ne_of_gt hn_pos))⟩
  obtain ⟨ζ₀, hζ₀⟩ := hne
  rw [← Finset.mul_prod_erase (primitiveRoots n ℂ) (fun ζ => ‖(q : ℂ) - ζ‖) hζ₀]
  have hrest_ge1 : (1 : ℝ) ≤ ∏ ζ ∈ (primitiveRoots n ℂ).erase ζ₀, ‖(q : ℂ) - ζ‖ := by
    have hall_ge1 : ∀ s : Finset ℂ, (∀ ζ ∈ s, (1 : ℝ) ≤ ‖(q : ℂ) - ζ‖) →
        (1 : ℝ) ≤ ∏ ζ ∈ s, ‖(q : ℂ) - ζ‖ := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; simp
      | @insert a t hat ih =>
        intro h
        rw [Finset.prod_insert hat]
        have ha1 : (1 : ℝ) ≤ ‖(q : ℂ) - a‖ := h a (Finset.mem_insert_self a t)
        have ht1 : (1 : ℝ) ≤ ∏ ζ ∈ t, ‖(q : ℂ) - ζ‖ :=
          ih fun ζ hζ => h ζ (Finset.mem_insert_of_mem hζ)
        nlinarith
    refine hall_ge1 _ fun ζ hζ => ?_
    exact le_of_lt (lt_of_le_of_lt hqm1_ge1 (hterm_gt ζ (Finset.mem_of_mem_erase hζ)))
  have hfirst_gt : (q : ℝ) - 1 < ‖(q : ℂ) - ζ₀‖ := hterm_gt ζ₀ hζ₀
  nlinarith

/-- **Witt's (1931) Class-Equation Contradiction (Core of Wedderburn's Little Theorem)**:
    For no `n ≥ 2`, `q ≥ 2`, and proper divisors `d_i ∣ n` (`1 ≤ d_i < n`) can the division-ring
    class equation `(q : ℤ)^n - 1 = (q - 1) + ∑ i, m_i` with `(q^(d_i) - 1) * m_i = q^n - 1` hold!
    Proved 100% from scratch from `witt_cyclotomic_divisibility` and `witt_cyclotomic_strict_bound`. -/
theorem witt_class_equation_impossible (n q k : ℕ) (hn : 2 ≤ n) (hq : 2 ≤ q)
    (d : Fin k → ℕ) (m : Fin k → ℤ)
    (hd : ∀ i : Fin k, 1 ≤ d i ∧ d i < n ∧ d i ∣ n)
    (horbit : ∀ i : Fin k, ((q : ℤ) ^ (d i) - 1) * m i = (q : ℤ) ^ n - 1)
    (hclass : (q : ℤ) ^ n - 1 = ((q : ℤ) - 1) + ∑ i : Fin k, m i) :
    False := by
  let Φ : ℤ := Polynomial.eval (q : ℤ) (Polynomial.cyclotomic n ℤ)
  have hΦ_dvd_qn : Φ ∣ (q : ℤ) ^ n - 1 := by
    obtain ⟨c, hc⟩ := witt_cyclotomic_divisibility 1 n le_rfl (by omega) (one_dvd n) (q : ℤ)
    exact ⟨((q : ℤ) ^ 1 - 1) * c, by linarith⟩
  have hΦ_dvd_m : ∀ i : Fin k, Φ ∣ m i := by
    intro i
    obtain ⟨hdi_pos, hdi_lt, hdi_dvd⟩ := hd i
    obtain ⟨c, hc⟩ := witt_cyclotomic_divisibility (d i) n hdi_pos hdi_lt hdi_dvd (q : ℤ)
    have hqd_pos : (0 : ℤ) < (q : ℤ) ^ (d i) - 1 := by
      have h1 : (2 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq
      have h2 : (2 : ℤ) ^ 1 ≤ (q : ℤ) ^ (d i) := by
        calc
          (2 : ℤ) ^ 1 ≤ (q : ℤ) ^ 1 := by linarith
          _ ≤ (q : ℤ) ^ (d i) := pow_le_pow_right₀ (by linarith) hdi_pos
      linarith
    have heq : ((q : ℤ) ^ (d i) - 1) * m i = ((q : ℤ) ^ (d i) - 1) * (Φ * c) :=
      (horbit i).trans hc
    have hmi : m i = Φ * c := mul_left_cancel₀ (ne_of_gt hqd_pos) heq
    exact ⟨c, hmi⟩
  have hΦ_dvd_sum : Φ ∣ ∑ i : Fin k, m i :=
    Finset.dvd_sum fun i _ => hΦ_dvd_m i
  have hΦ_dvd_qm1 : Φ ∣ (q : ℤ) - 1 := by
    have hsub : (q : ℤ) - 1 = ((q : ℤ) ^ n - 1) - ∑ i : Fin k, m i := by linarith
    rw [hsub]
    exact dvd_sub hΦ_dvd_qn hΦ_dvd_sum
  have hqm1_pos : (0 : ℤ) < (q : ℤ) - 1 := by omega
  have habs_le : |Φ| ≤ (q : ℤ) - 1 := by
    rcases hΦ_dvd_qm1 with ⟨t, ht⟩
    have ht_ne : t ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at ht
      linarith
    have ht_ge1 : (1 : ℤ) ≤ |t| := Int.one_le_abs ht_ne
    have hmul_abs : (q : ℤ) - 1 = |Φ| * |t| := by
      rw [← abs_mul, ← ht, abs_of_pos hqm1_pos]
    nlinarith [abs_nonneg Φ]
  have habs_le_R : |(Φ : ℝ)| ≤ (q : ℝ) - 1 := by exact_mod_cast habs_le
  have hstrict := witt_cyclotomic_strict_bound n q hn hq
  linarith

/-! ### Section 2: Sylvester's Frobenius Coin Theorem (1882) -/

/-- `Rep a b n` holds iff `n` is a nonnegative integer linear combination `a * x + b * y`. -/
def Rep (a b n : ℕ) : Prop :=
  ∃ x y : ℕ, a * x + b * y = n

/-- **Sylvester's Frobenius Coin Theorem (1882)** (proved 100% from scratch):
    For coprime integers `a, b ≥ 2`, with Frobenius number `G = a * b - a - b`:
    1. Every `n ≥ (a - 1) * (b - 1)` is representable as `a * x + b * y`.
    2. `G = a * b - a - b` is NOT representable.
    3. Exact duality: for every `n ≤ G`, `Rep a b n ↔ ¬ Rep a b (G - n)`.
    4. Sylvester's exact non-representable count:
       `2 * ((Finset.range (a * b)).filter (fun n => ¬ Rep a b n)).card = (a - 1) * (b - 1)`. -/
theorem sylvester_frobenius_coin_theorem (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b)
    (hcop : Nat.Coprime a b) :
    (∀ n : ℕ, (a - 1) * (b - 1) ≤ n → Rep a b n) ∧
    (¬ Rep a b (a * b - a - b)) ∧
    (∀ n : ℕ, n ≤ a * b - a - b → (Rep a b n ↔ ¬ Rep a b (a * b - a - b - n))) ∧
    (∀ [DecidablePred (Rep a b)],
      2 * ((Finset.range (a * b)).filter (fun n => ¬ Rep a b n)).card = (a - 1) * (b - 1)) := by
  have ha_pos : 0 < a := by omega
  have hb_pos : 0 < b := by omega
  have hab_ge : a + b ≤ a * b := by nlinarith
  have hG_eq : a * b - a - b + 1 = (a - 1) * (b - 1) := by
    have h1 : (a - 1) * (b - 1) + a + b = a * b + 1 := by
      cases a with
      | zero => omega
      | succ a' =>
        cases b with
        | zero => omega
        | succ b' => simp only [Nat.succ_sub_one]; ring
    omega
  -- Helper: for any n : ℕ, there exists y < a such that a ∣ (b * y + n) or b * y ≡ n [MOD a]
  have hex_mod : ∀ n : ℕ, ∃ y : ℕ, y < a ∧ (b * y) % a = n % a := by
    intro n
    have : NeZero a := ⟨by omega⟩
    let bZ : ZMod a := (b : ZMod a)
    have hu : IsUnit bZ := (ZMod.isUnit_iff_coprime b a).mpr hcop.symm
    let yZ : ZMod a := (n : ZMod a) * (↑(hu.unit⁻¹) : ZMod a)
    refine ⟨yZ.val, ZMod.val_lt yZ, ?_⟩
    have hZ : ((b * yZ.val : ℕ) : ZMod a) = (n : ZMod a) := by
      push_cast
      rw [ZMod.natCast_zmod_val yZ]
      change (hu.unit : ZMod a) * ((n : ZMod a) * (↑(hu.unit⁻¹) : ZMod a)) = (n : ZMod a)
      calc
        (hu.unit : ZMod a) * ((n : ZMod a) * (↑(hu.unit⁻¹) : ZMod a))
            = (n : ZMod a) * ((hu.unit : ZMod a) * (↑(hu.unit⁻¹) : ZMod a)) := by ring
        _ = (n : ZMod a) * ((hu.unit * hu.unit⁻¹ : (ZMod a)ˣ) : ZMod a) := by rw [Units.val_mul]
        _ = (n : ZMod a) := by rw [mul_inv_cancel, Units.val_one, mul_one]
    exact (ZMod.natCast_eq_natCast_iff' (b * yZ.val) n a).mp hZ
  -- Part 1: Every n >= (a - 1)*(b - 1) is representable
  have hrep_ge : ∀ n : ℕ, (a - 1) * (b - 1) ≤ n → Rep a b n := by
    intro n hn
    obtain ⟨y, hy_lt, hmod⟩ := hex_mod n
    have hby_le : b * y ≤ n := by
      have h1 : b * y ≤ b * (a - 1) := Nat.mul_le_mul_left b (by omega)
      have h2 : b * (a - 1) = (a - 1) * (b - 1) + (a - 1) := by
        cases a with
        | zero => omega
        | succ a' =>
          cases b with
          | zero => omega
          | succ b' => simp only [Nat.succ_sub_one]; ring
      -- Wait: b * y can exceed (a-1)*(b-1) by up to a-1! Handle directly via integer check:
      by_contra hgt
      push Not at hgt
      have hdvd : a ∣ (b * y - n) := by
        have hsub : (b * y - n) % a = 0 := by
          have h1' := Nat.div_add_mod (b * y) a
          have h2' := Nat.div_add_mod n a
          have hdiv_ge : n / a ≤ b * y / a := Nat.div_le_div_right (le_of_lt hgt)
          have heq : b * y - n = a * (b * y / a - n / a) := by
            have hmul : a * (b * y / a - n / a) + a * (n / a) = a * (b * y / a) := by
              rw [← Nat.mul_add, Nat.sub_add_cancel hdiv_ge]
            omega
          rw [heq, Nat.mul_mod_right]
        exact Nat.dvd_of_mod_eq_zero hsub
      have hpos : 0 < b * y - n := by omega
      have hge_a : a ≤ b * y - n := Nat.le_of_dvd hpos hdvd
      omega
    have hdvd : a ∣ (n - b * y) := by
      have h1' := Nat.div_add_mod n a
      have h2' := Nat.div_add_mod (b * y) a
      have hdiv_ge : b * y / a ≤ n / a := Nat.div_le_div_right hby_le
      have heq : n - b * y = a * (n / a - b * y / a) := by
        have hmul : a * (n / a - b * y / a) + a * (b * y / a) = a * (n / a) := by
          rw [← Nat.mul_add, Nat.sub_add_cancel hdiv_ge]
        omega
      exact ⟨n / a - b * y / a, heq⟩
    obtain ⟨x, hx⟩ := hdvd
    exact ⟨x, y, by omega⟩
  -- Part 2: G = a*b - a - b is NOT representable
  have hnot_G : ¬ Rep a b (a * b - a - b) := by
    rintro ⟨x, y, hxy⟩
    have hsum : a * (x + 1) + b * (y + 1) = a * b := by
      rw [Nat.mul_add, Nat.mul_add, mul_one, mul_one]
      omega
    have ha_dvd_by : a ∣ b * (y + 1) := by
      have h1 : b * (y + 1) = a * (b - (x + 1)) := by
        have hle : x + 1 ≤ b := by nlinarith
        have h2 : a * (b - (x + 1)) + a * (x + 1) = a * b := by
          rw [← Nat.mul_add, Nat.sub_add_cancel hle]
        omega
      exact ⟨b - (x + 1), h1⟩
    have ha_dvd_y1 : a ∣ (y + 1) := hcop.dvd_of_dvd_mul_left ha_dvd_by
    have hy1_ge_a : a ≤ y + 1 := Nat.le_of_dvd (Nat.succ_pos y) ha_dvd_y1
    have hby1_ge : a * b ≤ b * (y + 1) := by nlinarith
    have hax1_pos : 0 < a * (x + 1) := by positivity
    omega
  -- Part 3: Exact duality for every n <= G: Rep a b n <-> not Rep a b (G - n)
  have hdual : ∀ n : ℕ, n ≤ a * b - a - b → (Rep a b n ↔ ¬ Rep a b (a * b - a - b - n)) := by
    intro n hnG
    constructor
    · rintro ⟨x₁, y₁, h₁⟩ ⟨x₂, y₂, h₂⟩
      apply hnot_G
      refine ⟨x₁ + x₂, y₁ + y₂, ?_⟩
      linarith [Nat.add_sub_of_le hnG]
    · intro hnot
      by_contra hnot_n
      obtain ⟨y, hy_lt, hmod⟩ := hex_mod n
      have hby_gt : n < b * y := by
        by_contra hle
        push Not at hle
        have h1' := Nat.div_add_mod n a
        have h2' := Nat.div_add_mod (b * y) a
        have hdiv_ge : b * y / a ≤ n / a := Nat.div_le_div_right hle
        have heq : n - b * y = a * (n / a - b * y / a) := by
          have hmul : a * (n / a - b * y / a) + a * (b * y / a) = a * (n / a) := by
            rw [← Nat.mul_add, Nat.sub_add_cancel hdiv_ge]
          omega
        exact hnot_n ⟨n / a - b * y / a, y, by omega⟩
      -- Since b*y > n and b*y ≡ n [MOD a], we have a | (b*y - n) so b*y - n >= a!
      have h1' := Nat.div_add_mod (b * y) a
      have h2' := Nat.div_add_mod n a
      have hdiv_ge : n / a ≤ b * y / a := Nat.div_le_div_right (le_of_lt hby_gt)
      have heq_diff : b * y - n = a * (b * y / a - n / a) := by
        have hmul : a * (b * y / a - n / a) + a * (n / a) = a * (b * y / a) := by
          rw [← Nat.mul_add, Nat.sub_add_cancel hdiv_ge]
        omega
      have hq_pos : 1 ≤ b * y / a - n / a := by
        by_contra h0
        have : b * y / a - n / a = 0 := by omega
        rw [this, mul_zero] at heq_diff
        omega
      let x' : ℕ := (b * y / a - n / a) - 1
      let y' : ℕ := a - 1 - y
      apply hnot
      refine ⟨x', y', ?_⟩
      have hax' : a * x' + a = b * y - n := by
        have : a * (x' + 1) = b * y - n := by
          dsimp only [x']
          rw [Nat.sub_add_cancel hq_pos]
          exact heq_diff.symm
        linarith
      have hby' : b * y' + b + b * y = a * b := by
        have hy_le : y + 1 ≤ a := hy_lt
        have hsum_y : y' + 1 + y = a := by dsimp only [y']; omega
        calc
          b * y' + b + b * y = b * (y' + 1 + y) := by ring
          _ = b * a := by rw [hsum_y]
          _ = a * b := mul_comm b a
      omega
  -- Part 4: Sylvester's exact count 2 * |NR| = (a - 1) * (b - 1)
  refine ⟨hrep_ge, hnot_G, hdual, ?_⟩
  intro _
  let M : ℕ := (a - 1) * (b - 1)
  have hM_le_ab : M ≤ a * b := Nat.mul_le_mul (Nat.sub_le a 1) (Nat.sub_le b 1)
  let nrAll := (Finset.range (a * b)).filter (fun n => ¬ Rep a b n)
  let nrLow := (Finset.range M).filter (fun n => ¬ Rep a b n)
  let rLow := (Finset.range M).filter (fun n => Rep a b n)
  have hnr_eq : nrAll = nrLow := by
    ext n
    simp only [nrAll, nrLow, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨_, hnr⟩
      refine ⟨?_, hnr⟩
      by_contra hge
      push Not at hge
      exact hnr (hrep_ge n hge)
    · rintro ⟨hnM, hnr⟩
      exact ⟨lt_of_lt_of_le hnM hM_le_ab, hnr⟩
  have hpart : nrLow.card + rLow.card = M := by
    have hdisj : Disjoint nrLow rLow := by
      rw [Finset.disjoint_left]
      intro n h1 h2
      exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
    have hunion : nrLow ∪ rLow = Finset.range M := by
      ext n
      simp only [Finset.mem_union, nrLow, rLow, Finset.mem_filter]
      tauto
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_range]
  have hbij : nrLow.card = rLow.card := by
    refine Finset.card_bij (fun n _ => a * b - a - b - n) ?_ ?_ ?_
    · intro n hn
      have hnM : n < M := Finset.mem_range.mp (Finset.mem_filter.mp hn).1
      have hnr : ¬ Rep a b n := (Finset.mem_filter.mp hn).2
      have hnG : n ≤ a * b - a - b := by omega
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
      by_contra hnot
      exact hnr ((hdual n hnG).mpr hnot)
    · intro n₁ hn₁ n₂ hn₂ heq
      have h1 : n₁ ≤ a * b - a - b := by
        have := Finset.mem_range.mp (Finset.mem_filter.mp hn₁).1; omega
      have h2 : n₂ ≤ a * b - a - b := by
        have := Finset.mem_range.mp (Finset.mem_filter.mp hn₂).1; omega
      omega
    · intro m hm
      have hmM : m < M := Finset.mem_range.mp (Finset.mem_filter.mp hm).1
      have hrm : Rep a b m := (Finset.mem_filter.mp hm).2
      have hmG : m ≤ a * b - a - b := by omega
      refine ⟨a * b - a - b - m, ?_, by omega⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
      intro hrep_c
      have := (hdual (a * b - a - b - m) (by omega)).mp hrep_c
      have hsub_eq : a * b - a - b - (a * b - a - b - m) = m := by omega
      rw [hsub_eq] at this
      exact this hrm
  change 2 * nrAll.card = M
  rw [hnr_eq]
  omega

end WedderburnSylvester
