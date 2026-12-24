import Mathlib

/-!
# T-7785 (D-08): Complete 2-Descent Rank-0 Proof on `E_1 : y^2 = x^3 - x`
# and Fermat's Right Triangle Theorem (`n = 1` is not congruent)

Standalone Lean 4 + Mathlib formalization proving:
1. Fermat's infinite descent: neither `a^4 + b^4 = c^2` nor `x^4 - y^4 = z^2` has nonzero integer solutions.
2. Complete 2-descent classification of `E_1(Q)` (`y^2 = x^3 - x`) and its 2-isogenous dual
   `E'_1(Q)` (`Y^2 = X^3 + 4X`) directly on Mathlib's `WeierstrassCurve.Affine.Point`:
   - `E_1(Q) = {O, (0,0), (1,0), (-1,0)}`, exact cardinality 4, rank 0, `E_1(Q) ≃+ ZMod 2 × ZMod 2`.
   - `E'_1(Q) = {O, (0,0), (2,4), (2,-4)}`, exact cardinality 4, via the dual 2-isogeny `E'_1 -> E_1`.
   - Exact 2-descent square-class images on `E_1` and `E'_1`.
3. Exact congruent-number bijection between rational right triangles of area `n > 0` and points on
   `E_n : y^2 = x^3 - n^2 x` (both the two-sided `Equiv` with `{x > n, y > 0}` and the doubling map
   `((c/2)^2, c(a^2 - b^2)/8) = 2 • P`), plus `IsCongruent n ↔ ∃ P : E_n(Q), 2 • P ≠ 0`.
4. Fermat's Right Triangle Theorem: `n = 1` (and every nonzero rational/integer square) is not congruent.
-/

namespace FermatRightTriangle

open WeierstrassCurve WeierstrassCurve.Affine

/-! ### Part 1: Elementary Coprime-Square & Primitive Pythagorean Triple Lemmas, Fermat Infinite Descent -/

lemma nat_sq_of_mul_sq_coprime {a b k : ℕ} (hcop : Nat.Coprime a b) (hmul : a * b = k ^ 2) :
    ∃ u v : ℕ, a = u ^ 2 ∧ b = v ^ 2 := by
  by_cases ha0 : a = 0
  · subst ha0; simp at hcop; subst hcop; exact ⟨0, 1, by ring, by ring⟩
  by_cases hb0 : b = 0
  · subst hb0; simp at hcop; subst hcop; exact ⟨1, 0, by ring, by ring⟩
  have hk0 : k ≠ 0 := fun h0 => by subst h0; simp [ha0, hb0] at hmul
  have heven : ∀ {x y : ℕ}, x ≠ 0 → y ≠ 0 → Nat.Coprime x y → x * y = k ^ 2 →
      ∀ p : ℕ, p.Prime → Even (x.factorization p) := by
    intro x y hx hy hxy hxyk p hp
    have hfac : x.factorization p + y.factorization p = 2 * k.factorization p := by
      have h1 := congrArg (fun n => n.factorization p) hxyk
      rw [Nat.factorization_mul hx hy, Finsupp.add_apply, Nat.factorization_pow,
        Finsupp.smul_apply, smul_eq_mul] at h1
      exact h1
    by_cases hyf : y.factorization p = 0
    · rw [hyf, add_zero] at hfac; exact ⟨k.factorization p, by omega⟩
    · have hpy : p ∣ y := by
        have := (hp.pow_dvd_iff_le_factorization hy).mpr (show 1 ≤ y.factorization p by omega)
        simpa using this
      have hxf : x.factorization p = 0 := by
        by_contra hxn
        have hpx : p ∣ x := by
          have := (hp.pow_dvd_iff_le_factorization hx).mpr (show 1 ≤ x.factorization p by omega)
          simpa using this
        exact hp.not_dvd_one (hxy.gcd_eq_one ▸ Nat.dvd_gcd hpx hpy)
      rw [hxf]; exact ⟨0, rfl⟩
  obtain ⟨u, hu⟩ := (Nat.isSquare_iff_even_factorization (n := a)).mpr (heven ha0 hb0 hcop hmul)
  obtain ⟨v, hv⟩ := (Nat.isSquare_iff_even_factorization (n := b)).mpr
    (heven hb0 ha0 hcop.symm (by rw [mul_comm]; exact hmul))
  exact ⟨u, v, by rw [hu, sq], by rw [hv, sq]⟩

lemma nat_sq_mod_four (n : ℕ) : n ^ 2 % 4 = 0 ∨ n ^ 2 % 4 = 1 := by
  have h := Nat.div_add_mod n 2
  rcases (show n % 2 = 0 ∨ n % 2 = 1 by omega) with h0 | h1
  · left; obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k := ⟨n / 2, by omega⟩
    rw [show (2 * k) ^ 2 = 4 * k ^ 2 by ring]; omega
  · right; obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 1 := ⟨n / 2, by omega⟩
    rw [show (2 * k + 1) ^ 2 = 4 * (k ^ 2 + k) + 1 by ring]; omega

lemma odd_sq_mod_four {n : ℕ} (hn : n % 2 = 1) : n ^ 2 % 4 = 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 1 := ⟨n / 2, by omega⟩
  rw [show (2 * k + 1) ^ 2 = 4 * (k ^ 2 + k) + 1 by ring]; omega

lemma even_sq_mod_four {n : ℕ} (hn : n % 2 = 0) : n ^ 2 % 4 = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k := ⟨n / 2, by omega⟩
  rw [show (2 * k) ^ 2 = 4 * k ^ 2 by ring]; omega

lemma not_both_odd_of_pyth {a b c : ℕ} (h : a ^ 2 + b ^ 2 = c ^ 2) :
    ¬ (a % 2 = 1 ∧ b % 2 = 1) := by
  rintro ⟨ha, hb⟩
  have hsum : (a ^ 2 + b ^ 2) % 4 = 2 := by
    rw [Nat.add_mod, odd_sq_mod_four ha, odd_sq_mod_four hb]
  rw [h] at hsum
  rcases nat_sq_mod_four c with hc | hc <;> omega

lemma primitive_pythagorean_triple {a b c : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hcop : Nat.Coprime a b) (hbeven : 2 ∣ b) (hpyth : a ^ 2 + b ^ 2 = c ^ 2) :
    ∃ m n : ℕ, 0 < n ∧ n < m ∧ Nat.Coprime m n ∧
      a + n ^ 2 = m ^ 2 ∧ b = 2 * m * n ∧ c = m ^ 2 + n ^ 2 := by
  have ha_odd : a % 2 = 1 := by
    by_contra hne
    have h2a : 2 ∣ a := by omega
    exact absurd (Nat.dvd_gcd h2a hbeven) (by rw [hcop.gcd_eq_one]; decide)
  have hc_gt_a : a < c := by nlinarith
  have hc_odd : c % 2 = 1 := by
    have h1 : (a ^ 2 + b ^ 2) % 4 = 1 := by
      rw [Nat.add_mod, odd_sq_mod_four ha_odd, even_sq_mod_four (by omega)]
    rw [hpyth] at h1
    by_contra hne
    have := even_sq_mod_four (n := c) (by omega)
    omega
  obtain ⟨b', hb'⟩ := hbeven
  obtain ⟨u, hu⟩ : ∃ u, c - a = 2 * u := ⟨(c - a) / 2, by omega⟩
  obtain ⟨v, hv⟩ : ∃ v, c + a = 2 * v := ⟨(c + a) / 2, by omega⟩
  have hu_pos : 0 < u := by omega
  have hv_pos : 0 < v := by omega
  have hca_cop : Nat.Coprime a c := by
    rw [Nat.coprime_iff_gcd_eq_one]; apply Nat.eq_one_of_dvd_one
    set d := Nat.gcd a c
    have hd_b2 : d ∣ b ^ 2 := by
      have hd_a2 : d ∣ a ^ 2 := dvd_trans (Nat.gcd_dvd_left a c) (dvd_pow_self a (by decide))
      have hd_c2 : d ∣ c ^ 2 := dvd_trans (Nat.gcd_dvd_right a c) (dvd_pow_self c (by decide))
      have hsub : b ^ 2 = c ^ 2 - a ^ 2 := by omega
      rw [hsub]; exact Nat.dvd_sub hd_c2 hd_a2
    have hcop_ab2 : Nat.Coprime a (b ^ 2) := hcop.pow_right 2
    rw [← hcop_ab2.gcd_eq_one]; exact Nat.dvd_gcd (Nat.gcd_dvd_left a c) hd_b2
  have huv_cop : Nat.Coprime u v := by
    rw [Nat.coprime_iff_gcd_eq_one]; apply Nat.eq_one_of_dvd_one
    set d := Nat.gcd u v
    have hdu : d ∣ u := Nat.gcd_dvd_left u v
    have hdv : d ∣ v := Nat.gcd_dvd_right u v
    have hdc : d ∣ c := by rw [show c = v + u by omega]; exact dvd_add hdv hdu
    have hda : d ∣ a := by rw [show a = v - u by omega]; exact Nat.dvd_sub hdv hdu
    rw [← hca_cop.gcd_eq_one]; exact Nat.dvd_gcd hda hdc
  have huv_mul : u * v = b' ^ 2 := by
    have h1 : 4 * (u * v) = 4 * b' ^ 2 := by
      have h2 : (c - a) * (c + a) = b ^ 2 := by
        have h3 : (c - a) * (c + a) + a ^ 2 = c ^ 2 := by
          zify [le_of_lt hc_gt_a]; ring
        omega
      rw [hu, hv, hb'] at h2; linarith
    omega
  obtain ⟨n, m, hn_eq, hm_eq⟩ := nat_sq_of_mul_sq_coprime huv_cop huv_mul
  have hn_pos : 0 < n := Nat.pos_of_ne_zero (fun h0 => by subst h0; simp at hn_eq; omega)
  have huv_lt : u < v := by omega
  have hm_gt_n : n < m := by nlinarith only [hn_eq, hm_eq, huv_lt]
  have hmn_cop : Nat.Coprime m n := by
    rw [Nat.coprime_iff_gcd_eq_one]; apply Nat.eq_one_of_dvd_one
    set d := Nat.gcd m n
    have hd_v : d ∣ v := by rw [hm_eq]; exact dvd_trans (Nat.gcd_dvd_left m n) (dvd_pow_self m (by decide))
    have hd_u : d ∣ u := by rw [hn_eq]; exact dvd_trans (Nat.gcd_dvd_right m n) (dvd_pow_self n (by decide))
    rw [← huv_cop.gcd_eq_one]; exact Nat.dvd_gcd hd_u hd_v
  have hb'_eq : b' = m * n := by
    have h1 : b' ^ 2 = (m * n) ^ 2 := by rw [← huv_mul, hn_eq, hm_eq]; ring
    exact (Nat.pow_left_inj (by decide : 2 ≠ 0)).mp h1
  refine ⟨m, n, hn_pos, hm_gt_n, hmn_cop, by omega, by rw [hb', hb'_eq]; ring, by omega⟩

/-- Fermat's infinite descent for `a^4 + b^4 = c^2` over positive naturals. -/
theorem no_pos_pow4_add_pow4_eq_sq :
    ∀ c a b : ℕ, 0 < a → 0 < b → a ^ 4 + b ^ 4 ≠ c ^ 2 := by
  intro c
  induction c using Nat.strong_induction_on with
  | ind c ih =>
    intro a b ha hb heq
    have hc_pos : 0 < c := Nat.pos_of_ne_zero (fun h0 => by subst h0; have := pow_pos ha 4; omega)
    set d := Nat.gcd a b
    have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left b ha
    by_cases hd1 : d = 1
    · have hcop : Nat.Coprime a b := hd1
      have hnot_odd : ¬ (a % 2 = 1 ∧ b % 2 = 1) := by
        intro ⟨ha1, hb1⟩
        have h1 : (a ^ 4 + b ^ 4) % 4 = 2 := by
          rw [Nat.add_mod, show a ^ 4 = (a ^ 2) ^ 2 by ring, show b ^ 4 = (b ^ 2) ^ 2 by ring,
            odd_sq_mod_four (by rw [sq, Nat.mul_mod, ha1]), odd_sq_mod_four (by rw [sq, Nat.mul_mod, hb1])]
        rw [heq] at h1
        rcases nat_sq_mod_four c with hc0 | hc1 <;> omega
      have hstep : ∀ a' b' : ℕ, 0 < a' → 0 < b' → Nat.Coprime a' b' → 2 ∣ b' →
          a' ^ 4 + b' ^ 4 = c ^ 2 → False := by
        intro a' b' ha' hb' hcop' hb2' heq'
        have hpyth1 : (a' ^ 2) ^ 2 + (b' ^ 2) ^ 2 = c ^ 2 := by linarith
        obtain ⟨m, n, hn_pos, hnm, hmn_cop, hamn, hbmn, hcmn⟩ :=
          primitive_pythagorean_triple (pow_pos ha' 2) (pow_pos hb' 2)
            ((hcop'.pow_left 2).pow_right 2) (dvd_pow hb2' (by decide)) hpyth1
        have ha'_odd : a' % 2 = 1 := by
          by_contra hne
          exact absurd (Nat.dvd_gcd (show 2 ∣ a' by omega) hb2') (by rw [hcop'.gcd_eq_one]; decide)
        have hn_even : 2 ∣ n := by
          by_contra hne
          exact not_both_odd_of_pyth hamn ⟨ha'_odd, by omega⟩
        have han_cop : Nat.Coprime a' n := by
          rw [Nat.coprime_iff_gcd_eq_one]; apply Nat.eq_one_of_dvd_one
          set g := Nat.gcd a' n
          have hgm : g ∣ m ^ 2 := by
            rw [← hamn]
            exact dvd_add (dvd_trans (Nat.gcd_dvd_left a' n) (dvd_pow_self a' (by decide)))
              (dvd_trans (Nat.gcd_dvd_right a' n) (dvd_pow_self n (by decide)))
          have hcop_mn2 : Nat.Coprime (m ^ 2) n := hmn_cop.pow_left 2
          rw [← hcop_mn2.gcd_eq_one]; exact Nat.dvd_gcd hgm (Nat.gcd_dvd_right a' n)
        obtain ⟨r, s, hs_pos, hsr, hrs_cop, _, hns, hms⟩ :=
          primitive_pythagorean_triple ha' hn_pos han_cop hn_even hamn
        have hb'_even : 2 ∣ b' := hb2'
        obtain ⟨b'', hb''⟩ := hb'_even
        have hprod : r * s * (r ^ 2 + s ^ 2) = b'' ^ 2 := by
          have h1 : 4 * (r * s * (r ^ 2 + s ^ 2)) = 4 * b'' ^ 2 := by
            have h2 : b' ^ 2 = 2 * m * n := hbmn
            rw [hb'', hms, hns] at h2; linarith
          omega
        have hcop_rs_sum : Nat.Coprime (r * s) (r ^ 2 + s ^ 2) := by
          apply Nat.Coprime.mul_left
          · rw [Nat.coprime_iff_gcd_eq_one]; apply Nat.eq_one_of_dvd_one
            set g := Nat.gcd r (r ^ 2 + s ^ 2)
            have hgs2 : g ∣ s ^ 2 := by
              have hgr2 : g ∣ r ^ 2 := dvd_trans (Nat.gcd_dvd_left _ _) (dvd_pow_self r (by decide))
              rw [show s ^ 2 = (r ^ 2 + s ^ 2) - r ^ 2 by omega]
              exact Nat.dvd_sub (Nat.gcd_dvd_right _ _) hgr2
            rw [← (hrs_cop.pow_right 2).gcd_eq_one]; exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) hgs2
          · rw [Nat.coprime_iff_gcd_eq_one]; apply Nat.eq_one_of_dvd_one
            set g := Nat.gcd s (r ^ 2 + s ^ 2)
            have hgr2 : g ∣ r ^ 2 := by
              have hgs2 : g ∣ s ^ 2 := dvd_trans (Nat.gcd_dvd_left _ _) (dvd_pow_self s (by decide))
              rw [show r ^ 2 = (r ^ 2 + s ^ 2) - s ^ 2 by omega]
              exact Nat.dvd_sub (Nat.gcd_dvd_right _ _) hgs2
            rw [← (hrs_cop.symm.pow_right 2).gcd_eq_one]; exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) hgr2
        obtain ⟨k, w, hk_eq, hw_eq⟩ := nat_sq_of_mul_sq_coprime hcop_rs_sum hprod
        obtain ⟨u, v, hu_eq, hv_eq⟩ := nat_sq_of_mul_sq_coprime hrs_cop hk_eq
        have hu_pos : 0 < u := Nat.pos_of_ne_zero (fun h0 => by subst h0; simp at hu_eq; omega)
        have hv_pos : 0 < v := Nat.pos_of_ne_zero (fun h0 => by subst h0; simp at hv_eq; omega)
        have hw_lt : w < c := by
          have hw_le : w ≤ w ^ 2 := Nat.le_self_pow (by decide) w
          have hm_lt : m < m ^ 2 + n ^ 2 := by nlinarith only [hn_pos, hnm]
          omega
        exact ih w hw_lt u v hu_pos hv_pos (by rw [show u ^ 4 + v ^ 4 = (u ^ 2) ^ 2 + (v ^ 2) ^ 2 by ring, ← hu_eq, ← hv_eq, hw_eq])
      by_cases hb2 : b % 2 = 0
      · exact hstep a b ha hb hcop (by omega) heq
      · have ha2 : a % 2 = 0 := by omega
        exact hstep b a hb ha hcop.symm (by omega) (by linarith)
    · obtain ⟨a', ha'⟩ := Nat.gcd_dvd_left a b
      obtain ⟨b', hb'⟩ := Nat.gcd_dvd_right a b
      have ha'_pos : 0 < a' := Nat.pos_of_ne_zero (fun h0 => by subst h0; simp at ha'; omega)
      have hb'_pos : 0 < b' := Nat.pos_of_ne_zero (fun h0 => by subst h0; simp at hb'; omega)
      have hd2_dvd_c : d ^ 2 ∣ c := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp (by
        have ha'' : a = d * a' := ha'
        have hb'' : b = d * b' := hb'
        refine ⟨a' ^ 4 + b' ^ 4, ?_⟩
        calc c ^ 2 = a ^ 4 + b ^ 4 := heq.symm
          _ = (d * a') ^ 4 + (d * b') ^ 4 := by rw [ha'', hb'']
          _ = (d ^ 2) ^ 2 * (a' ^ 4 + b' ^ 4) := by ring)
      obtain ⟨c', hc'⟩ := hd2_dvd_c
      have hc'_lt : c' < c := by
        have hd_ge2 : 2 ≤ d := by omega
        have hd2_ge4 : 4 ≤ d ^ 2 := by nlinarith only [hd_ge2]
        have hc'_pos : 0 < c' := Nat.pos_of_ne_zero (fun h0 => by subst h0; simp at hc'; omega)
        nlinarith only [hc', hd2_ge4, hc'_pos]
      have heq' : a' ^ 4 + b' ^ 4 = c' ^ 2 := by
        have h1 : d ^ 4 * (a' ^ 4 + b' ^ 4) = d ^ 4 * c' ^ 2 := by
          calc d ^ 4 * (a' ^ 4 + b' ^ 4) = (d * a') ^ 4 + (d * b') ^ 4 := by ring
            _ = a ^ 4 + b ^ 4 := by rw [← ha', ← hb']
            _ = c ^ 2 := heq
            _ = (d ^ 2 * c') ^ 2 := by rw [hc']
            _ = d ^ 4 * c' ^ 2 := by ring
        exact Nat.mul_left_cancel (pow_pos hd_pos 4) h1
      exact ih c' hc'_lt a' b' ha'_pos hb'_pos heq'

/-- Fermat's infinite descent for `x^4 - y^4 = z^2` over positive naturals (`x^4 = y^4 + z^2`). -/
theorem no_pos_pow4_sub_pow4_eq_sq :
    ∀ x y z : ℕ, 0 < y → 0 < z → x ^ 4 ≠ y ^ 4 + z ^ 2 := by
  intro x
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    intro y z hy hz heq
    have hx_gt_y : y < x := by
      have hlt4 : y ^ 4 < x ^ 4 := by nlinarith only [heq, hz]
      by_contra hle; push Not at hle; have := Nat.pow_le_pow_left hle 4; omega
    have hx_pos : 0 < x := by omega
    set d := Nat.gcd x y
    have hd_pos : 0 < d := Nat.gcd_pos_of_pos_left y hx_pos
    by_cases hd1 : d = 1
    · have hcop_xy : Nat.Coprime x y := hd1
      have hcop_yz : Nat.Coprime y z := by
        rw [Nat.coprime_iff_gcd_eq_one]; apply Nat.eq_one_of_dvd_one
        set g := Nat.gcd y z
        have hgx4 : g ∣ x ^ 4 := by
          rw [heq]
          exact dvd_add (dvd_trans (Nat.gcd_dvd_left y z) (dvd_pow_self y (by decide)))
            (dvd_trans (Nat.gcd_dvd_right y z) (dvd_pow_self z (by decide)))
        rw [← (hcop_xy.pow_left 4).gcd_eq_one]; exact Nat.dvd_gcd hgx4 (Nat.gcd_dvd_left y z)
      by_cases hy2 : 2 ∣ y
      · have hx_odd : x % 2 = 1 := by
          by_contra hne
          exact absurd (Nat.dvd_gcd (show 2 ∣ x by omega) hy2) (by rw [hcop_xy.gcd_eq_one]; decide)
        have hpyth1 : z ^ 2 + (y ^ 2) ^ 2 = (x ^ 2) ^ 2 := by linarith
        obtain ⟨m, n, hn_pos, hnm, hmn_cop, hzmn, hym, hxm⟩ :=
          primitive_pythagorean_triple hz (pow_pos hy 2) (hcop_yz.symm.pow_right 2)
            (dvd_pow hy2 (by decide)) hpyth1
        obtain ⟨y', hy'⟩ := hy2
        have hy'_eq : m * n = 2 * y' ^ 2 := by
          have h1 : 2 * (m * n) = 4 * y' ^ 2 := by
            have h2 : y ^ 2 = 2 * m * n := hym
            rw [hy'] at h2; linarith
          omega
        have htwo_dvd_mn : 2 ∣ m ∨ 2 ∣ n := by
          by_contra hne; push Not at hne
          have hm1 : m % 2 = 1 := by omega
          have hn1 : n % 2 = 1 := by omega
          have hodd : (m * n) % 2 = 1 := by rw [Nat.mul_mod, hm1, hn1]
          omega
        have huv : ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ Nat.Coprime (v ^ 2) (2 * u ^ 2) ∧
            (v ^ 2) ^ 2 + (2 * u ^ 2) ^ 2 = x ^ 2 := by
          rcases htwo_dvd_mn with ⟨m', rfl⟩ | ⟨n', rfl⟩
          · have hcop' : Nat.Coprime m' n := by
              rw [Nat.coprime_iff_gcd_eq_one]; apply Nat.eq_one_of_dvd_one
              rw [← hmn_cop.gcd_eq_one]
              exact Nat.dvd_gcd (dvd_mul_of_dvd_right (Nat.gcd_dvd_left m' n) 2) (Nat.gcd_dvd_right m' n)
            have hmul' : m' * n = y' ^ 2 := by linarith
            obtain ⟨u, v, hu, hv⟩ := nat_sq_of_mul_sq_coprime hcop' hmul'
            have hu_pos : 0 < u := Nat.pos_of_ne_zero (fun h0 => by subst h0; simp at hu; omega)
            have hv_pos : 0 < v := Nat.pos_of_ne_zero (fun h0 => by subst h0; simp at hv; omega)
            have hcv : Nat.Coprime (v ^ 2) (2 * u ^ 2) := by rw [← hu, ← hv]; exact hmn_cop.symm
            exact ⟨u, v, hu_pos, hv_pos, hcv, by rw [← hu, ← hv]; linarith⟩
          · have hcop' : Nat.Coprime m n' := by
              rw [Nat.coprime_iff_gcd_eq_one]; apply Nat.eq_one_of_dvd_one
              rw [← hmn_cop.gcd_eq_one]
              exact Nat.dvd_gcd (Nat.gcd_dvd_left m n') (dvd_mul_of_dvd_right (Nat.gcd_dvd_right m n') 2)
            have hmul' : m * n' = y' ^ 2 := by linarith
            obtain ⟨v, u, hv, hu⟩ := nat_sq_of_mul_sq_coprime hcop' hmul'
            have hu_pos : 0 < u := Nat.pos_of_ne_zero (fun h0 => by subst h0; simp at hu; omega)
            have hv_pos : 0 < v := Nat.pos_of_ne_zero (fun h0 => by subst h0; simp at hv; omega)
            have hcv : Nat.Coprime (v ^ 2) (2 * u ^ 2) := by rw [← hu, ← hv]; exact hmn_cop
            exact ⟨u, v, hu_pos, hv_pos, hcv, by rw [← hu, ← hv]; linarith⟩
        obtain ⟨u, v, hu_pos, hv_pos, hcv, hpyth2⟩ := huv
        obtain ⟨p, q, hq_pos, hqp, hpq_cop, hvpq, hupq, hxpq⟩ :=
          primitive_pythagorean_triple (pow_pos hv_pos 2) (by positivity) hcv (dvd_mul_right 2 _) hpyth2
        have hpq_mul : p * q = u ^ 2 := by linarith
        obtain ⟨A, B, hA_eq, hB_eq⟩ := nat_sq_of_mul_sq_coprime hpq_cop hpq_mul
        have hB_pos : 0 < B := Nat.pos_of_ne_zero (fun h0 => by subst h0; simp at hB_eq; omega)
        have hA_lt : A < x := by
          have hA_le : A ≤ A ^ 2 := Nat.le_self_pow (by decide) A
          have hp_lt : p < p ^ 2 + q ^ 2 := by nlinarith only [hq_pos, hqp]
          omega
        exact ih A hA_lt B v hB_pos hv_pos (by
          rw [show A ^ 4 = (A ^ 2) ^ 2 by ring, show B ^ 4 = (B ^ 2) ^ 2 by ring, ← hA_eq, ← hB_eq]; omega)
      · have hy_odd : y % 2 = 1 := by omega
        have hx_odd : x % 2 = 1 := by
          by_contra hne
          have h1 : (y ^ 4 + z ^ 2) % 4 = (1 + z ^ 2 % 4) % 4 := by
            rw [Nat.add_mod, show y ^ 4 = (y ^ 2) ^ 2 by ring, odd_sq_mod_four (by rw [sq, Nat.mul_mod, hy_odd])]
          have h2 : x ^ 4 % 4 = 0 := by
            rw [show x ^ 4 = (x ^ 2) ^ 2 by ring]
            have hx0 : x % 2 = 0 := by omega
            exact even_sq_mod_four (by rw [sq, Nat.mul_mod, hx0])
          rw [← heq, h2] at h1
          rcases nat_sq_mod_four z with hz0 | hz1 <;> omega
        have hz_even : 2 ∣ z := by
          by_contra hne
          have hz1 : z % 2 = 1 := by omega
          have h1 : (y ^ 4 + z ^ 2) % 2 = 0 := by
            rw [Nat.add_mod, Nat.pow_mod y 4 2, Nat.pow_mod z 2 2, hy_odd, hz1]
          have h2 : x ^ 4 % 2 = 1 := by rw [Nat.pow_mod, hx_odd]
          rw [← heq, h2] at h1; omega
        have hpyth1 : (y ^ 2) ^ 2 + z ^ 2 = (x ^ 2) ^ 2 := by linarith
        obtain ⟨m, n, hn_pos, hnm, _, hymn, _, hxm⟩ :=
          primitive_pythagorean_triple (pow_pos hy 2) hz (hcop_yz.pow_left 2) hz_even hpyth1
        have hm_lt : m < x := by nlinarith only [hxm, hn_pos]
        have hmul_eq : m ^ 4 = n ^ 4 + (x * y) ^ 2 := by
          have h1 : m ^ 2 - n ^ 2 = y ^ 2 := by omega
          have h2 : (m ^ 2 + n ^ 2) * (m ^ 2 - n ^ 2) = x ^ 2 * y ^ 2 := by rw [h1, ← hxm]
          zify [show n ^ 2 ≤ m ^ 2 by nlinarith only [hnm]] at h2 ⊢
          linear_combination h2
        exact ih m hm_lt n (x * y) hn_pos (Nat.mul_pos hx_pos hy) hmul_eq
    · obtain ⟨x', hx'⟩ := Nat.gcd_dvd_left x y
      obtain ⟨y', hy'⟩ := Nat.gcd_dvd_right x y
      have hy'_pos : 0 < y' := Nat.pos_of_ne_zero (fun h0 => by subst h0; simp at hy'; omega)
      have hd2_dvd_z : d ^ 2 ∣ z := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp (by
        have hx'' : x = d * x' := hx'
        have hy'' : y = d * y' := hy'
        have hsub : z ^ 2 = x ^ 4 - y ^ 4 := by omega
        refine ⟨x' ^ 4 - y' ^ 4, ?_⟩
        have hle : y' ^ 4 ≤ x' ^ 4 := by
          have h1 : d ^ 4 * y' ^ 4 ≤ d ^ 4 * x' ^ 4 := by
            calc d ^ 4 * y' ^ 4 = (d * y') ^ 4 := by ring
              _ = y ^ 4 := by rw [← hy'']
              _ ≤ x ^ 4 := by omega
              _ = (d * x') ^ 4 := by rw [hx'']
              _ = d ^ 4 * x' ^ 4 := by ring
          exact Nat.le_of_mul_le_mul_left h1 (pow_pos hd_pos 4)
        have hle_d : (d * y') ^ 4 ≤ (d * x') ^ 4 := by rw [← hx'', ← hy'']; omega
        calc z ^ 2 = x ^ 4 - y ^ 4 := hsub
          _ = (d * x') ^ 4 - (d * y') ^ 4 := by rw [hx'', hy'']
          _ = (d ^ 2) ^ 2 * (x' ^ 4 - y' ^ 4) := by zify [hle, hle_d]; ring)
      obtain ⟨z', hz'⟩ := hd2_dvd_z
      have hz'_pos : 0 < z' := Nat.pos_of_ne_zero (fun h0 => by subst h0; simp at hz'; omega)
      have hx'_lt : x' < x := by
        have hd_ge2 : 2 ≤ d := by omega
        have hx'_pos : 0 < x' := Nat.pos_of_ne_zero (fun h0 => by subst h0; simp at hx'; omega)
        nlinarith only [hx', hd_ge2, hx'_pos]
      have heq' : x' ^ 4 = y' ^ 4 + z' ^ 2 := by
        have h1 : d ^ 4 * x' ^ 4 = d ^ 4 * (y' ^ 4 + z' ^ 2) := by
          calc d ^ 4 * x' ^ 4 = (d * x') ^ 4 := by ring
            _ = x ^ 4 := by rw [← hx']
            _ = y ^ 4 + z ^ 2 := heq
            _ = (d * y') ^ 4 + (d ^ 2 * z') ^ 2 := by rw [hy', hz']
            _ = d ^ 4 * (y' ^ 4 + z' ^ 2) := by ring
        exact Nat.mul_left_cancel (pow_pos hd_pos 4) h1
      exact ih x' hx'_lt y' z' hy'_pos hz'_pos heq'

/-- Integer Fermat descent: `a^4 + b^4 = c^2` has no nonzero integer solutions. -/
theorem no_nonzero_pow4_add_pow4_eq_sq {a b c : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) :
    a ^ 4 + b ^ 4 ≠ c ^ 2 := by
  intro heq
  apply no_pos_pow4_add_pow4_eq_sq c.natAbs a.natAbs b.natAbs
    (Int.natAbs_pos.mpr ha) (Int.natAbs_pos.mpr hb)
  have h1 : ((a.natAbs ^ 4 + b.natAbs ^ 4 : ℕ) : ℤ) = ((c.natAbs ^ 2 : ℕ) : ℤ) := by
    simp only [Nat.cast_add, Nat.cast_pow]
    have ha4 : (a.natAbs : ℤ) ^ 4 = a ^ 4 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, Int.natAbs_sq]
    have hb4 : (b.natAbs : ℤ) ^ 4 = b ^ 4 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, Int.natAbs_sq]
    rw [ha4, hb4, Int.natAbs_sq]; exact heq
  exact_mod_cast h1

/-- Integer Fermat descent: `x^4 - y^4 = z^2` has no nonzero integer solutions. -/
theorem no_nonzero_pow4_sub_pow4_eq_sq {x y z : ℤ} (hy : y ≠ 0) (hz : z ≠ 0) :
    x ^ 4 - y ^ 4 ≠ z ^ 2 := by
  intro heq
  apply no_pos_pow4_sub_pow4_eq_sq x.natAbs y.natAbs z.natAbs
    (Int.natAbs_pos.mpr hy) (Int.natAbs_pos.mpr hz)
  have h1 : ((x.natAbs ^ 4 : ℕ) : ℤ) = ((y.natAbs ^ 4 + z.natAbs ^ 2 : ℕ) : ℤ) := by
    simp only [Nat.cast_add, Nat.cast_pow]
    have hx4 : (x.natAbs : ℤ) ^ 4 = x ^ 4 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, Int.natAbs_sq]
    have hy4 : (y.natAbs : ℤ) ^ 4 = y ^ 4 := by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, Int.natAbs_sq]
    rw [hx4, hy4, Int.natAbs_sq]; linarith
  exact_mod_cast h1

/-! ### Part 2: Complete 2-Descent Classification of `E_1(Q)` and `E'_1(Q)` on Mathlib `WeierstrassCurve.Affine.Point` -/

/-- Short Weierstrass congruent-number elliptic curve `E_n : y^2 = x^3 - n^2 x` over `ℚ`. -/
def congruentCurve (n : ℚ) : WeierstrassCurve.Affine ℚ where
  a₁ := 0; a₂ := 0; a₃ := 0; a₄ := -(n ^ 2); a₆ := 0

/-- The `n = 1` congruent-number curve `E_1 : y^2 = x^3 - x`. -/
abbrev E1 : WeierstrassCurve.Affine ℚ := congruentCurve 1

/-- The 2-isogenous dual curve `E'_1 : Y^2 = X^3 + 4X`. -/
def E1Dual : WeierstrassCurve.Affine ℚ where
  a₁ := 0; a₂ := 0; a₃ := 0; a₄ := 4; a₆ := 0

lemma congruentCurve_eq_iff (n x y : ℚ) :
    (congruentCurve n).Equation x y ↔ y ^ 2 = x ^ 3 - n ^ 2 * x := by
  simp only [congruentCurve, Affine.equation_iff]; constructor <;> intro h <;> linear_combination h

lemma e1Dual_eq_iff (x y : ℚ) : E1Dual.Equation x y ↔ y ^ 2 = x ^ 3 + 4 * x := by
  simp only [E1Dual, Affine.equation_iff]; constructor <;> intro h <;> linear_combination h

lemma congruentCurve_negY (n x y : ℚ) : (congruentCurve n).negY x y = -y := by
  simp [congruentCurve, Affine.negY]

lemma pt_ext {W : Affine ℚ} {x1 y1 x2 y2 : ℚ}
    {h1 : W.Nonsingular x1 y1} {h2 : W.Nonsingular x2 y2} (hx : x1 = x2) (hy : y1 = y2) :
    Point.some (W' := W) x1 y1 h1 = Point.some x2 y2 h2 := by subst hx hy; rfl

lemma congruentCurve_nonsingular {n x y : ℚ} (hn : n ≠ 0) (heq : y ^ 2 = x ^ 3 - n ^ 2 * x) :
    (congruentCurve n).Nonsingular x y := by
  rw [Affine.nonsingular_iff]
  refine ⟨(congruentCurve_eq_iff n x y).mpr heq, ?_⟩
  simp only [congruentCurve]; by_contra h; push Not at h; obtain ⟨hx0, hy0⟩ := h
  simp only [zero_mul, sub_zero] at hx0 hy0
  have hy_zero : y = 0 := by linarith
  have hderiv : 3 * x ^ 2 = n ^ 2 := by linarith
  have hcub : x ^ 3 - n ^ 2 * x = 0 := by rw [hy_zero] at heq; linarith
  have h0 : 2 * n ^ 2 * x = 0 := by linear_combination x * hderiv - 3 * hcub
  have hx_zero : x = 0 := (mul_eq_zero.mp h0).resolve_left (mul_ne_zero two_ne_zero (pow_ne_zero 2 hn))
  rw [hx_zero] at hderiv; exact hn (sq_eq_zero_iff.mp (by linarith))

lemma e1Dual_nonsingular {x y : ℚ} (heq : y ^ 2 = x ^ 3 + 4 * x) : E1Dual.Nonsingular x y := by
  rw [Affine.nonsingular_iff]
  refine ⟨(e1Dual_eq_iff x y).mpr heq, ?_⟩
  simp only [E1Dual]; by_contra h; push Not at h; obtain ⟨hx0, _⟩ := h
  have : 3 * x ^ 2 + 4 = 0 := by linarith
  nlinarith [sq_nonneg x]

/-- Lowest-terms denominator law on `y^2 = x^3 + a*x + b` (`a, b : ℤ`). -/
theorem rat_point_denom_sq {a b : ℤ} {x y : ℚ}
    (heq : y ^ 2 = x ^ 3 + (a : ℚ) * x + (b : ℚ)) :
    ∃ t : ℕ, 0 < t ∧ x.den = t ^ 2 ∧ y.den = t ^ 3 := by
  set u := x.num; set v := x.den; set r := y.num; set s := y.den
  rw [← Rat.num_div_den x, ← Rat.num_div_den y] at heq
  have hint : r ^ 2 * (v : ℤ) ^ 3 = (s : ℤ) ^ 2 * (u ^ 3 + a * u * (v : ℤ) ^ 2 + b * (v : ℤ) ^ 3) :=
    Int.cast_injective (α := ℚ) (by
      push_cast
      field_simp [Nat.cast_ne_zero.mpr (Nat.ne_of_gt x.pos), Nat.cast_ne_zero.mpr (Nat.ne_of_gt y.pos)] at heq
      linarith)
  have hs2_dvd_v3 : s ^ 2 ∣ v ^ 3 := ((y.reduced.pow_left 2).pow_right 2).symm.dvd_of_dvd_mul_left (by
    simpa [Int.natAbs_mul, Int.natAbs_pow] using Int.natAbs_dvd_natAbs.mpr
      (show ((s ^ 2 : ℕ) : ℤ) ∣ r ^ 2 * (v : ℤ) ^ 3 from ⟨_, by push_cast; exact hint⟩))
  have hcop : Nat.Coprime (u ^ 3 + a * u * (v : ℤ) ^ 2 + b * (v : ℤ) ^ 3).natAbs v := by
    rw [Nat.coprime_iff_gcd_eq_one]; apply Nat.eq_one_of_dvd_one
    set d := Nat.gcd (u ^ 3 + a * u * (v : ℤ) ^ 2 + b * (v : ℤ) ^ 3).natAbs v
    have hdu3 : (d : ℤ) ∣ u ^ 3 := by
      rw [show u ^ 3 = (u ^ 3 + a * u * (v : ℤ) ^ 2 + b * (v : ℤ) ^ 3) -
          (v : ℤ) * (a * u * (v : ℤ) + b * (v : ℤ) ^ 2) by ring]
      exact dvd_sub (Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _))
        (dvd_mul_of_dvd_left (Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)) _)
    rw [← (x.reduced.pow_left 3).gcd_eq_one]
    exact Nat.dvd_gcd (by simpa [Int.natAbs_pow] using Int.natAbs_dvd_natAbs.mpr hdu3) (Nat.gcd_dvd_right _ _)
  have hv3_dvd_s2 : v ^ 3 ∣ s ^ 2 := (hcop.pow_right 3).symm.dvd_of_dvd_mul_right (by
    simpa [Int.natAbs_mul, Int.natAbs_pow] using Int.natAbs_dvd_natAbs.mpr
      (show ((v ^ 3 : ℕ) : ℤ) ∣ (s : ℤ) ^ 2 * (u ^ 3 + a * u * (v : ℤ) ^ 2 + b * (v : ℤ) ^ 3) from
        ⟨r ^ 2, by push_cast; linarith⟩))
  have hs2_eq_v3 : s ^ 2 = v ^ 3 := Nat.dvd_antisymm hs2_dvd_v3 hv3_dvd_s2
  obtain ⟨t, ht⟩ := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp (show v ^ 2 ∣ s ^ 2 by rw [hs2_eq_v3]; exact ⟨v, by ring⟩)
  have hv_eq : v = t ^ 2 := (Nat.mul_left_cancel (pow_pos x.pos 2) (by
    calc v ^ 2 * t ^ 2 = (v * t) ^ 2 := by ring
      _ = v ^ 2 * v := by rw [← ht, hs2_eq_v3]; ring)).symm
  have hs_eq : s = t ^ 3 := by rw [ht, hv_eq]; ring
  have ht_pos : 0 < t := Nat.pos_of_ne_zero (fun ht0 => Nat.ne_of_gt x.pos (show x.den = 0 by change v = 0; rw [hv_eq, ht0]; rfl))
  exact ⟨t, ht_pos, hv_eq, hs_eq⟩

/-- Every rational solution `(x, y)` to `y^2 = x^3 - x` has `y = 0`. -/
theorem e1_eq_implies_y_eq_zero {x y : ℚ} (heq : y ^ 2 = x ^ 3 - x) : y = 0 := by
  by_contra hy
  have heq' : y ^ 2 = x ^ 3 + ((-1 : ℤ) : ℚ) * x + ((0 : ℤ) : ℚ) := by push_cast; linarith
  obtain ⟨t, ht_pos, hxd, hyd⟩ := rat_point_denom_sq heq'
  set u : ℤ := x.num; set r : ℤ := y.num
  have hr_ne : r ≠ 0 := Rat.num_ne_zero.mpr hy
  have hint : r ^ 2 = u * (u ^ 2 - (t : ℤ) ^ 4) := Int.cast_injective (α := ℚ) (by
    have h1 := heq; rw [← Rat.num_div_den x, ← Rat.num_div_den y, hxd, hyd] at h1
    push_cast at h1 ⊢
    field_simp [Nat.cast_ne_zero.mpr (Nat.ne_of_gt ht_pos)] at h1
    linarith)
  have hu_ne : u ≠ 0 := fun h0 => hr_ne (sq_eq_zero_iff.mp (by rw [h0, zero_mul] at hint; exact hint))
  have hut_cop : Nat.Coprime u.natAbs t := by
    rw [Nat.coprime_iff_gcd_eq_one]; apply Nat.eq_one_of_dvd_one
    rw [← x.reduced.gcd_eq_one, hxd]
    exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) (dvd_trans (Nat.gcd_dvd_right _ _) (dvd_pow_self t (by decide)))
  have hfac_cop : Nat.Coprime u.natAbs (u ^ 2 - (t : ℤ) ^ 4).natAbs := by
    rw [Nat.coprime_iff_gcd_eq_one]; apply Nat.eq_one_of_dvd_one
    set d := Nat.gcd u.natAbs (u ^ 2 - (t : ℤ) ^ 4).natAbs
    have hdt4 : (d : ℤ) ∣ (t : ℤ) ^ 4 := by
      rw [show (t : ℤ) ^ 4 = u ^ 2 - (u ^ 2 - (t : ℤ) ^ 4) by ring]
      exact dvd_sub (dvd_trans (Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)) (dvd_pow_self u (by decide)))
        (Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _))
    rw [← (hut_cop.pow_right 4).gcd_eq_one]
    exact Nat.dvd_gcd (Nat.gcd_dvd_left _ _) (by simpa [Int.natAbs_pow] using Int.natAbs_dvd_natAbs.mpr hdt4)
  have hmul_nat : u.natAbs * (u ^ 2 - (t : ℤ) ^ 4).natAbs = r.natAbs ^ 2 := by
    rw [← Int.natAbs_mul, ← hint, Int.natAbs_pow]
  obtain ⟨A, D, hA_eq, hD_eq⟩ := nat_sq_of_mul_sq_coprime hfac_cop hmul_nat
  have hA_pos : 0 < A := Nat.pos_of_ne_zero (fun h0 => by subst h0; simp at hA_eq; exact hu_ne hA_eq)
  have hD_pos : 0 < D := Nat.pos_of_ne_zero (fun h0 => by
    subst h0; simp at hD_eq
    rw [hD_eq, mul_zero] at hint; exact hr_ne (sq_eq_zero_iff.mp hint))
  rcases lt_or_gt_of_ne hu_ne with hu_neg | hu_pos
  · have hsub_neg : u ^ 2 - (t : ℤ) ^ 4 < 0 := by nlinarith only [hint, sq_pos_of_ne_zero hr_ne, hu_neg]
    have hu_sq : u = -((A : ℤ) ^ 2) := by
      have : (u.natAbs : ℤ) = -u := by omega
      have h1 : ((u.natAbs : ℕ) : ℤ) = (A : ℤ) ^ 2 := by exact_mod_cast hA_eq
      linarith
    have hdiff_eq : (t : ℤ) ^ 4 - u ^ 2 = (D : ℤ) ^ 2 := by
      have : ((u ^ 2 - (t : ℤ) ^ 4).natAbs : ℤ) = (t : ℤ) ^ 4 - u ^ 2 := by omega
      have h1 : (((u ^ 2 - (t : ℤ) ^ 4).natAbs : ℕ) : ℤ) = (D : ℤ) ^ 2 := by exact_mod_cast hD_eq
      linarith
    apply no_nonzero_pow4_sub_pow4_eq_sq (x := (t : ℤ)) (y := (A : ℤ)) (z := (D : ℤ))
      (Int.ofNat_ne_zero.mpr (Nat.ne_of_gt hA_pos)) (Int.ofNat_ne_zero.mpr (Nat.ne_of_gt hD_pos))
    rw [hu_sq] at hdiff_eq; linarith
  · have hsub_pos : 0 < u ^ 2 - (t : ℤ) ^ 4 := by nlinarith only [hint, sq_pos_of_ne_zero hr_ne, hu_pos]
    have hu_sq : u = (A : ℤ) ^ 2 := by
      have : (u.natAbs : ℤ) = u := by omega
      have h1 : ((u.natAbs : ℕ) : ℤ) = (A : ℤ) ^ 2 := by exact_mod_cast hA_eq
      linarith
    have hdiff_eq : u ^ 2 - (t : ℤ) ^ 4 = (D : ℤ) ^ 2 := by
      have : ((u ^ 2 - (t : ℤ) ^ 4).natAbs : ℤ) = u ^ 2 - (t : ℤ) ^ 4 := by omega
      have h1 : (((u ^ 2 - (t : ℤ) ^ 4).natAbs : ℕ) : ℤ) = (D : ℤ) ^ 2 := by exact_mod_cast hD_eq
      linarith
    apply no_nonzero_pow4_sub_pow4_eq_sq (x := (A : ℤ)) (y := (t : ℤ)) (z := (D : ℤ))
      (Int.ofNat_ne_zero.mpr (Nat.ne_of_gt ht_pos)) (Int.ofNat_ne_zero.mpr (Nat.ne_of_gt hD_pos))
    rw [hu_sq] at hdiff_eq; linarith

def E1_P0 : E1.Point := Point.some 0 0 (congruentCurve_nonsingular one_ne_zero (by norm_num))
def E1_P1 : E1.Point := Point.some 1 0 (congruentCurve_nonsingular one_ne_zero (by norm_num))
def E1_Pm1 : E1.Point := Point.some (-1) 0 (congruentCurve_nonsingular one_ne_zero (by norm_num))

/-- Complete classification of rational points on `E_1 : y^2 = x^3 - x`. -/
theorem e1_point_classification (P : E1.Point) :
    P = 0 ∨ P = E1_P0 ∨ P = E1_P1 ∨ P = E1_Pm1 := by
  cases P with
  | zero => exact Or.inl rfl
  | some x y h =>
    have heq := (congruentCurve_eq_iff 1 x y).mp h.1
    have hy0 : y = 0 := e1_eq_implies_y_eq_zero (by simpa using heq)
    subst hy0
    have hfac : x * (x - 1) * (x + 1) = 0 := by linear_combination -heq
    rcases mul_eq_zero.mp hfac with h1 | h2
    · rcases mul_eq_zero.mp h1 with rfl | hx1
      · exact Or.inr (Or.inl rfl)
      · have : x = 1 := sub_eq_zero.mp hx1; subst this; exact Or.inr (Or.inr (Or.inl rfl))
    · have : x = -1 := by linarith
      subst this; exact Or.inr (Or.inr (Or.inr rfl))

lemma e1_two_nsmul_eq_zero (P : E1.Point) : 2 • P = 0 := by
  rw [two_nsmul]
  rcases e1_point_classification P with rfl | rfl | rfl | rfl
  · exact add_zero 0
  · exact Point.add_of_Y_eq rfl (by rw [congruentCurve_negY]; simp)
  · exact Point.add_of_Y_eq rfl (by rw [congruentCurve_negY]; simp)
  · exact Point.add_of_Y_eq rfl (by rw [congruentCurve_negY]; simp)

lemma e1_P0_add_P1 : E1_P0 + E1_P1 = E1_Pm1 := by
  have hx : (0 : ℚ) ≠ 1 := by norm_num
  rw [E1_P0, E1_P1, Point.add_of_X_ne hx]
  have hax : E1.addX 0 1 (E1.slope 0 1 0 0) = -1 := by simp [Affine.addX, Affine.slope, E1, congruentCurve]
  have hay : E1.addY 0 1 0 (E1.slope 0 1 0 0) = 0 := by
    simp [Affine.addY, Affine.negAddY, Affine.negY, Affine.addX, Affine.slope, E1, congruentCurve]
  exact pt_ext hax hay

lemma e1_P0_add_Pm1 : E1_P0 + E1_Pm1 = E1_P1 := by
  rw [← e1_P0_add_P1, ← add_assoc, ← two_nsmul, e1_two_nsmul_eq_zero, zero_add]

lemma e1_P1_add_Pm1 : E1_P1 + E1_Pm1 = E1_P0 := by
  rw [← e1_P0_add_P1, add_comm E1_P0 E1_P1, ← add_assoc, ← two_nsmul, e1_two_nsmul_eq_zero, zero_add]

lemma e1_distinct_points :
    (0 : E1.Point) ≠ E1_P0 ∧ (0 : E1.Point) ≠ E1_P1 ∧ (0 : E1.Point) ≠ E1_Pm1 ∧
    E1_P0 ≠ E1_P1 ∧ E1_P0 ≠ E1_Pm1 ∧ E1_P1 ≠ E1_Pm1 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h
  · intro h; have := (Point.some.inj h).1; norm_num at this
  · intro h; have := (Point.some.inj h).1; norm_num at this
  · intro h; have := (Point.some.inj h).1; norm_num at this

/-- Explicit group isomorphism `E_1(ℚ) ≃+ ZMod 2 × ZMod 2`. -/
noncomputable def e1AddEquiv : E1.Point ≃+ ZMod 2 × ZMod 2 where
  toFun P :=
    match P with
    | .zero => (0, 0)
    | .some x _ _ => if x = 0 then (1, 0) else if x = 1 then (0, 1) else (1, 1)
  invFun v :=
    if v.1 = 0 then (if v.2 = 0 then 0 else E1_P1)
    else (if v.2 = 0 then E1_P0 else E1_Pm1)
  left_inv P := by
    rcases e1_point_classification P with rfl | rfl | rfl | rfl <;> simp [E1_P0, E1_P1, E1_Pm1]
    norm_num
  right_inv v := by
    rcases v with ⟨a, b⟩
    have hz2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    rcases hz2 a with rfl | rfl <;> rcases hz2 b with rfl | rfl <;>
      simp [E1_P0, E1_P1, E1_Pm1]
    norm_num
  map_add' P Q := by
    have hm1 : (-1 : ℚ) ≠ 1 := by norm_num
    have h11 : (1 : ZMod 2) + 1 = 0 := by decide
    rcases e1_point_classification P with rfl | rfl | rfl | rfl <;>
    rcases e1_point_classification Q with rfl | rfl | rfl | rfl <;>
    simp only [zero_add, add_zero, e1_P0_add_P1, e1_P0_add_Pm1, e1_P1_add_Pm1,
      show E1_P1 + E1_P0 = E1_Pm1 by rw [add_comm, e1_P0_add_P1],
      show E1_Pm1 + E1_P0 = E1_P1 by rw [add_comm, e1_P0_add_Pm1],
      show E1_Pm1 + E1_P1 = E1_P0 by rw [add_comm, e1_P1_add_Pm1],
      show E1_P0 + E1_P0 = 0 by rw [← two_nsmul, e1_two_nsmul_eq_zero],
      show E1_P1 + E1_P1 = 0 by rw [← two_nsmul, e1_two_nsmul_eq_zero],
      show E1_Pm1 + E1_Pm1 = 0 by rw [← two_nsmul, e1_two_nsmul_eq_zero]] <;>
    simp [E1_P0, E1_P1, E1_Pm1, hm1, h11]

/-- Exact cardinality `#E_1(ℚ) = 4` (hence Mordell-Weil rank 0). -/
theorem e1_card_eq_four : Nat.card E1.Point = 4 := by
  rw [Nat.card_congr e1AddEquiv.toEquiv]
  simp [Nat.card_eq_fintype_card]

/-- Dual 2-isogeny `φ̂ : E'_1(ℚ) → E_1(ℚ)` sends `(X, Y)` (`X ≠ 0`) to `(Y^2/(4X^2), Y(X^2-4)/(8X^2))`. -/
lemma e1Dual_isogeny_eq {X Y : ℚ} (hX : X ≠ 0) (heq : Y ^ 2 = X ^ 3 + 4 * X) :
    (Y * (X ^ 2 - 4) / (8 * X ^ 2)) ^ 2 =
      (Y ^ 2 / (4 * X ^ 2)) ^ 3 - (Y ^ 2 / (4 * X ^ 2)) := by
  rw [div_pow, div_pow, mul_pow, heq]; field_simp [hX]; ring

def E1Dual_P0 : E1Dual.Point := Point.some 0 0 (e1Dual_nonsingular (by norm_num))
def E1Dual_P2p : E1Dual.Point := Point.some 2 4 (e1Dual_nonsingular (by norm_num))
def E1Dual_P2m : E1Dual.Point := Point.some 2 (-4) (e1Dual_nonsingular (by norm_num))

/-- Complete classification of rational points on the 2-isogenous curve `E'_1 : Y^2 = X^3 + 4X`. -/
theorem e1Dual_point_classification (P : E1Dual.Point) :
    P = 0 ∨ P = E1Dual_P0 ∨ P = E1Dual_P2p ∨ P = E1Dual_P2m := by
  cases P with
  | zero => exact Or.inl rfl
  | some X Y h =>
    have heq := (e1Dual_eq_iff X Y).mp h.1
    by_cases hX : X = 0
    · subst hX; have hY : Y = 0 := sq_eq_zero_iff.mp (by simpa using heq)
      subst hY; exact Or.inr (Or.inl rfl)
    · have hy0 : Y * (X ^ 2 - 4) / (8 * X ^ 2) = 0 :=
        e1_eq_implies_y_eq_zero (e1Dual_isogeny_eq hX heq)
      have hX_pos : 0 < X := by
        by_contra hle; push Not at hle
        have hlt : X < 0 := lt_of_le_of_ne hle hX
        have hneg : X * (X ^ 2 + 4) < 0 := mul_neg_of_neg_of_pos hlt (by positivity)
        nlinarith [sq_nonneg Y]
      have hY_ne : Y ≠ 0 := fun h0 => by rw [h0] at heq; nlinarith [sq_nonneg X]
      have hnum : Y * (X ^ 2 - 4) = 0 := by
        have := (div_eq_zero_iff.mp hy0).resolve_right (mul_ne_zero (by norm_num) (pow_ne_zero 2 hX))
        exact this
      have hX2 : X ^ 2 = 4 := sub_eq_zero.mp ((mul_eq_zero.mp hnum).resolve_left hY_ne)
      have hX_eq : X = 2 := by nlinarith
      subst hX_eq
      have hY2 : (Y - 4) * (Y + 4) = 0 := by linear_combination heq
      rcases mul_eq_zero.mp hY2 with h4 | hm4
      · have : Y = 4 := sub_eq_zero.mp h4; subst this; exact Or.inr (Or.inr (Or.inl rfl))
      · have : Y = -4 := by linarith
        subst this; exact Or.inr (Or.inr (Or.inr rfl))

/-- Exact 2-descent square-class images: `x`-coordinates of affine points on `E_1` (`x ≠ 0`) lie in
`{1, -1}` (2 classes including `-1` from `(0,0)`), and on `E'_1` (`X ≠ 0`) lie in `{2}` (2 classes
`{1, 2}` including `4 ≡ 1` from `(0,0)`), confirming `2^r = 2 * 2 / 4 = 1`. -/
theorem two_descent_images_rank_zero :
    (∀ x y : ℚ, y ^ 2 = x ^ 3 - x → x = 0 ∨ x = 1 ∨ x = -1) ∧
    (∀ X Y : ℚ, Y ^ 2 = X ^ 3 + 4 * X → X = 0 ∨ X = 2) := by
  refine ⟨fun x y h => ?_, fun X Y h => ?_⟩
  · rcases e1_point_classification (Point.some x y (congruentCurve_nonsingular one_ne_zero (by simpa using h))) with
      h0 | h0 | h1 | hm1
    · cases h0
    · exact Or.inl (Point.some.inj h0).1
    · exact Or.inr (Or.inl (Point.some.inj h1).1)
    · exact Or.inr (Or.inr (Point.some.inj hm1).1)
  · rcases e1Dual_point_classification (Point.some X Y (e1Dual_nonsingular h)) with
      h0 | h0 | h2p | h2m
    · cases h0
    · exact Or.inl (Point.some.inj h0).1
    · exact Or.inr (Point.some.inj h2p).1
    · exact Or.inr (Point.some.inj h2m).1

/-! ### Part 3: Exact Congruent-Number Bijection & Fermat's Right Triangle Theorem -/

/-- A rational right triangle with positive rational legs `a, b`, hypotenuse `c`, and area `n`. -/
@[ext]
structure RatRightTriangle (n : ℚ) where
  a : ℚ
  b : ℚ
  c : ℚ
  ha : 0 < a
  hb : 0 < b
  hc : 0 < c
  hpyth : a ^ 2 + b ^ 2 = c ^ 2
  harea : a * b / 2 = n

/-- `n : ℚ` is a congruent number if it is the area of a rational right triangle. -/
def IsCongruent (n : ℚ) : Prop := Nonempty (RatRightTriangle n)

lemma rat_sq_ne_two (q : ℚ) : q ^ 2 ≠ 2 := by
  intro h
  have h1 : (q.num : ℤ) ^ 2 = 2 * (q.den : ℤ) ^ 2 := Int.cast_injective (α := ℚ) (by
    rw [← Rat.num_div_den q] at h; push_cast at h ⊢
    field_simp [Nat.cast_ne_zero.mpr (Nat.ne_of_gt q.pos)] at h; linarith)
  have h2num : (2 : ℤ) ∣ q.num ^ 2 := ⟨(q.den : ℤ) ^ 2, h1⟩
  have h2n : 2 ∣ q.num.natAbs :=
    Nat.prime_two.dvd_of_dvd_pow (by simpa [Int.natAbs_pow] using Int.natAbs_dvd_natAbs.mpr h2num)
  obtain ⟨k, hk⟩ := h2n
  have h2den : 2 ∣ q.den := Nat.prime_two.dvd_of_dvd_pow (n := 2) (by
    have hnat : q.num.natAbs ^ 2 = 2 * q.den ^ 2 := by
      have : ((q.num.natAbs ^ 2 : ℕ) : ℤ) = ((2 * q.den ^ 2 : ℕ) : ℤ) := by
        simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]; rw [Int.natAbs_sq]; exact h1
      exact_mod_cast this
    rw [hk] at hnat
    exact ⟨k ^ 2, by linarith [show (2 * k) ^ 2 = 4 * k ^ 2 by ring]⟩)
  exact Nat.prime_two.not_dvd_one (q.reduced.gcd_eq_one ▸ Nat.dvd_gcd ⟨k, hk⟩ h2den)

lemma rat_right_triangle_legs_ne {n : ℚ} (T : RatRightTriangle n) : T.a ≠ T.b := by
  intro hab
  apply rat_sq_ne_two (T.c / T.a)
  have ha0 : T.a ≠ 0 := ne_of_gt T.ha
  rw [div_pow, div_eq_iff (pow_ne_zero 2 ha0)]
  have := T.hpyth; rw [hab] at this ⊢; linarith

/-- Exact two-sided bijection between rational right triangles of area `n > 0` and rational points
`(x, y)` on `E_n : y^2 = x^3 - n^2 x` with `x > n` and `y > 0`, via
`(a, b, c) ↦ (n(a+c)/b, 2n^2(a+c)/b^2)` and `(x, y) ↦ ((x^2 - n^2)/y, 2nx/y, (x^2 + n^2)/y)`. -/
def congruentTriangleEquiv (n : ℚ) (hn : 0 < n) :
    RatRightTriangle n ≃ { P : ℚ × ℚ // P.2 ^ 2 = P.1 ^ 3 - n ^ 2 * P.1 ∧ n < P.1 ∧ 0 < P.2 } where
  toFun T := by
    refine ⟨(n * (T.a + T.c) / T.b, 2 * n ^ 2 * (T.a + T.c) / T.b ^ 2), ?_, ?_, ?_⟩
    · have hb0 : T.b ≠ 0 := ne_of_gt T.hb
      have h1 : T.a * T.b = 2 * n := by linarith [T.harea]
      have hsq : (T.a + T.c) ^ 2 - T.b ^ 2 = 2 * T.a * (T.a + T.c) := by linear_combination -T.hpyth
      calc (2 * n ^ 2 * (T.a + T.c) / T.b ^ 2) ^ 2
          = (2 * n * (2 * n)) * n ^ 2 * (T.a + T.c) ^ 2 / T.b ^ 4 := by ring
        _ = (2 * n * (T.a * T.b)) * n ^ 2 * (T.a + T.c) ^ 2 / T.b ^ 4 := by rw [← h1]
        _ = n ^ 3 * (T.a + T.c) * (2 * T.a * (T.a + T.c)) / T.b ^ 3 := by field_simp [hb0]
        _ = n ^ 3 * (T.a + T.c) * ((T.a + T.c) ^ 2 - T.b ^ 2) / T.b ^ 3 := by rw [← hsq]
        _ = (n * (T.a + T.c) / T.b) ^ 3 - n ^ 2 * (n * (T.a + T.c) / T.b) := by field_simp [hb0]
    · have hcb : T.b < T.c := by nlinarith [T.hb, T.hc, T.hpyth, sq_pos_of_pos T.ha]
      rw [lt_div_iff₀ T.hb]; nlinarith [T.ha]
    · exact div_pos (mul_pos (mul_pos two_pos (pow_pos hn 2)) (add_pos T.ha T.hc)) (pow_pos T.hb 2)
  invFun P := by
    rcases P with ⟨⟨x, y⟩, heq, hxn, hy0⟩
    dsimp only at heq hxn hy0
    have hx_pos : 0 < x := lt_trans hn hxn
    have hx2_gt : n ^ 2 < x ^ 2 := by nlinarith
    refine ⟨(x ^ 2 - n ^ 2) / y, 2 * n * x / y, (x ^ 2 + n ^ 2) / y,
      div_pos (sub_pos.mpr hx2_gt) hy0, div_pos (mul_pos (mul_pos two_pos hn) hx_pos) hy0,
      div_pos (by positivity) hy0, ?_, ?_⟩
    · field_simp [ne_of_gt hy0]; ring
    · field_simp [ne_of_gt hy0]; linear_combination -heq
  left_inv T := by
    ext
    · have hb0 : T.b ≠ 0 := ne_of_gt T.hb
      have hn0 : n ≠ 0 := ne_of_gt hn
      have hac0 : T.a + T.c ≠ 0 := ne_of_gt (add_pos T.ha T.hc)
      simp only []
      field_simp [hb0, hn0, hac0]
      linear_combination -T.hpyth
    · have hb0 : T.b ≠ 0 := ne_of_gt T.hb
      have hn0 : n ≠ 0 := ne_of_gt hn
      have hac0 : T.a + T.c ≠ 0 := ne_of_gt (add_pos T.ha T.hc)
      simp only []
      field_simp [hb0, hn0, hac0]
    · have hb0 : T.b ≠ 0 := ne_of_gt T.hb
      have hn0 : n ≠ 0 := ne_of_gt hn
      have hac0 : T.a + T.c ≠ 0 := ne_of_gt (add_pos T.ha T.hc)
      simp only []
      field_simp [hb0, hn0, hac0]
      linear_combination T.hpyth
  right_inv P := by
    rcases P with ⟨⟨x, y⟩, heq, hxn, hy0⟩
    have hn0 : n ≠ 0 := ne_of_gt hn
    have hx0 : x ≠ 0 := ne_of_gt (lt_trans hn hxn)
    have hy_ne : y ≠ 0 := ne_of_gt hy0
    apply Subtype.ext; apply Prod.ext
    · simp only []; field_simp [hn0, hx0, hy_ne]; ring
    · simp only []; field_simp [hn0, hx0, hy_ne]; ring

/-- The classical doubling formula `x_d = (c/2)^2`, `y_d = c(a^2 - b^2)/8` maps every rational
right triangle `T` of area `n > 0` to a point on `E_n` with `y_d ≠ 0`, and coincides with `2 • P`
on `(congruentCurve n).Point` where `P` is the image of `T` under `congruentTriangleEquiv`. -/
theorem congruent_double_formula {n : ℚ} (hn : 0 < n) (T : RatRightTriangle n) :
    let x_d := (T.c / 2) ^ 2
    let y_d := T.c * (T.a ^ 2 - T.b ^ 2) / 8
    y_d ^ 2 = x_d ^ 3 - n ^ 2 * x_d ∧ y_d ≠ 0 ∧
    let Pxy := (congruentTriangleEquiv n hn T).1
    let hP := congruentCurve_nonsingular (ne_of_gt hn) (congruentTriangleEquiv n hn T).2.1
    2 • (Point.some (W' := congruentCurve n) Pxy.1 Pxy.2 hP) =
      Point.some x_d y_d (congruentCurve_nonsingular (ne_of_gt hn) (by
        have h1 : T.a * T.b = 2 * n := by linarith [T.harea]
        dsimp only [x_d, y_d]
        linear_combination (T.c ^ 2 / 64 * (T.a ^ 2 + T.b ^ 2 + T.c ^ 2)) * T.hpyth -
          (T.c ^ 2 / 16 * (T.a * T.b + 2 * n)) * h1)) := by
  have h1 : T.a * T.b = 2 * n := by linarith [T.harea]
  have heqd : (T.c * (T.a ^ 2 - T.b ^ 2) / 8) ^ 2 = ((T.c / 2) ^ 2) ^ 3 - n ^ 2 * (T.c / 2) ^ 2 := by
    linear_combination (T.c ^ 2 / 64 * (T.a ^ 2 + T.b ^ 2 + T.c ^ 2)) * T.hpyth -
      (T.c ^ 2 / 16 * (T.a * T.b + 2 * n)) * h1
  have hyd_ne : T.c * (T.a ^ 2 - T.b ^ 2) / 8 ≠ 0 := by
    intro h0
    have hmul : T.c * ((T.a - T.b) * (T.a + T.b)) = 0 := by linarith
    rcases mul_eq_zero.mp hmul with hc0 | hab
    · exact ne_of_gt T.hc hc0
    · rcases mul_eq_zero.mp hab with hdiff | hsum
      · exact rat_right_triangle_legs_ne T (sub_eq_zero.mp hdiff)
      · linarith [T.ha, T.hb]
  refine ⟨heqd, hyd_ne, ?_⟩
  set Pxy := (congruentTriangleEquiv n hn T).1
  set x := Pxy.1
  set y := Pxy.2
  have hy_pos : 0 < y := (congruentTriangleEquiv n hn T).2.2.2
  have hy_ne : y ≠ 0 := ne_of_gt hy_pos
  have hyn : y ≠ (congruentCurve n).negY x y := by rw [congruentCurve_negY]; intro h; linarith
  change 2 • Point.some (W' := congruentCurve n) x y _ =
    Point.some ((T.c / 2) ^ 2) (T.c * (T.a ^ 2 - T.b ^ 2) / 8) _
  rw [two_nsmul, Point.add_of_Y_ne hyn]
  have hsl : (congruentCurve n).slope x x y y = (3 * x ^ 2 - n ^ 2) / (2 * y) := by
    rw [Affine.slope_of_Y_ne rfl hyn, congruentCurve_negY]
    simp only [congruentCurve]; congr 1 <;> ring
  have heq_xy : y ^ 2 = x ^ 3 - n ^ 2 * x := (congruentTriangleEquiv n hn T).2.1
  have hinv := (congruentTriangleEquiv n hn).left_inv T
  have ha_eq : T.a = (x ^ 2 - n ^ 2) / y := (congrArg RatRightTriangle.a hinv).symm
  have hb_eq : T.b = 2 * n * x / y := (congrArg RatRightTriangle.b hinv).symm
  have hc_eq : T.c = (x ^ 2 + n ^ 2) / y := (congrArg RatRightTriangle.c hinv).symm
  have hax : (congruentCurve n).addX x x ((congruentCurve n).slope x x y y) = (T.c / 2) ^ 2 := by
    rw [hsl, hc_eq]; simp only [Affine.addX, congruentCurve]
    field_simp [hy_ne]; linear_combination -8 * x * heq_xy
  have hay : (congruentCurve n).addY x x y ((congruentCurve n).slope x x y y) =
      T.c * (T.a ^ 2 - T.b ^ 2) / 8 := by
    simp only [Affine.addY, Affine.negAddY, congruentCurve_negY]
    rw [hax, hsl, ha_eq, hb_eq, hc_eq]
    have hnum : -(3 * x ^ 2 - n ^ 2) * ((x ^ 2 + n ^ 2) ^ 2 - 4 * x * y ^ 2) - 8 * (y ^ 2) ^ 2 =
        (x ^ 2 + n ^ 2) * ((x ^ 2 - n ^ 2) ^ 2 - (2 * n * x) ^ 2) := by
      rw [heq_xy]; ring
    calc -((3 * x ^ 2 - n ^ 2) / (2 * y) * (((x ^ 2 + n ^ 2) / y / 2) ^ 2 - x) + y)
        = (-(3 * x ^ 2 - n ^ 2) * ((x ^ 2 + n ^ 2) ^ 2 - 4 * x * y ^ 2) - 8 * (y ^ 2) ^ 2) / (8 * y ^ 3) := by
          field_simp [hy_ne]; ring
      _ = (x ^ 2 + n ^ 2) * ((x ^ 2 - n ^ 2) ^ 2 - (2 * n * x) ^ 2) / (8 * y ^ 3) := by rw [hnum]
      _ = (x ^ 2 + n ^ 2) / y * (((x ^ 2 - n ^ 2) / y) ^ 2 - (2 * n * x / y) ^ 2) / 8 := by
          field_simp [hy_ne]
  exact pt_ext hax hay

/-- Exact characterization: `n > 0` is congruent iff `E_n : y^2 = x^3 - n^2 x` has a rational point
with `y ≠ 0` (equivalently a point on `(congruentCurve n).Point` with `2 • P ≠ 0`). -/
theorem isCongruent_iff_exists_nonzero_y {n : ℚ} (hn : 0 < n) :
    IsCongruent n ↔ ∃ x y : ℚ, y ^ 2 = x ^ 3 - n ^ 2 * x ∧ y ≠ 0 := by
  constructor
  · rintro ⟨T⟩
    exact ⟨(congruentTriangleEquiv n hn T).1.1, (congruentTriangleEquiv n hn T).1.2,
      (congruentTriangleEquiv n hn T).2.1, ne_of_gt (congruentTriangleEquiv n hn T).2.2.2⟩
  · rintro ⟨x, y, heq, hy⟩
    have hx_ne : x ≠ 0 := fun h0 => hy (sq_eq_zero_iff.mp (by rw [h0] at heq; simpa using heq))
    have hx2_ne : x ^ 2 - n ^ 2 ≠ 0 := fun h0 => hy (sq_eq_zero_iff.mp (by
      have : x ^ 3 - n ^ 2 * x = x * (x ^ 2 - n ^ 2) := by ring
      rw [this, h0, mul_zero] at heq; exact heq))
    have ha_pos : 0 < |(x ^ 2 - n ^ 2) / y| := abs_pos.mpr (div_ne_zero hx2_ne hy)
    have hb_pos : 0 < |2 * n * x / y| := abs_pos.mpr (div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (ne_of_gt hn)) hx_ne) hy)
    have hc_pos : 0 < |(x ^ 2 + n ^ 2) / y| := abs_pos.mpr (div_ne_zero (by positivity) hy)
    refine ⟨⟨|(x ^ 2 - n ^ 2) / y|, |2 * n * x / y|, |(x ^ 2 + n ^ 2) / y|,
      ha_pos, hb_pos, hc_pos, ?_, ?_⟩⟩
    · rw [sq_abs, sq_abs, sq_abs]; field_simp [hy]; ring
    · rw [← abs_mul]
      have hprod : (x ^ 2 - n ^ 2) / y * (2 * n * x / y) = 2 * n := by
        field_simp [hy]; linear_combination -heq
      rw [hprod, abs_of_pos (mul_pos two_pos hn)]; ring

/-- Point-group characterization: `n > 0` is congruent iff `E_n(ℚ)` has a point not of order dividing 2. -/
theorem isCongruent_iff_exists_non_two_torsion {n : ℚ} (hn : 0 < n) :
    IsCongruent n ↔ ∃ P : (congruentCurve n).Point, 2 • P ≠ 0 := by
  rw [isCongruent_iff_exists_nonzero_y hn]
  constructor
  · rintro ⟨x, y, heq, hy⟩
    refine ⟨Point.some x y (congruentCurve_nonsingular (ne_of_gt hn) heq), ?_⟩
    rw [two_nsmul, Point.add_of_Y_ne (by rw [congruentCurve_negY]; intro h; exact hy (by linarith))]
    simp
  · rintro ⟨P, hP⟩
    cases P with
    | zero => exact absurd (nsmul_zero 2) hP
    | some x y h =>
      refine ⟨x, y, (congruentCurve_eq_iff n x y).mp h.1, fun hy0 => hP ?_⟩
      subst hy0; rw [two_nsmul]; exact Point.add_of_Y_eq rfl (by rw [congruentCurve_negY]; simp)

/-- **Fermat's Right Triangle Theorem**: `n = 1` is not a congruent number. -/
theorem not_isCongruent_one : ¬ IsCongruent 1 := by
  rw [isCongruent_iff_exists_non_two_torsion one_pos]
  rintro ⟨P, hP⟩
  exact hP (e1_two_nsmul_eq_zero P)

/-- No nonzero rational square `s^2` is a congruent number. -/
theorem not_isCongruent_sq {s : ℚ} (hs : s ≠ 0) : ¬ IsCongruent (s ^ 2) := by
  rintro ⟨T⟩
  apply not_isCongruent_one
  have hs_pos : 0 < |s| := abs_pos.mpr hs
  refine ⟨⟨T.a / |s|, T.b / |s|, T.c / |s|, div_pos T.ha hs_pos, div_pos T.hb hs_pos, div_pos T.hc hs_pos, ?_, ?_⟩⟩
  · field_simp [ne_of_gt hs_pos]; exact T.hpyth
  · rw [div_mul_div_comm, ← sq, sq_abs]
    field_simp [hs]; linarith [T.harea]

/-- Classical integer form of Fermat's Right Triangle Theorem: no integer right triangle has square area. -/
theorem no_int_right_triangle_sq_area {a b c s : ℕ} (ha : 0 < a) (hb : 0 < b)
    (hpyth : a ^ 2 + b ^ 2 = c ^ 2) : a * b ≠ 2 * s ^ 2 := by
  intro harea
  have hs_pos : 0 < s := Nat.pos_of_ne_zero (fun h0 => by subst h0; simp at harea; omega)
  have hc_pos : 0 < c := Nat.pos_of_ne_zero (fun h0 => by subst h0; simp at hpyth; omega)
  apply not_isCongruent_sq (s := (s : ℚ)) (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hs_pos))
  refine ⟨⟨(a : ℚ), (b : ℚ), (c : ℚ), Nat.cast_pos.mpr ha, Nat.cast_pos.mpr hb, Nat.cast_pos.mpr hc_pos, ?_, ?_⟩⟩
  · exact_mod_cast hpyth
  · have hq : (a : ℚ) * (b : ℚ) = 2 * (s : ℚ) ^ 2 := by exact_mod_cast harea
    linarith

end FermatRightTriangle
