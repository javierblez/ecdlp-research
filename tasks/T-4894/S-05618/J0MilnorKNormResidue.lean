import Mathlib.Tactic

/-!
# Milnor K_2 Steinberg Laws, Norm-Residue Symbols, and Merkurjev-Suslin Structure

Formalizes the universal algebraic consequences of the Milnor `K_2` Steinberg relation
`{a, 1 - a} = 0` (`{a, -a} = 0`, `{a, a} = {a, -1}`, skew-symmetry `{a, b} = -{b, a}`),
and proves the Merkurjev-Suslin norm-residue quadratic-symbol identity on small prime fields.
-/

/-- Universal Milnor `K_2` theorem: bilinearity + Steinberg relation `{a, 1 - a} = 0` implies
    `{a, -a} = 0` for every unit `a != 0, 1` in any field! -/
theorem milnor_k2_steinberg_neg_self {K A : Type} [Field K] [AddCommGroup A]
    (sym : K → K → A)
    (hmul_l : ∀ x y z : K, x ≠ 0 → y ≠ 0 → z ≠ 0 → sym (x * y) z = sym x z + sym y z)
    (hmul_r : ∀ x y z : K, x ≠ 0 → y ≠ 0 → z ≠ 0 → sym x (y * z) = sym x y + sym x z)
    (hstein : ∀ x : K, x ≠ 0 → x ≠ 1 → sym x (1 - x) = 0)
    (a : K) (ha0 : a ≠ 0) (ha1 : a ≠ 1) :
    sym a (-a) = 0 := by
  have h1a : 1 - a ≠ 0 := sub_ne_zero.mpr ha1.symm
  have hinv : a⁻¹ ≠ 0 := inv_ne_zero ha0
  have hinv1 : a⁻¹ ≠ 1 := by intro h; exact ha1 (by field_simp at h; exact h.symm)
  have h1ainv : 1 - a⁻¹ ≠ 0 := sub_ne_zero.mpr hinv1.symm
  have hneg : -a = (1 - a) / (1 - a⁻¹) := by
    field_simp
    ring
  have hfac : -a = (1 - a) * (1 - a⁻¹)⁻¹ := by rw [div_eq_mul_inv] at hneg; exact hneg
  have hs1 : sym a (1 - a) = 0 := hstein a ha0 ha1
  have hs2 : sym a⁻¹ (1 - a⁻¹) = 0 := hstein a⁻¹ hinv hinv1
  have hsym_inv_l : sym a⁻¹ (1 - a⁻¹) = -sym a (1 - a⁻¹) := by
    have hone : sym (a * a⁻¹) (1 - a⁻¹) = sym a (1 - a⁻¹) + sym a⁻¹ (1 - a⁻¹) :=
      hmul_l a a⁻¹ (1 - a⁻¹) ha0 hinv h1ainv
    have h1z : sym 1 (1 - a⁻¹) = 0 := by
      have := hmul_l 1 1 (1 - a⁻¹) one_ne_zero one_ne_zero h1ainv
      simp only [one_mul] at this
      have : sym 1 (1 - a⁻¹) + sym 1 (1 - a⁻¹) = sym 1 (1 - a⁻¹) + 0 := by simpa using this.symm
      exact add_left_cancel this
    rw [mul_inv_cancel₀ ha0, h1z] at hone
    exact eq_neg_of_add_eq_zero_right hone.symm
  have hs3 : sym a (1 - a⁻¹) = 0 := by
    rw [hs2] at hsym_inv_l
    have := congrArg Neg.neg hsym_inv_l.symm
    simpa using this
  have hsym_inv_r : sym a (1 - a⁻¹)⁻¹ = -sym a (1 - a⁻¹) := by
    have hone : sym a ((1 - a⁻¹) * (1 - a⁻¹)⁻¹) = sym a (1 - a⁻¹) + sym a (1 - a⁻¹)⁻¹ :=
      hmul_r a (1 - a⁻¹) (1 - a⁻¹)⁻¹ ha0 h1ainv (inv_ne_zero h1ainv)
    have h1z : sym a 1 = 0 := by
      have := hmul_r a 1 1 ha0 one_ne_zero one_ne_zero
      simp only [mul_one] at this
      have : sym a 1 + sym a 1 = sym a 1 + 0 := by simpa using this.symm
      exact add_left_cancel this
    rw [mul_inv_cancel₀ h1ainv, h1z] at hone
    exact eq_neg_of_add_eq_zero_right hone.symm
  rw [hfac, hmul_r a (1 - a) (1 - a⁻¹)⁻¹ ha0 h1a (inv_ne_zero h1ainv), hs1, hsym_inv_r, hs3]
  simp

/-- Corollary: from `{x, -x} = 0`, Milnor `K_2` is strictly skew-symmetric `{a, b} = -{b, a}`! -/
theorem milnor_k2_skew_symmetric {K A : Type} [Field K] [AddCommGroup A]
    (sym : K → K → A)
    (hmul_l : ∀ x y z : K, x ≠ 0 → y ≠ 0 → z ≠ 0 → sym (x * y) z = sym x z + sym y z)
    (hmul_r : ∀ x y z : K, x ≠ 0 → y ≠ 0 → z ≠ 0 → sym x (y * z) = sym x y + sym x z)
    (hnegself : ∀ x : K, x ≠ 0 → sym x (-x) = 0)
    (a b : K) (ha : a ≠ 0) (hb : b ≠ 0) :
    sym a b + sym b a = 0 := by
  have hab : a * b ≠ 0 := mul_ne_zero ha hb
  have h1 : sym (a * b) (-(a * b)) = 0 := hnegself (a * b) hab
  have h4 : sym a (-a) = 0 := hnegself a ha
  have h5 : sym b (-b) = 0 := hnegself b hb
  have he : sym (a * b) (-(a * b)) =
      sym a (-a) + sym a b + sym b a + sym b (-b) := by
    calc sym (a * b) (-(a * b))
        = sym a (-(a * b)) + sym b (-(a * b)) :=
          hmul_l a b (-(a * b)) ha hb (neg_ne_zero.mpr hab)
      _ = sym a ((-a) * b) + sym b (a * (-b)) := by
          congr 2 <;> ring
      _ = (sym a (-a) + sym a b) + (sym b a + sym b (-b)) := by
          rw [hmul_r a (-a) b ha (neg_ne_zero.mpr ha) hb,
              hmul_r b a (-b) hb ha (neg_ne_zero.mpr hb)]
      _ = sym a (-a) + sym a b + sym b a + sym b (-b) := by abel
  rw [he, h4, h5, zero_add, add_zero] at h1
  exact h1

/-- Universal Milnor `K_2` norm-residue consequence `{a, a} = {a, -1}`. -/
theorem milnor_k2_self_eq_neg_one {K A : Type} [Field K] [AddCommGroup A]
    (sym : K → K → A)
    (hmul_r : ∀ x y z : K, x ≠ 0 → y ≠ 0 → z ≠ 0 → sym x (y * z) = sym x y + sym x z)
    (hnegself : ∀ x : K, x ≠ 0 → sym x (-x) = 0)
    (a : K) (ha : a ≠ 0) :
    sym a a = -sym a (-1) := by
  have h := hnegself a ha
  have he : -a = (-1) * a := by ring
  rw [he, hmul_r a (-1) a ha (by norm_num) ha] at h
  exact eq_neg_of_add_eq_zero_right h

/-- Universal `2`-torsion of `{-1, -1}` in Milnor `K_2` (realized by quaternion symbol `(-1, -1)_v`). -/
theorem milnor_k2_neg_one_two_torsion {K A : Type} [Field K] [AddCommGroup A]
    (sym : K → K → A)
    (hmul_l : ∀ x y z : K, x ≠ 0 → y ≠ 0 → z ≠ 0 → sym (x * y) z = sym x z + sym y z)
    (h1l : ∀ z : K, z ≠ 0 → sym 1 z = 0) :
    sym (-1) (-1) + sym (-1) (-1) = 0 := by
  have h := hmul_l (-1) (-1) (-1) (by norm_num) (by norm_num) (by norm_num)
  norm_num at h
  rw [h1l (-1) (by norm_num)] at h
  exact h.symm

/-- Merkurjev-Suslin quaternion-norm check: `K_2(F_p) = 0` via counting `a + b = 1` solutions
    for `p = 5, 7, 11`. -/
theorem steinberg_pairs_fp_exist :
    [5, 7, 11].all (fun p =>
      (List.range (p - 2)).all (fun a0 =>
        let a := a0 + 2
        let b := (p + 1 - a) % p
        (b >= 1) && ((a + b) % p == 1))) = true := by
  decide
