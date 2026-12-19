import Mathlib
open Finset
noncomputable def mu (A : ℕ) : Finset ℂ :=
  if h : A = 0 then ∅ else by
    letI : NeZero A := ⟨h⟩
    letI : Fintype (rootsOfUnity A ℂ) := Fintype.ofFinite _
    exact Finset.univ.image (fun z : rootsOfUnity A ℂ => ((z : ℂˣ) : ℂ))
noncomputable def omega : ℂ := Complex.exp (2 * Real.pi * Complex.I / 3)
theorem omega_primitive : IsPrimitiveRoot omega 3 :=
  Complex.isPrimitiveRoot_exp 3 (by norm_num)
theorem omega_quad : omega ^ 2 + omega + 1 = 0 := by
  have hfac : (omega - 1) * (omega ^ 2 + omega + 1) = 0 := by
    linear_combination omega_primitive.pow_eq_one
  exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr (omega_primitive.ne_one (by norm_num)))
theorem omega_sq_mul_omega : omega ^ 2 * omega = 1 := by
  rw [← pow_succ]
  norm_num [omega_primitive.pow_eq_one]
theorem inv_omega_sq : (omega ^ 2)⁻¹ = omega :=
  inv_eq_of_mul_eq_one_right omega_sq_mul_omega
theorem inv_omega : omega⁻¹ = omega ^ 2 := by
  apply inv_eq_of_mul_eq_one_right
  rw [mul_comm]
  exact omega_sq_mul_omega
theorem omega_sq_eq_inv : omega ^ 2 = omega⁻¹ :=
  (inv_omega).symm
theorem omega_sq_ne_omega : omega ^ 2 ≠ omega := by
  intro h
  have h' : omega ^ 2 = omega ^ 1 := by simpa using h
  have := omega_primitive.pow_inj (i := 2) (j := 1) (by norm_num) (by norm_num) h'
  norm_num at this
theorem mem_mu (A : ℕ) (hA : 1 ≤ A) (z : ℂ) : z ∈ mu A ↔ z ^ A = 1 := by
  classical
  have hA0 : A ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one hA)
  letI : NeZero A := ⟨hA0⟩
  letI : Fintype (rootsOfUnity A ℂ) := Fintype.ofFinite _
  rw [mu, dif_neg hA0]
  constructor
  · intro hz
    rw [Finset.mem_image] at hz
    rcases hz with ⟨u, hu, rfl⟩
    have h := (mem_rootsOfUnity' A (u : ℂˣ)).mp u.2
    simpa using h
  · intro hz
    have hz0 : z ≠ 0 := by
      intro h0
      rw [h0, zero_pow hA0] at hz
      norm_num at hz
    let w : ℂˣ := Units.mk0 z hz0
    have hw : w ∈ rootsOfUnity A ℂ := by
      rw [mem_rootsOfUnity']
      simpa [w] using hz
    refine Finset.mem_image.mpr ⟨⟨w, hw⟩, Finset.mem_univ _, ?_⟩
    rfl
theorem card_mu (A : ℕ) (hA : 1 ≤ A) : (mu A).card = A := by
  classical
  have hA0 : A ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one hA)
  letI : NeZero A := ⟨hA0⟩
  letI : Fintype (rootsOfUnity A ℂ) := Fintype.ofFinite _
  rw [mu, dif_neg hA0, Finset.card_image_of_injective]
  · rw [Finset.card_univ, ← Nat.card_eq_fintype_card, Complex.card_rootsOfUnity A]
  · intro x y h
    exact Subtype.ext (Units.ext h)
theorem mul_mem_mu (A : ℕ) (hA : 1 ≤ A) {x y : ℂ} (hx : x ∈ mu A) (hy : y ∈ mu A) :
    x * y ∈ mu A := by
  rw [mem_mu A hA] at hx hy ⊢
  rw [mul_pow, hx, hy, mul_one]
theorem inv_mem_mu (A : ℕ) (hA : 1 ≤ A) {x : ℂ} (hx : x ∈ mu A) : x⁻¹ ∈ mu A := by
  rw [mem_mu A hA] at hx ⊢
  rw [inv_pow, hx, inv_one]
theorem one_mem_mu (A : ℕ) (hA : 1 ≤ A) : (1 : ℂ) ∈ mu A := by
  rw [mem_mu A hA, one_pow]
theorem neg_one_mem_mu (A : ℕ) (hA : 1 ≤ A) : (-1 : ℂ) ∈ mu A ↔ Even A := by
  rw [mem_mu A hA]
  constructor
  · intro h
    by_contra hne
    have ho : Odd A := Nat.not_even_iff_odd.mp hne
    rw [ho.neg_one_pow] at h
    norm_num at h
  · intro he
    exact he.neg_one_pow
def close2 (u v : ℂ) : Prop := v * u = 1 ∧ 1 + v = 0
theorem close2_iff (u v : ℂ) : close2 u v ↔ u = -1 ∧ v = -1 := by
  unfold close2
  constructor
  · rintro ⟨h1, h2⟩
    have hv : v = -1 := by linear_combination h2
    have hu : u = -1 := by
      rw [hv] at h1
      linear_combination -h1
    exact ⟨hu, hv⟩
  · rintro ⟨rfl, rfl⟩
    norm_num
noncomputable def close2pairs (A : ℕ) : Finset (ℂ × ℂ) := by
  classical
  exact ((mu A).product (mu A)).filter (fun p => close2 p.1 p.2)
theorem mem_close2pairs (A : ℕ) (u v : ℂ) :
    (u, v) ∈ close2pairs A ↔ u ∈ mu A ∧ v ∈ mu A ∧ close2 u v := by
  classical
  unfold close2pairs
  simp [Finset.mem_filter, Finset.mem_product]
  tauto
theorem close2pairs_eq (A : ℕ) (hA : 1 ≤ A) :
    close2pairs A = if Even A then {((-1 : ℂ), (-1 : ℂ))} else ∅ := by
  classical
  by_cases he : Even A
  · have hneg : (-1 : ℂ) ∈ mu A := (neg_one_mem_mu A hA).mpr he
    rw [if_pos he, Finset.ext_iff]
    rintro ⟨u, v⟩
    rw [mem_close2pairs, Finset.mem_singleton, Prod.mk.injEq, close2_iff]
    constructor
    · rintro ⟨hu, hv, hu1, hv1⟩
      exact ⟨hu1, hv1⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨hneg, hneg, rfl, rfl⟩
  · have hneg : (-1 : ℂ) ∉ mu A := by
      rw [neg_one_mem_mu A hA]
      exact he
    rw [if_neg he, Finset.ext_iff]
    rintro ⟨u, v⟩
    simp only [mem_close2pairs, close2_iff, Finset.notMem_empty, iff_false, not_and]
    intro hu hv hu1 hv1
    exact hneg (hu1 ▸ hu)
theorem card_close2pairs (A : ℕ) (hA : 1 ≤ A) :
    (close2pairs A).card = if Even A then 1 else 0 := by
  rw [close2pairs_eq A hA]
  split_ifs <;> simp
theorem close2_counts :
    (close2pairs 2).card = 1 ∧ (mu 2).card ^ 2 = 4 ∧
    (close2pairs 4).card = 1 ∧ (mu 4).card ^ 2 = 16 ∧
    (close2pairs 6).card = 1 ∧ (mu 6).card ^ 2 = 36 ∧
    (close2pairs 3).card = 0 ∧ (mu 3).card ^ 2 = 9 := by
  norm_num [card_close2pairs, card_mu]
def close3 (u1 u2 : ℂ) : Prop := u2 * (u1 + 1) + 1 = 0
theorem normalized_three {x y : ℂ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (h : x + y + 1 = 0) :
    (x = omega ∧ y = omega ^ 2) ∨ (x = omega ^ 2 ∧ y = omega) := by
  have hx0 : x ≠ 0 := by
    intro h0
    rw [h0] at hx
    norm_num at hx
  have hy_eq : y = -1 - x := by linear_combination h
  have hxc : x * starRingEnd ℂ x = 1 := by rw [Complex.mul_conj', hx]; norm_num
  have hyc : y * starRingEnd ℂ y = 1 := by rw [Complex.mul_conj', hy]; norm_num
  have hcy : starRingEnd ℂ y = -1 - starRingEnd ℂ x := by rw [hy_eq]; simp
  have h2 : (-1 - x) * (-1 - starRingEnd ℂ x) = 1 := by simpa [hy_eq, hcy] using hyc
  have hsum : x + starRingEnd ℂ x + 1 = 0 := by linear_combination h2 - hxc
  have hquad : x ^ 2 + x + 1 = 0 := by linear_combination x * hsum - hxc
  have hx3 : x ^ 3 = 1 := by linear_combination (x - 1) * hquad
  rcases omega_primitive.eq_pow_of_pow_eq_one hx3 with ⟨i, hi, hxi⟩
  interval_cases i
  · exfalso
    rw [pow_zero] at hxi
    rw [← hxi] at hquad
    norm_num at hquad
  · left
    have hxeq : x = omega := by simpa using hxi.symm
    constructor
    · exact hxeq
    · rw [hy_eq, hxeq]
      linear_combination -omega_quad
  · right
    have hxeq : x = omega ^ 2 := by simpa using hxi.symm
    constructor
    · exact hxeq
    · rw [hy_eq, hxeq]
      linear_combination -omega_quad
theorem three_unit_vanishing {a b c : ℂ} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hc : ‖c‖ = 1)
    (h : a + b + c = 0) :
    ({a, b, c} : Finset ℂ) = {c, c * omega, c * omega ^ 2} := by
  have hc0 : c ≠ 0 := by
    intro h0
    rw [h0] at hc
    norm_num at hc
  have hx : ‖a / c‖ = 1 := by rw [norm_div, ha, hc]; norm_num
  have hy : ‖b / c‖ = 1 := by rw [norm_div, hb, hc]; norm_num
  have hsum : a / c + b / c + 1 = 0 := by
    field_simp [hc0]
    linear_combination h
  rcases normalized_three hx hy hsum with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have ha' : a = c * omega := by
      rw [← h1]
      field_simp [hc0]
    have hb' : b = c * omega ^ 2 := by
      rw [← h2]
      field_simp [hc0]
    subst ha'
    subst hb'
    ext t
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
  · have ha' : a = c * omega ^ 2 := by
      rw [← h1]
      field_simp [hc0]
    have hb' : b = c * omega := by
      rw [← h2]
      field_simp [hc0]
    subst ha'
    subst hb'
    ext t
    simp only [Finset.mem_insert, Finset.mem_singleton]
    tauto
theorem omega_mem_mu (A : ℕ) (hA : 1 ≤ A) : omega ∈ mu A ↔ 3 ∣ A := by
  rw [mem_mu A hA]
  exact omega_primitive.pow_eq_one_iff_dvd A
theorem omega_sq_mem_mu (A : ℕ) (hA : 1 ≤ A) : omega ^ 2 ∈ mu A ↔ 3 ∣ A := by
  rw [omega_sq_eq_inv]
  constructor
  · intro h
    have hw : omega ∈ mu A := by
      have := inv_mem_mu A hA h
      rwa [inv_inv] at this
    exact (omega_mem_mu A hA).mp hw
  · intro h
    have hw : omega ∈ mu A := (omega_mem_mu A hA).mpr h
    exact inv_mem_mu A hA hw
theorem close3_iff_mu (A : ℕ) (hA : 1 ≤ A) {u1 u2 : ℂ}
    (hu1 : u1 ∈ mu A) (hu2 : u2 ∈ mu A) :
    close3 u1 u2 ↔ (u1 = omega ∧ u2 = omega) ∨ (u1 = omega ^ 2 ∧ u2 = omega ^ 2) := by
  have hA0 : A ≠ 0 := Nat.ne_of_gt (lt_of_lt_of_le Nat.zero_lt_one hA)
  have n1 : ‖u1‖ = 1 := Complex.norm_eq_one_of_pow_eq_one ((mem_mu A hA u1).mp hu1) hA0
  have n2 : ‖u2‖ = 1 := Complex.norm_eq_one_of_pow_eq_one ((mem_mu A hA u2).mp hu2) hA0
  have hu20 : u2 ≠ 0 := by
    intro h0
    rw [h0] at n2
    norm_num at n2
  constructor
  · intro hc
    have hsum : u1 + u2⁻¹ + 1 = 0 := by
      unfold close3 at hc
      field_simp [hu20]
      linear_combination hc
    have ninv : ‖u2⁻¹‖ = 1 := by rw [norm_inv, n2]; norm_num
    rcases normalized_three n1 ninv hsum with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · left
      refine ⟨h1, ?_⟩
      have hinv := congrArg (fun z : ℂ => z⁻¹) h2
      rw [inv_inv, inv_omega_sq] at hinv
      exact hinv
    · right
      refine ⟨h1, ?_⟩
      have hinv := congrArg (fun z : ℂ => z⁻¹) h2
      rw [inv_inv, inv_omega] at hinv
      exact hinv
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · unfold close3
      linear_combination omega_quad
    · unfold close3
      have h4 : omega ^ 4 = omega := by
        calc
          omega ^ 4 = omega * omega ^ 3 := by ring
          _ = omega := by rw [omega_primitive.pow_eq_one, mul_one]
      rw [show omega ^ 2 * (omega ^ 2 + 1) + 1 = omega ^ 4 + omega ^ 2 + 1 by ring, h4]
      linear_combination omega_quad
noncomputable def close3pairs (A : ℕ) : Finset (ℂ × ℂ) := by
  classical
  exact ((mu A).product (mu A)).filter (fun p => close3 p.1 p.2)
theorem mem_close3pairs (A : ℕ) (u v : ℂ) :
    (u, v) ∈ close3pairs A ↔ u ∈ mu A ∧ v ∈ mu A ∧ close3 u v := by
  classical
  unfold close3pairs
  simp [Finset.mem_filter, Finset.mem_product]
  tauto
theorem close3pairs_eq (A : ℕ) (hA : 1 ≤ A) :
    close3pairs A = if 3 ∣ A then {((omega, omega) : ℂ × ℂ), (omega ^ 2, omega ^ 2)} else ∅ := by
  classical
  by_cases h3 : 3 ∣ A
  · have hw : omega ∈ mu A := (omega_mem_mu A hA).mpr h3
    have hw2 : omega ^ 2 ∈ mu A := (omega_sq_mem_mu A hA).mpr h3
    rw [if_pos h3, Finset.ext_iff]
    rintro ⟨u, v⟩
    rw [mem_close3pairs]
    constructor
    · rintro ⟨hu, hv, hc⟩
      have := (close3_iff_mu A hA hu hv).mp hc
      simpa only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] using this
    · intro hmem
      simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hmem
      rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hw, hw, (close3_iff_mu A hA hw hw).mpr (Or.inl ⟨rfl, rfl⟩)⟩
      · exact ⟨hw2, hw2, (close3_iff_mu A hA hw2 hw2).mpr (Or.inr ⟨rfl, rfl⟩)⟩
  · have hwn : omega ∉ mu A := by rwa [omega_mem_mu A hA]
    have hw2n : omega ^ 2 ∉ mu A := by rwa [omega_sq_mem_mu A hA]
    rw [if_neg h3, Finset.ext_iff]
    rintro ⟨u, v⟩
    simp only [mem_close3pairs, Finset.notMem_empty, iff_false, not_and]
    intro hu hv hc
    rcases (close3_iff_mu A hA hu hv).mp hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hwn hu
    · exact hw2n hu
theorem close3_counts :
    (close3pairs 3).card = 2 ∧ (mu 3).card ^ 2 = 9 ∧
    (close3pairs 6).card = 2 ∧ (mu 6).card ^ 2 = 36 ∧
    (close3pairs 2).card = 0 ∧ (close3pairs 4).card = 0 := by
  have hne : ((omega, omega) : ℂ × ℂ) ≠ (omega ^ 2, omega ^ 2) := by
    intro h
    exact omega_sq_ne_omega (congrArg Prod.fst h).symm
  norm_num [close3pairs_eq, card_mu, Finset.card_pair hne]
noncomputable def haz2 (A J : ℕ) : ℝ :=
  (if Even A then (1 : ℝ) else 0) / ((A : ℝ) * (J : ℝ))
noncomputable def haz3 (A J : ℕ) : ℝ :=
  (if 3 ∣ A then (2 : ℝ) else 0) / ((A : ℝ) ^ 2 * (J : ℝ) ^ 2)
theorem haz2_even (m J : ℕ) (hm : 1 ≤ m) (hJ : 0 < J) :
    haz2 (2 * m) J = 1 / (((2 * m : ℕ) : ℝ) * (J : ℝ)) := by
  have he : Even (2 * m) := ⟨m, by ring⟩
  unfold haz2
  rw [if_pos he]
theorem haz2_two (J : ℕ) (hJ : 0 < J) : haz2 2 J = 1 / (2 * (J : ℝ)) := by
  unfold haz2
  rw [if_pos (by norm_num : Even 2)]
  norm_num
theorem haz2_four (J : ℕ) (hJ : 0 < J) : haz2 4 J = 1 / (4 * (J : ℝ)) := by
  unfold haz2
  rw [if_pos (by norm_num : Even 4)]
  norm_num
theorem haz2_six (J : ℕ) (hJ : 0 < J) : haz2 6 J = 1 / (6 * (J : ℝ)) := by
  unfold haz2
  rw [if_pos (by norm_num : Even 6)]
  norm_num
theorem haz3_three (J : ℕ) (hJ : 0 < J) : haz3 3 J = 2 / (9 * (J : ℝ) ^ 2) := by
  have hJ0 : (J : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hJ
  unfold haz3
  rw [if_pos (by norm_num : (3 : ℕ) ∣ 3)]
  push_cast
  field_simp [hJ0]
  ring
theorem haz3_six (J : ℕ) (hJ : 0 < J) : haz3 6 J = 2 / (36 * (J : ℝ) ^ 2) := by
  have hJ0 : (J : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hJ
  unfold haz3
  rw [if_pos (by norm_num : (3 : ℕ) ∣ 6)]
  push_cast
  field_simp [hJ0]
  ring
theorem haz3_six_eq (J : ℕ) (hJ : 0 < J) : haz3 6 J = 1 / (18 * (J : ℝ) ^ 2) := by
  have hJ0 : (J : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hJ
  rw [haz3_six J hJ]
  field_simp [hJ0]
  ring
theorem haz3_six_lt_haz2_six (J : ℕ) (hJ : 1 < J) : haz3 6 J < haz2 6 J := by
  have hJ0 : 0 < J := by omega
  have hJr0 : (0 : ℝ) < (J : ℝ) := by exact_mod_cast hJ0
  have hJr1 : (1 : ℝ) < (J : ℝ) := by exact_mod_cast hJ
  have hJne : (J : ℝ) ≠ 0 := ne_of_gt hJr0
  rw [haz3_six_eq J hJ0, haz2_six J hJ0]
  field_simp [hJne]
  nlinarith
theorem hazard_corollaries (J : ℕ) (hJ : 1 < J) :
    haz2 2 J = 1 / (2 * (J : ℝ)) ∧ haz2 4 J = 1 / (4 * (J : ℝ)) ∧
    haz2 6 J = 1 / (6 * (J : ℝ)) ∧ haz3 3 J = 2 / (9 * (J : ℝ) ^ 2) ∧
    haz3 6 J = 2 / (36 * (J : ℝ) ^ 2) ∧ haz3 6 J = 1 / (18 * (J : ℝ) ^ 2) ∧
    haz3 6 J < haz2 6 J := by
  have hJ0 : 0 < J := by omega
  exact ⟨haz2_two J hJ0, haz2_four J hJ0, haz2_six J hJ0, haz3_three J hJ0,
    haz3_six J hJ0, haz3_six_eq J hJ0, haz3_six_lt_haz2_six J hJ⟩
theorem card_close3pairs (A : ℕ) (hA : 1 ≤ A) :
    (close3pairs A).card = if 3 ∣ A then 2 else 0 := by
  have hne : ((omega, omega) : ℂ × ℂ) ≠ (omega ^ 2, omega ^ 2) := by
    intro h
    exact omega_sq_ne_omega (congrArg Prod.fst h).symm
  rw [close3pairs_eq A hA]
  split_ifs
  · exact Finset.card_pair hne
  · simp
