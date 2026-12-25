import Mathlib.Tactic

/-!
# T-9119 (`R1050`): Finite-Field Formalization of the Trace-of-Frobenius Invariant `I(E)`

Machine-checked Lean 4 formalization over arbitrary finite fields `[Field F] [Fintype F]`
with `(2 : F) ≠ 0`, establishing:
1. Exact partition of `F` into strict QR, root (`zeroSet`), and NQR x-coordinates for
   `y^2 = x^3 + a*x + b`, plus elementary field proof that `card(zeroSet) ≤ 3`.
2. Exact fiberwise curve-order formula `curveOrder a b = 1 + 2 * card(qrSet) + card(zeroSet)`
   and exact rational relations between `I_strict(E)`, `I_incl(E)`, group order `h`,
   and Frobenius trace `t_E = |F| + 1 - h`.
3. Exact quadratic twist complement laws (`#E + #E_tw = 2|F| + 2`, `t_tw = -t`,
   `I(E) + I(E_tw) + N_0/|F| = 1`) and 2-torsion parity.
4. Unconditional & Hasse-conditional lower/upper bounds, strict monotonicity in `h`,
   and monotonicity in field size `p = |F|`.

Finite-field algebraic formalization only; makes no ECDLP speedup or security claim.
-/

namespace ECDLP.R1050

section FiniteFieldCurve

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Right-hand side of short Weierstrass curve `y^2 = x^3 + a*x + b`. -/
def evalRHS (a b x : F) : F :=
  x ^ 3 + a * x + b

/-- Strict quadratic-residue x-coordinates: `x^3 + a*x + b` is a nonzero square in `F`. -/
noncomputable def qrSet (a b : F) : Finset F := by
  classical
  exact Finset.univ.filter (fun x => evalRHS a b x ≠ 0 ∧ IsSquare (evalRHS a b x))

/-- 2-torsion root x-coordinates: `x^3 + a*x + b = 0`. -/
def zeroSet (a b : F) : Finset F :=
  Finset.univ.filter (fun x => evalRHS a b x = 0)

/-- Non-square x-coordinates: `x^3 + a*x + b` is not a square in `F`. -/
noncomputable def nqrSet (a b : F) : Finset F := by
  classical
  exact Finset.univ.filter (fun x => ¬ IsSquare (evalRHS a b x))

/-- Affine rational points `{(x, y) ∈ F × F : y^2 = x^3 + a*x + b}`. -/
def affinePts (a b : F) : Finset (F × F) :=
  Finset.univ.filter (fun P => P.2 ^ 2 = evalRHS a b P.1)

/-- Group order `#E(F) = 1 + #affinePts(a, b)` (adding the point at infinity `O`). -/
def curveOrder (a b : F) : ℕ :=
  1 + (affinePts a b).card

/-- Trace of Frobenius `t_E = |F| + 1 - #E(F)`. -/
def frobeniusTrace (a b : F) : ℤ :=
  (Fintype.card F : ℤ) + 1 - (curveOrder a b : ℤ)

/-- Strict trace-distribution invariant `I_strict(E) = #{x ∈ F : RHS is nonzero QR} / |F|`. -/
noncomputable def invStrict (a b : F) : ℚ :=
  ((qrSet a b).card : ℚ) / (Fintype.card F : ℚ)

/-- Inclusive square-density invariant `I_incl(E) = #{x ∈ F : RHS is a square} / |F|`. -/
noncomputable def invIncl (a b : F) : ℚ :=
  (((qrSet a b).card + (zeroSet a b).card : ℕ) : ℚ) / (Fintype.card F : ℚ)

/-- Theorem 1: Exact partition of `F` into `qrSet`, `zeroSet`, and `nqrSet`. -/
theorem partition_card (a b : F) :
    (qrSet a b).card + (zeroSet a b).card + (nqrSet a b).card = Fintype.card F := by
  classical
  have hd1 : Disjoint (qrSet a b) (zeroSet a b) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [qrSet, zeroSet, Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
    exact hx1.1 hx2
  have hd2 : Disjoint (qrSet a b ∪ zeroSet a b) (nqrSet a b) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [qrSet, zeroSet, nqrSet, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and] at hx1 hx2
    rcases hx1 with ⟨_, hsq⟩ | hz
    · exact hx2 hsq
    · exact hx2 ⟨0, by rw [hz, mul_zero]⟩
  have hunion : (qrSet a b ∪ zeroSet a b) ∪ nqrSet a b = Finset.univ := by
    ext x
    simp only [qrSet, zeroSet, nqrSet, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and, iff_true]
    by_cases hsq : IsSquare (evalRHS a b x)
    · by_cases hz : evalRHS a b x = 0
      · exact Or.inl (Or.inr hz)
      · exact Or.inl (Or.inl ⟨hz, hsq⟩)
    · exact Or.inr hsq
  calc
    (qrSet a b).card + (zeroSet a b).card + (nqrSet a b).card
        = (qrSet a b ∪ zeroSet a b).card + (nqrSet a b).card := by
            rw [Finset.card_union_of_disjoint hd1]
    _ = ((qrSet a b ∪ zeroSet a b) ∪ nqrSet a b).card := by
            rw [Finset.card_union_of_disjoint hd2]
    _ = (Finset.univ : Finset F).card := by rw [hunion]
    _ = Fintype.card F := Finset.card_univ

/-- Helper: fiber of `affinePts a b` over `x : F`. -/
private def xFiber (a b x : F) : Finset F :=
  Finset.univ.filter (fun y => y ^ 2 = evalRHS a b x)

private lemma card_xFiber_qr (h2 : (2 : F) ≠ 0) (a b x : F)
    (hx : x ∈ qrSet a b) : (xFiber a b x).card = 2 := by
  classical
  simp only [qrSet, Finset.mem_filter, Finset.mem_univ, true_and] at hx
  rcases hx.2 with ⟨y0, hy0⟩
  have hy0_sq : y0 ^ 2 = evalRHS a b x := by rw [sq, ← hy0]
  have hy0_ne : y0 ≠ 0 := by
    intro h0
    apply hx.1
    rw [hy0, h0, mul_zero]
  have hneq : y0 ≠ -y0 := by
    intro heq
    have h2y : (2 : F) * y0 = 0 := by linear_combination heq
    exact (mul_ne_zero h2 hy0_ne) h2y
  have hset : xFiber a b x = {y0, -y0} := by
    ext y
    simp only [xFiber, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton]
    rw [← hy0_sq, sq_eq_sq_iff_eq_or_eq_neg]
  rw [hset, Finset.card_pair hneq]

private lemma card_xFiber_zero (a b x : F) (hx : x ∈ zeroSet a b) :
    (xFiber a b x).card = 1 := by
  simp only [zeroSet, Finset.mem_filter, Finset.mem_univ, true_and] at hx
  have hset : xFiber a b x = {0} := by
    ext y
    simp only [xFiber, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton, hx, sq_eq_zero_iff]
  rw [hset, Finset.card_singleton]

private lemma card_xFiber_nqr (a b x : F) (hx : x ∈ nqrSet a b) :
    (xFiber a b x).card = 0 := by
  classical
  simp only [nqrSet, Finset.mem_filter, Finset.mem_univ, true_and] at hx
  rw [Finset.card_eq_zero]
  ext y
  simp only [xFiber, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
  intro hy
  exact hx ⟨y, by rw [← sq, hy]⟩

/-- Theorem 2: Exact affine point count `#affinePts(a, b) = 2 * card(qrSet) + card(zeroSet)`
over any finite field of characteristic ≠ 2. -/
theorem affine_card_eq_two_qr_add_zero (h2 : (2 : F) ≠ 0) (a b : F) :
    (affinePts a b).card = 2 * (qrSet a b).card + (zeroSet a b).card := by
  classical
  have hsum : (affinePts a b).card = ∑ x : F, (xFiber a b x).card := by
    have hbi : affinePts a b =
        Finset.univ.biUnion (fun x : F => (xFiber a b x).image (fun y => (x, y))) := by
      ext ⟨x, y⟩
      simp only [affinePts, xFiber, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_biUnion, Finset.mem_image, Prod.mk.injEq]
      constructor
      · intro h; exact ⟨x, y, h, rfl, rfl⟩
      · rintro ⟨x', y', h, rfl, rfl⟩; exact h
    rw [hbi, Finset.card_biUnion]
    · apply Finset.sum_congr rfl
      intro x _
      rw [Finset.card_image_of_injective _ (fun y1 y2 h => (Prod.mk.inj h).2)]
    · intro x1 _ x2 _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_image] at hp1 hp2
      rcases hp1 with ⟨_, _, rfl⟩
      rcases hp2 with ⟨_, _, h2'⟩
      exact hne (Prod.mk.inj h2').1.symm
  rw [hsum]
  have hd1 : Disjoint (qrSet a b) (zeroSet a b) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [qrSet, zeroSet, Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
    exact hx1.1 hx2
  have hd2 : Disjoint (qrSet a b ∪ zeroSet a b) (nqrSet a b) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [qrSet, zeroSet, nqrSet, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and] at hx1 hx2
    rcases hx1 with ⟨_, hsq⟩ | hz
    · exact hx2 hsq
    · exact hx2 ⟨0, by rw [hz, mul_zero]⟩
  have hunion : (qrSet a b ∪ zeroSet a b) ∪ nqrSet a b = Finset.univ := by
    ext x
    simp only [qrSet, zeroSet, nqrSet, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and, iff_true]
    by_cases hsq : IsSquare (evalRHS a b x)
    · by_cases hz : evalRHS a b x = 0
      · exact Or.inl (Or.inr hz)
      · exact Or.inl (Or.inl ⟨hz, hsq⟩)
    · exact Or.inr hsq
  rw [← hunion, Finset.sum_union hd2, Finset.sum_union hd1]
  have s1 : ∑ x ∈ qrSet a b, (xFiber a b x).card = 2 * (qrSet a b).card := by
    rw [Finset.sum_congr rfl (fun x hx => card_xFiber_qr h2 a b x hx)]
    simp [mul_comm]
  have s2 : ∑ x ∈ zeroSet a b, (xFiber a b x).card = (zeroSet a b).card := by
    rw [Finset.sum_congr rfl (fun x hx => card_xFiber_zero a b x hx)]
    simp
  have s3 : ∑ x ∈ nqrSet a b, (xFiber a b x).card = 0 := by
    rw [Finset.sum_congr rfl (fun x hx => card_xFiber_nqr a b x hx)]
    simp
  rw [s1, s2, s3, add_zero]

/-- Theorem 3: Exact curve order identity `#E(F) = 1 + 2 * card(qrSet) + card(zeroSet)`. -/
theorem curveOrder_eq_one_add_two_qr_add_zero (h2 : (2 : F) ≠ 0) (a b : F) :
    curveOrder a b = 1 + 2 * (qrSet a b).card + (zeroSet a b).card := by
  unfold curveOrder
  rw [affine_card_eq_two_qr_add_zero h2 a b]
  omega

/-- Theorem 4: Exact relationship between `invStrict`, `invIncl`, group order `h = curveOrder`,
and Frobenius trace `t_E = |F| + 1 - h`. -/
theorem invariant_order_trace_identities (h2 : (2 : F) ≠ 0) (a b : F) :
    let q : ℚ := (Fintype.card F : ℚ)
    let h : ℚ := (curveOrder a b : ℚ)
    let t : ℚ := (frobeniusTrace a b : ℚ)
    let n0 : ℚ := ((zeroSet a b).card : ℚ)
    invStrict a b = (h - 1 - n0) / (2 * q) ∧
    invStrict a b = 1 / 2 - (t + n0) / (2 * q) ∧
    invIncl a b = (h - 1 + n0) / (2 * q) ∧
    invIncl a b = 1 / 2 - (t - n0) / (2 * q) ∧
    2 * q * invStrict a b - (h - 1) = -n0 := by
  dsimp only
  have hord := curveOrder_eq_one_add_two_qr_add_zero h2 a b
  have hq_pos : (0 : ℚ) < (Fintype.card F : ℚ) := by
    exact_mod_cast Fintype.card_pos (α := F)
  have hq_ne : (Fintype.card F : ℚ) ≠ 0 := ne_of_gt hq_pos
  have h2q : (2 : ℚ) ≠ 0 := by norm_num
  have hord_q : (curveOrder a b : ℚ) =
      1 + 2 * ((qrSet a b).card : ℚ) + ((zeroSet a b).card : ℚ) := by
    exact_mod_cast hord
  have htrace_q : (frobeniusTrace a b : ℚ) =
      (Fintype.card F : ℚ) + 1 - (curveOrder a b : ℚ) := by
    unfold frobeniusTrace
    push_cast
    ring
  unfold invStrict invIncl
  push_cast
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · field_simp [hq_ne, h2q]; linear_combination -hord_q
  · rw [htrace_q]; field_simp [hq_ne, h2q]; linear_combination -hord_q
  · field_simp [hq_ne, h2q]; linear_combination -hord_q
  · rw [htrace_q]; field_simp [hq_ne, h2q]; linear_combination -hord_q
  · field_simp [hq_ne]; linear_combination -hord_q

/-- Theorem 5: Elementary proof over any field `F` that `x^3 + a*x + b = 0` has at most 3 roots. -/
theorem zeroSet_card_le_three (a b : F) : (zeroSet a b).card ≤ 3 := by
  by_contra hgt
  have h4 : 4 ≤ (zeroSet a b).card := by omega
  obtain ⟨r1, hr1, s1, hs1_sub, hs1_card⟩ :
      ∃ r1 ∈ zeroSet a b, ∃ s1 ⊆ zeroSet a b, r1 ∉ s1 ∧ 3 ≤ s1.card := by
    have hne : (zeroSet a b).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨r1, hr1⟩ := hne
    refine ⟨r1, hr1, (zeroSet a b).erase r1, Finset.erase_subset _ _, Finset.notMem_erase _ _, ?_⟩
    rw [Finset.card_erase_of_mem hr1]; omega
  rcases hs1_card with ⟨hr1_nmem, hs1_card⟩
  have hne1 : s1.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨r2, hr2_s1⟩ := hne1
  let s2 := s1.erase r2
  have hs2_card : 2 ≤ s2.card := by
    dsimp only [s2]; rw [Finset.card_erase_of_mem hr2_s1]; omega
  obtain ⟨r3, hr3_s2⟩ := Finset.card_pos.mp (by omega : 0 < s2.card)
  let s3 := s2.erase r3
  have hs3_card : 1 ≤ s3.card := by
    dsimp only [s3]; rw [Finset.card_erase_of_mem hr3_s2]; omega
  obtain ⟨r4, hr4_s3⟩ := Finset.card_pos.mp (by omega : 0 < s3.card)
  have hr2 : r2 ∈ zeroSet a b := hs1_sub hr2_s1
  have hr3_s1 : r3 ∈ s1 := Finset.mem_of_mem_erase hr3_s2
  have hr3 : r3 ∈ zeroSet a b := hs1_sub hr3_s1
  have hr4_s2 : r4 ∈ s2 := Finset.mem_of_mem_erase hr4_s3
  have hr4_s1 : r4 ∈ s1 := Finset.mem_of_mem_erase hr4_s2
  have hr4 : r4 ∈ zeroSet a b := hs1_sub hr4_s1
  have h12 : r1 ≠ r2 := by intro h; subst h; exact hr1_nmem hr2_s1
  have h13 : r1 ≠ r3 := by intro h; subst h; exact hr1_nmem hr3_s1
  have h14 : r1 ≠ r4 := by intro h; subst h; exact hr1_nmem hr4_s1
  have h23 : r2 ≠ r3 := by intro h; subst h; exact (Finset.notMem_erase r2 s1) hr3_s2
  have h24 : r2 ≠ r4 := by intro h; subst h; exact (Finset.notMem_erase r2 s1) hr4_s2
  have h34 : r3 ≠ r4 := by intro h; subst h; exact (Finset.notMem_erase r3 s2) hr4_s3
  simp only [zeroSet, Finset.mem_filter, Finset.mem_univ, true_and] at hr1 hr2 hr3 hr4
  unfold evalRHS at hr1 hr2 hr3 hr4
  -- From f(r1) = f(r2) = 0 with r1 ≠ r2: r1^2 + r1*r2 + r2^2 + a = 0
  have hq12 : r1 ^ 2 + r1 * r2 + r2 ^ 2 + a = 0 := by
    have hdiff : (r1 - r2) * (r1 ^ 2 + r1 * r2 + r2 ^ 2 + a) = 0 := by
      linear_combination hr1 - hr2
    exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr h12)
  -- For any third root r with r ≠ r1 and r ≠ r2: r1 + r2 + r = 0
  have hsum_zero : ∀ r : F, r ^ 3 + a * r + b = 0 → r1 ≠ r → r2 ≠ r → r1 + r2 + r = 0 := by
    intro r hr h1r h2r
    have hq1r : r1 ^ 2 + r1 * r + r ^ 2 + a = 0 := by
      have hdiff : (r1 - r) * (r1 ^ 2 + r1 * r + r ^ 2 + a) = 0 := by
        linear_combination hr1 - hr
      exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr h1r)
    have hfac : (r2 - r) * (r1 + r2 + r) = 0 := by
      linear_combination hq12 - hq1r
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr h2r)
  have hs3_eq : r1 + r2 + r3 = 0 := hsum_zero r3 hr3 h13 h23
  have hs4_eq : r1 + r2 + r4 = 0 := hsum_zero r4 hr4 h14 h24
  exact h34 (by linear_combination hs3_eq - hs4_eq)

/-- Theorem 6: Unconditional range bounds on `invStrict`, `invIncl`, and `curveOrder`. -/
theorem inv_bounds_unconditional (h2 : (2 : F) ≠ 0) (a b : F) :
    0 ≤ invStrict a b ∧
    invStrict a b ≤ invIncl a b ∧
    invIncl a b ≤ 1 ∧
    1 ≤ curveOrder a b ∧
    curveOrder a b ≤ 2 * Fintype.card F + 1 := by
  have hpart := partition_card a b
  have hord := curveOrder_eq_one_add_two_qr_add_zero h2 a b
  have hq_pos : (0 : ℚ) < (Fintype.card F : ℚ) := by
    exact_mod_cast Fintype.card_pos (α := F)
  unfold invStrict invIncl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact div_nonneg (Nat.cast_nonneg _) (le_of_lt hq_pos)
  · apply div_le_div_of_nonneg_right _ (le_of_lt hq_pos)
    exact_mod_cast Nat.le_add_right (qrSet a b).card (zeroSet a b).card
  · rw [div_le_one hq_pos]
    exact_mod_cast (by omega : (qrSet a b).card + (zeroSet a b).card ≤ Fintype.card F)
  · omega
  · omega

/-- Theorem 7: Exact 2-torsion parity law: `#E(F)` is even iff `card(zeroSet)` is odd
(i.e. `card(zeroSet) ∈ {1, 3}`). -/
theorem two_torsion_parity (h2 : (2 : F) ≠ 0) (a b : F) :
    Even (curveOrder a b) ↔ ((zeroSet a b).card = 1 ∨ (zeroSet a b).card = 3) := by
  have hord := curveOrder_eq_one_add_two_qr_add_zero h2 a b
  have hle3 := zeroSet_card_le_three a b
  rw [Nat.even_iff]
  omega

/-- Theorem 8: Exact quadratic-twist complement laws. For any non-square `u : F`,
the quadratic twist `E_u : y^2 = x^3 + (a u^2) x + (b u^3)` swaps `qrSet` and `nqrSet`,
preserves `zeroSet`, satisfies `#E + #E_u = 2|F| + 2`, `t(E_u) = -t(E)`, and
`I_strict(E) + I_strict(E_u) + N_0(E)/|F| = 1`. -/
theorem quadratic_twist_complement (h2 : (2 : F) ≠ 0) (a b u : F) (hu : ¬ IsSquare u) :
    let a' := a * u ^ 2
    let b' := b * u ^ 3
    (qrSet a' b').card = (nqrSet a b).card ∧
    (zeroSet a' b').card = (zeroSet a b).card ∧
    curveOrder a b + curveOrder a' b' = 2 * Fintype.card F + 2 ∧
    frobeniusTrace a' b' = -frobeniusTrace a b ∧
    invStrict a b + invStrict a' b' + ((zeroSet a b).card : ℚ) / (Fintype.card F : ℚ) = 1 := by
  classical
  have hu_ne : u ≠ 0 := fun h => hu ⟨0, by rw [h, mul_zero]⟩
  -- Key scaling identity: evalRHS (a*u^2) (b*u^3) (u*x) = u^3 * evalRHS a b x
  have hscale : ∀ x : F, evalRHS (a * u ^ 2) (b * u ^ 3) (u * x) = u ^ 3 * evalRHS a b x := by
    intro x; unfold evalRHS; ring
  -- Helper: in a finite field F (char ≠ 2), product of two non-squares is a square
  -- via multiplicative group hom x ↦ x^2 on Fˣ having image of index 2.
  -- Here we prove: for v ≠ 0, IsSquare (u^3 * v) ↔ ¬ IsSquare v.
  have hsq_u3 : ∀ v : F, v ≠ 0 → (IsSquare (u ^ 3 * v) ↔ ¬ IsSquare v) := by
    intro v hv
    have hstep : IsSquare (u ^ 3 * v) ↔ IsSquare (u * v) := by
      constructor
      · rintro ⟨w, hw⟩
        refine ⟨w / u, ?_⟩
        field_simp [hu_ne]
        linear_combination hw
      · rintro ⟨w, hw⟩
        refine ⟨u * w, ?_⟩
        linear_combination u ^ 2 * hw
    rw [hstep]
    constructor
    · rintro ⟨w, hw⟩ ⟨z, hz⟩
      have hz_ne : z ≠ 0 := by intro h0; apply hv; rw [hz, h0, mul_zero]
      apply hu
      refine ⟨w / z, ?_⟩
      field_simp [hz_ne]
      have hmul : u * (z * z) = w * w := by rw [← hz, ← hw]
      linear_combination hmul
    · intro hnv
      -- Use Fintype cardinality of squares in Fˣ: if neither u nor v is a square,
      -- the map t ↦ u * t^2 lands in non-squares, and since |squares| = |non-squares|
      -- in Fˣ, every non-square is of the form u * t^2, hence u * v = (u * t)^2 is a square.
      let U := {x : F // x ≠ 0}
      let S : Finset F := Finset.univ.filter (fun x => x ≠ 0 ∧ IsSquare x)
      let N : Finset F := Finset.univ.filter (fun x => ¬ IsSquare x)
      -- Map y ↦ y^2 from F \ {0} onto S is 2-to-1, so 2 * S.card = |F| - 1
      have hcard_S : 2 * S.card = Fintype.card F - 1 := by
        have hnz : (Finset.univ.erase (0 : F)).card = Fintype.card F - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
        rw [← hnz]
        have hbi : Finset.univ.erase (0 : F) =
            S.biUnion (fun s => (Finset.univ.erase (0 : F)).filter (fun y => y ^ 2 = s)) := by
          ext y
          simp only [S, Finset.mem_erase, Finset.mem_univ, and_true, true_and, Finset.mem_biUnion,
            Finset.mem_filter]
          constructor
          · intro hy
            exact ⟨y ^ 2, ⟨pow_ne_zero 2 hy, ⟨y, sq y⟩⟩, hy, rfl⟩
          · rintro ⟨_, _, hy, _⟩; exact hy
        have hfib : (Finset.univ.erase (0 : F)).card =
            ∑ s ∈ S, ((Finset.univ.erase (0 : F)).filter (fun y => y ^ 2 = s)).card := by
          conv_lhs => rw [hbi]
          rw [Finset.card_biUnion]
          intro s1 _ s2 _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro y hy1 hy2
          simp only [Finset.mem_filter] at hy1 hy2
          exact hne (hy1.2.symm.trans hy2.2)
        rw [hfib]
        have heach : ∀ s ∈ S,
            ((Finset.univ.erase (0 : F)).filter (fun y => y ^ 2 = s)).card = 2 := by
          intro s hs
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hs
          rcases hs.2 with ⟨y0, hy0⟩
          have hy0_ne : y0 ≠ 0 := by intro h0; apply hs.1; rw [hy0, h0, mul_zero]
          have hneg_ne : -y0 ≠ 0 := neg_ne_zero.mpr hy0_ne
          have hpair_ne : y0 ≠ -y0 := by
            intro heq
            exact (mul_ne_zero h2 hy0_ne) (by linear_combination heq)
          have hset : (Finset.univ.erase (0 : F)).filter (fun y => y ^ 2 = s) = {y0, -y0} := by
            ext y
            simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true,
              Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨_, hy⟩
              have : y ^ 2 = y0 ^ 2 := by rw [hy, hy0, sq]
              exact sq_eq_sq_iff_eq_or_eq_neg.mp this
            · rintro (rfl | rfl)
              · exact ⟨hy0_ne, by rw [sq, hy0]⟩
              · exact ⟨hneg_ne, by rw [neg_sq, sq, hy0]⟩
          rw [hset, Finset.card_pair hpair_ne]
        rw [Finset.sum_congr rfl heach]
        simp [mul_comm]
      -- Also S.card + N.card = |F| - 1, so N.card = S.card
      have hcard_SN : S.card + N.card = Fintype.card F - 1 := by
        have hd : Disjoint S N := by
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          simp only [S, N, Finset.mem_filter, Finset.mem_univ, true_and] at hx1 hx2
          exact hx2 hx1.2
        have hun : S ∪ N = Finset.univ.erase 0 := by
          ext x
          simp only [S, N, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_erase, and_true]
          constructor
          · rintro (⟨hx, _⟩ | hns)
            · exact hx
            · intro h0; exact hns ⟨0, by rw [h0, mul_zero]⟩
          · intro hx
            by_cases hsq : IsSquare x
            · exact Or.inl ⟨hx, hsq⟩
            · exact Or.inr hsq
        rw [← Finset.card_union_of_disjoint hd, hun,
            Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
      have hS_eq_N : S.card = N.card := by omega
      -- Injective image of S under (u * ·) lies inside N; by equal cardinality it equals N!
      have hmul_inj : Function.Injective (fun x : F => u * x) :=
        fun _ _ h => mul_left_cancel₀ hu_ne h
      have hsub : S.image (fun x => u * x) ⊆ N := by
        intro z hz
        simp only [Finset.mem_image, S, N, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
        rcases hz with ⟨x, ⟨hx_ne, ⟨t, ht⟩⟩, rfl⟩
        intro ⟨w, hw⟩
        have ht_ne : t ≠ 0 := by intro h0; apply hx_ne; rw [ht, h0, mul_zero]
        apply hu
        refine ⟨w / t, ?_⟩
        field_simp [ht_ne]
        have hmul : u * (t * t) = w * w := by rw [← ht, ← hw]
        linear_combination hmul
      have heq_N : S.image (fun x => u * x) = N :=
        Finset.eq_of_subset_of_card_le hsub
          (by rw [Finset.card_image_of_injective _ hmul_inj, hS_eq_N])
      have hv_mem : v ∈ S.image (fun x => u * x) := by
        rw [heq_N]
        simp only [N, Finset.mem_filter, Finset.mem_univ, true_and]
        exact hnv
      simp only [Finset.mem_image, S, Finset.mem_filter, Finset.mem_univ, true_and] at hv_mem
      rcases hv_mem with ⟨x, ⟨_, ⟨t, ht⟩⟩, hux⟩
      refine ⟨u * t, ?_⟩
      linear_combination -u * hux + u ^ 2 * ht
  -- Bijection x ↦ u * x maps nqrSet a b onto qrSet (a*u^2) (b*u^3) and zeroSet onto zeroSet
  have hmul_inj : Function.Injective (fun x : F => u * x) :=
    fun _ _ h => mul_left_cancel₀ hu_ne h
  have hqr_eq : (nqrSet a b).image (fun x => u * x) = qrSet (a * u ^ 2) (b * u ^ 3) := by
    ext z
    simp only [Finset.mem_image, nqrSet, qrSet, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x, hnx, rfl⟩
      rw [hscale x]
      have hx_ne : evalRHS a b x ≠ 0 := fun h0 => hnx ⟨0, by rw [h0, mul_zero]⟩
      exact ⟨mul_ne_zero (pow_ne_zero 3 hu_ne) hx_ne, (hsq_u3 _ hx_ne).mpr hnx⟩
    · rintro ⟨hz_ne, hz_sq⟩
      refine ⟨z / u, ?_, mul_div_cancel₀ z hu_ne⟩
      have hsc := hscale (z / u)
      rw [mul_div_cancel₀ z hu_ne] at hsc
      rw [hsc] at hz_ne hz_sq
      have hx_ne : evalRHS a b (z / u) ≠ 0 := right_ne_zero_of_mul hz_ne
      exact (hsq_u3 _ hx_ne).mp hz_sq
  have hzero_eq : (zeroSet a b).image (fun x => u * x) = zeroSet (a * u ^ 2) (b * u ^ 3) := by
    ext z
    simp only [Finset.mem_image, zeroSet, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨x, hx0, rfl⟩
      rw [hscale x, hx0, mul_zero]
    · intro hz0
      refine ⟨z / u, ?_, mul_div_cancel₀ z hu_ne⟩
      have hsc := hscale (z / u)
      rw [mul_div_cancel₀ z hu_ne] at hsc
      rw [hsc] at hz0
      exact (mul_eq_zero.mp hz0).resolve_left (pow_ne_zero 3 hu_ne)
  have hqr_card : (qrSet (a * u ^ 2) (b * u ^ 3)).card = (nqrSet a b).card := by
    rw [← hqr_eq, Finset.card_image_of_injective _ hmul_inj]
  have hzero_card : (zeroSet (a * u ^ 2) (b * u ^ 3)).card = (zeroSet a b).card := by
    rw [← hzero_eq, Finset.card_image_of_injective _ hmul_inj]
  have hpart := partition_card a b
  have hord1 := curveOrder_eq_one_add_two_qr_add_zero h2 a b
  have hord2 := curveOrder_eq_one_add_two_qr_add_zero h2 (a * u ^ 2) (b * u ^ 3)
  have hsum_ord : curveOrder a b + curveOrder (a * u ^ 2) (b * u ^ 3) = 2 * Fintype.card F + 2 := by
    omega
  have hq_ne : (Fintype.card F : ℚ) ≠ 0 := by
    exact_mod_cast (ne_of_gt (Fintype.card_pos (α := F)))
  refine ⟨hqr_card, hzero_card, hsum_ord, ?_, ?_⟩
  · unfold frobeniusTrace
    omega
  · unfold invStrict
    rw [hqr_card]
    have hpart_q : ((qrSet a b).card : ℚ) + ((zeroSet a b).card : ℚ) + ((nqrSet a b).card : ℚ) =
        (Fintype.card F : ℚ) := by
      exact_mod_cast hpart
    field_simp [hq_ne]
    linear_combination hpart_q

end FiniteFieldCurve

section BoundsAndMonotonicity

/-- Theorem 9: Hasse-conditional sharp lower & upper bounds on `invStrict(E)` over any finite
field `F` (`char ≠ 2`), using `card(zeroSet) ≤ 3`. If `|t_E| ≤ 2 * B` (with `0 ≤ B`), then
`1/2 - (2*B + 3)/(2*q) ≤ invStrict ≤ 1/2 + B/q`, and if `2*B + 3 < q` then `0 < invStrict`. -/
theorem hasse_inv_bounds {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (h2 : (2 : F) ≠ 0) (a b : F) (B : ℚ)
    (ht_lo : -(2 * B) ≤ (frobeniusTrace a b : ℚ))
    (ht_hi : (frobeniusTrace a b : ℚ) ≤ 2 * B) :
    let q : ℚ := (Fintype.card F : ℚ)
    (1 / 2 - (2 * B + 3) / (2 * q) ≤ invStrict a b) ∧
    (invStrict a b ≤ 1 / 2 + B / q) ∧
    (2 * B + 3 < q → 0 < invStrict a b) := by
  dsimp only
  have hid := (invariant_order_trace_identities h2 a b).2.1
  have hle3 : ((zeroSet a b).card : ℚ) ≤ 3 := by
    exact_mod_cast zeroSet_card_le_three a b
  have hge0 : (0 : ℚ) ≤ ((zeroSet a b).card : ℚ) := Nat.cast_nonneg _
  have hq_pos : (0 : ℚ) < (Fintype.card F : ℚ) := by
    exact_mod_cast Fintype.card_pos (α := F)
  have h2q_pos : (0 : ℚ) < 2 * (Fintype.card F : ℚ) := by linarith
  rw [hid]
  refine ⟨?_, ?_, ?_⟩
  · have hnum : (frobeniusTrace a b : ℚ) + ((zeroSet a b).card : ℚ) ≤ 2 * B + 3 := by linarith
    have hdiv := div_le_div_of_nonneg_right hnum (le_of_lt h2q_pos)
    linarith
  · have hnum : -(2 * B) ≤ (frobeniusTrace a b : ℚ) + ((zeroSet a b).card : ℚ) := by linarith
    have hdiv := div_le_div_of_nonneg_right hnum (le_of_lt h2q_pos)
    have hsimp : -(2 * B) / (2 * (Fintype.card F : ℚ)) = -(B / (Fintype.card F : ℚ)) := by
      field_simp [ne_of_gt hq_pos]
    linarith
  · intro hlt
    have hnum : (frobeniusTrace a b : ℚ) + ((zeroSet a b).card : ℚ) < (Fintype.card F : ℚ) := by
      linarith
    have hdiv : ((frobeniusTrace a b : ℚ) + ((zeroSet a b).card : ℚ)) /
        (2 * (Fintype.card F : ℚ)) < (Fintype.card F : ℚ) / (2 * (Fintype.card F : ℚ)) :=
      div_lt_div_of_pos_right hnum h2q_pos
    have hhalf : (Fintype.card F : ℚ) / (2 * (Fintype.card F : ℚ)) = 1 / 2 := by
      field_simp [ne_of_gt hq_pos]
    linarith

/-- Theorem 10: Exact monotonicity properties of the invariant formula:
1. Strict monotonicity in group order `h` at fixed `(q, n0)`.
2. Monotonicity in field size `q` for any fixed non-negative defect `d = t + n0 ≥ 0`:
   `q1 ≤ q2 → 1/2 - d/(2*q1) ≤ 1/2 - d/(2*q2)` (monotonically increasing toward `1/2`).
3. Monotonicity of the Hasse lower bound envelope `L(s^2) = 1/2 - (2*s + 3)/(2*s^2)` in `s > 0`:
   `0 < s1 ≤ s2 → L(s1^2) ≤ L(s2^2)` (monotonically increasing in `p = s^2` toward `1/2`). -/
theorem inv_monotonicity_properties :
    (∀ q h1 h2 n0 : ℚ, 0 < q →
      (h1 < h2 ↔ (h1 - 1 - n0) / (2 * q) < (h2 - 1 - n0) / (2 * q))) ∧
    (∀ q1 q2 d : ℚ, 0 < q1 → q1 ≤ q2 → 0 ≤ d →
      (1 : ℚ) / 2 - d / (2 * q1) ≤ 1 / 2 - d / (2 * q2)) ∧
    (∀ s1 s2 : ℚ, 0 < s1 → s1 ≤ s2 →
      (1 : ℚ) / 2 - (2 * s1 + 3) / (2 * s1 ^ 2) ≤ 1 / 2 - (2 * s2 + 3) / (2 * s2 ^ 2)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro q h1 h2 n0 hq
    have h2q : (0 : ℚ) < 2 * q := by linarith
    constructor
    · intro hlt
      exact div_lt_div_of_pos_right (by linarith) h2q
    · intro hdiv
      have hmul := (div_lt_div_iff_of_pos_right h2q).mp hdiv
      linarith
  · intro q1 q2 d hq1 hle hd
    have hq2 : (0 : ℚ) < q2 := lt_of_lt_of_le hq1 hle
    have hdiv : d / (2 * q2) ≤ d / (2 * q1) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    linarith
  · intro s1 s2 hs1 hle
    have hs2 : (0 : ℚ) < s2 := lt_of_lt_of_le hs1 hle
    have hdiv : (2 * s2 + 3) / (2 * s2 ^ 2) ≤ (2 * s1 + 3) / (2 * s1 ^ 2) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hdiff : (2 * s1 + 3) * (2 * s2 ^ 2) - (2 * s2 + 3) * (2 * s1 ^ 2) =
          (s2 - s1) * (4 * s1 * s2 + 6 * s1 + 6 * s2) := by ring
      have hnonneg : 0 ≤ (s2 - s1) * (4 * s1 * s2 + 6 * s1 + 6 * s2) :=
        mul_nonneg (by linarith) (by nlinarith)
      linarith
    linarith

end BoundsAndMonotonicity

end ECDLP.R1050
