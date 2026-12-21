import Mathlib

/-!
# Tucker's Combinatorial Lemma (1945), the Borsuk–Ulam Theorem on S¹ & S² (1933), & Lusternik–Schnirelmann (1930)

A 100%-from-scratch Lean 4 + Mathlib formalization of antipodal combinatorial and algebraic topology:

1. **Cyclic Winding Calculus & 2D Tucker's Combinatorial Lemma (1945)** (`tucker_2d`):
   Every boundary-antipodal labeling `c : ℤ × ℤ → Fin 4` (encoding `{+1, +2, -1, -2}` with antipode
   `opp a = a + 2`) on the grid square `[-N, N]²` (`N ≥ 1`) contains a complementary unit-triangle
   edge (`|x₁ - x₂| ≤ 1`, `|y₁ - y₂| ≤ 1`, `c(x₁, y₁) = opp (c(x₂, y₂))`), proved via exact 2D
   winding-number telescoping and mod-4 boundary parity.
2. **1D Borsuk–Ulam & Lusternik–Schnirelmann on `S¹`** (`borsuk_ulam_S1`, `lusternik_schnirelmann_S1`):
   Every continuous `f : ℝ × ℝ → ℝ` takes equal values at some antipodal pair on `S¹`, and every
   cover of `S¹` by 2 closed sets contains an antipodal pair in one set.
3. **2D Borsuk–Ulam Theorem on `S²` (1933)** (`borsuk_ulam_S2`) & **Antipodal No-Map Theorem**
   (`no_odd_map_S2_to_S1`):
   Via an explicit boundary-antipodal continuous surjection `sqToHemi : [-1, 1]² → S²_+` and
   `tucker_2d` at vanishing mesh `1 / N → 0`, every continuous `f : ℝ × ℝ × ℝ → ℝ × ℝ` satisfies
   `f p = f (-p)` for some `p ∈ S²`, and no continuous odd map `S² → S¹` exists.
4. **Lusternik–Schnirelmann Closed-Cover Theorem on `S²` (1930)** (`lusternik_schnirelmann_S2`):
   Every cover of `S²` by 3 closed sets `F₁, F₂, F₃` has at least one set containing an antipodal pair.
-/

namespace TuckerBorsukUlam

/-! ## Section 1: Cyclic Winding Algebra & 2D Tucker's Combinatorial Lemma (1945) -/

/-- Antipodal involution on the 4 signed labels `Fin 4` (`0 ↔ 2` for `±1`, `1 ↔ 3` for `±2`). -/
def opp (a : Fin 4) : Fin 4 := a + 2

/-- Signed cyclic step `wind a b ∈ {-1, 0, 1}` around the 4-cycle `0 → 1 → 2 → 3 → 0`. -/
def wind (a b : Fin 4) : ℤ :=
  if b = a + 1 then 1 else if b = a + 3 then -1 else 0

lemma opp_opp (a : Fin 4) : opp (opp a) = a := by decide +revert

lemma opp_ne (a : Fin 4) : opp a ≠ a := by decide +revert

lemma wind_antisymm (a b : Fin 4) : wind a b = -wind b a := by decide +revert

lemma wind_opp (a b : Fin 4) : wind (opp a) (opp b) = wind a b := by decide +revert

lemma wind_triangle_zero (a b c : Fin 4) (hab : b ≠ opp a) (hbc : c ≠ opp b) (hca : a ≠ opp c) :
    wind a b + wind b c + wind c a = 0 := by
  revert a b c hab hbc hca; decide

lemma wind_mod_four (a b : Fin 4) (hab : b ≠ opp a) :
    (wind a b : ZMod 4) = (b : ZMod 4) - (a : ZMod 4) := by
  fin_cases a <;> fin_cases b <;>
    first | exact absurd rfl hab | (simp [wind]; rfl)

/-- 1D telescoping sum helper on `Finset.range m`. -/
private lemma sum_range_sub_int (f : ℕ → ℤ) (m : ℕ) :
    ∑ k ∈ Finset.range m, (f (k + 1) - f k) = f m - f 0 := by
  induction m with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]; ring

/-- 1D telescoping sum helper on `Finset.range m` valued in `ZMod 4`. -/
private lemma sum_range_sub_zmod4 (f : ℕ → ZMod 4) (m : ℕ) :
    ∑ k ∈ Finset.range m, (f (k + 1) - f k) = f m - f 0 := by
  induction m with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih]; ring

/-- **2D Tucker's Combinatorial Lemma (1945) (100% from scratch)**:
    Let `N ≥ 1` and let `c : ℤ × ℤ → Fin 4` be antipodal on the boundary of `[-N, N]²`
    (`max |x| |y| = N → c (-x, -y) = opp (c (x, y))`). Then there exist two vertices `(x₁, y₁)`
    and `(x₂, y₂)` in `[-N, N]²` within `L^∞` distance `1` (`|x₁ - x₂| ≤ 1 ∧ |y₁ - y₂| ≤ 1`)
    bearing complementary labels (`c (x₁, y₁) = opp (c (x₂, y₂))`). -/
theorem tucker_2d {N : ℕ} (hN : 1 ≤ N) (c : ℤ × ℤ → Fin 4)
    (hantip : ∀ x y : ℤ, max |x| |y| = (N : ℤ) → c (-x, -y) = opp (c (x, y))) :
    ∃ x₁ y₁ x₂ y₂ : ℤ,
      |x₁| ≤ (N : ℤ) ∧ |y₁| ≤ (N : ℤ) ∧ |x₂| ≤ (N : ℤ) ∧ |y₂| ≤ (N : ℤ) ∧
      |x₁ - x₂| ≤ 1 ∧ |y₁ - y₂| ≤ 1 ∧
      c (x₁, y₁) = opp (c (x₂, y₂)) := by
  by_contra hno
  -- Under `hno`, NO unit-triangle edge `(u, v)` in `[-N, N]²` has `c v = opp (c u)`.
  have hnc : ∀ x₁ y₁ x₂ y₂ : ℤ,
      |x₁| ≤ (N : ℤ) → |y₁| ≤ (N : ℤ) → |x₂| ≤ (N : ℤ) → |y₂| ≤ (N : ℤ) →
      |x₁ - x₂| ≤ 1 → |y₁ - y₂| ≤ 1 → c (x₂, y₂) ≠ opp (c (x₁, y₁)) := by
    intro x₁ y₁ x₂ y₂ hx₁ hy₁ hx₂ hy₂ hdx hdy heq
    apply hno
    exact ⟨x₁, y₁, x₂, y₂, hx₁, hy₁, hx₂, hy₂, hdx, hdy, by rw [heq, opp_opp]⟩
  -- Grid coordinates `g i = -(N : ℤ) + (i : ℤ)` for `i ∈ {0, …, 2N}`.
  let g (i : ℕ) : ℤ := -(N : ℤ) + (i : ℤ)
  have hg_bd : ∀ i : ℕ, i ≤ 2 * N → |g i| ≤ (N : ℤ) := fun i hi => by
    dsimp only [g]; rw [abs_le]; omega
  let hE (i j : ℕ) : ℤ := wind (c (g i, g j)) (c (g (i + 1), g j))
  let vE (i j : ℕ) : ℤ := wind (c (g i, g j)) (c (g i, g (j + 1)))
  -- Every unit cell `[i, i+1] × [j, j+1]` (`i, j < 2N`) has zero boundary winding!
  have hcell_zero : ∀ i < 2 * N, ∀ j < 2 * N,
      (hE i j - hE i (j + 1)) + (vE (i + 1) j - vE i j) = 0 := by
    intro i hi j hj
    have hi0 := hg_bd i (by omega)
    have hi1 := hg_bd (i + 1) (by omega)
    have hj0 := hg_bd j (by omega)
    have hj1 := hg_bd (j + 1) (by omega)
    have hstep_i : |g i - g (i + 1)| ≤ 1 := by dsimp only [g]; rw [abs_le]; omega
    have hstep_i' : |g (i + 1) - g i| ≤ 1 := by dsimp only [g]; rw [abs_le]; omega
    have hstep_j : |g j - g (j + 1)| ≤ 1 := by dsimp only [g]; rw [abs_le]; omega
    have hstep_j' : |g (j + 1) - g j| ≤ 1 := by dsimp only [g]; rw [abs_le]; omega
    have h0 : |(0 : ℤ)| ≤ 1 := by norm_num
    -- Lower-right triangle: `(i, j) → (i + 1, j) → (i + 1, j + 1)`
    have ht1 := wind_triangle_zero (c (g i, g j)) (c (g (i + 1), g j)) (c (g (i + 1), g (j + 1)))
      (hnc _ _ _ _ hi0 hj0 hi1 hj0 hstep_i (by simpa using h0))
      (hnc _ _ _ _ hi1 hj0 hi1 hj1 (by simpa using h0) hstep_j)
      (hnc _ _ _ _ hi1 hj1 hi0 hj0 hstep_i' hstep_j')
    -- Upper-left triangle: `(i, j) → (i + 1, j + 1) → (i, j + 1)`
    have ht2 := wind_triangle_zero (c (g i, g j)) (c (g (i + 1), g (j + 1))) (c (g i, g (j + 1)))
      (hnc _ _ _ _ hi0 hj0 hi1 hj1 hstep_i hstep_j)
      (hnc _ _ _ _ hi1 hj1 hi0 hj1 hstep_i' (by simpa using h0))
      (hnc _ _ _ _ hi0 hj1 hi0 hj0 (by simpa using h0) hstep_j')
    have hdiag := wind_antisymm (c (g i, g j)) (c (g (i + 1), g (j + 1)))
    have htop := wind_antisymm (c (g i, g (j + 1))) (c (g (i + 1), g (j + 1)))
    have hleft := wind_antisymm (c (g i, g j)) (c (g i, g (j + 1)))
    dsimp only [hE, vE]
    linarith
  -- Sum over all `i, j ∈ Finset.range (2 * N)` and telescope!
  have hsum_cells : ∑ i ∈ Finset.range (2 * N), ∑ j ∈ Finset.range (2 * N),
      ((hE i j - hE i (j + 1)) + (vE (i + 1) j - vE i j)) = 0 :=
    Finset.sum_eq_zero fun i hi => Finset.sum_eq_zero fun j hj =>
      hcell_zero i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj)
  have htel_h : ∑ i ∈ Finset.range (2 * N), ∑ j ∈ Finset.range (2 * N), (hE i j - hE i (j + 1)) =
      ∑ i ∈ Finset.range (2 * N), (hE i 0 - hE i (2 * N)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have h := sum_range_sub_int (fun j => -hE i j) (2 * N)
    have heq : ∑ j ∈ Finset.range (2 * N), (hE i j - hE i (j + 1)) =
        ∑ j ∈ Finset.range (2 * N), (-hE i (j + 1) - -hE i j) :=
      Finset.sum_congr rfl fun j _ => by ring
    rw [heq, h]; ring
  have htel_v : ∑ i ∈ Finset.range (2 * N), ∑ j ∈ Finset.range (2 * N), (vE (i + 1) j - vE i j) =
      ∑ j ∈ Finset.range (2 * N), (vE (2 * N) j - vE 0 j) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => sum_range_sub_int (fun i => vE i j) (2 * N)
  have hbdry_zero :
      (∑ i ∈ Finset.range (2 * N), hE i 0) - (∑ i ∈ Finset.range (2 * N), hE i (2 * N)) +
      (∑ j ∈ Finset.range (2 * N), vE (2 * N) j) - (∑ j ∈ Finset.range (2 * N), vE 0 j) = 0 := by
    have hsplit : ∑ i ∈ Finset.range (2 * N), ∑ j ∈ Finset.range (2 * N),
        ((hE i j - hE i (j + 1)) + (vE (i + 1) j - vE i j)) =
        (∑ i ∈ Finset.range (2 * N), ∑ j ∈ Finset.range (2 * N), (hE i j - hE i (j + 1))) +
        (∑ i ∈ Finset.range (2 * N), ∑ j ∈ Finset.range (2 * N), (vE (i + 1) j - vE i j)) := by
      simp_rw [Finset.sum_add_distrib]
    rw [hsplit, htel_h, htel_v, Finset.sum_sub_distrib, Finset.sum_sub_distrib] at hsum_cells
    linarith
  -- Antipodal symmetry: `-∑_i hE i (2N) = ∑_i hE i 0` and `-∑_j vE 0 j = ∑_j vE (2N) j`!
  let B : ℤ := ∑ i ∈ Finset.range (2 * N), hE i 0
  let R : ℤ := ∑ j ∈ Finset.range (2 * N), vE (2 * N) j
  have htop_eq : -(∑ i ∈ Finset.range (2 * N), hE i (2 * N)) = B := by
    rw [← Finset.sum_neg_distrib]
    dsimp only [B]
    rw [← Finset.sum_range_reflect (fun i => -hE i (2 * N)) (2 * N)]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k < 2 * N := Finset.mem_range.mp hk
    dsimp only [hE]
    have hidx1 : g (2 * N - 1 - k) = -g (k + 1) := by dsimp only [g]; omega
    have hidx2 : g (2 * N - 1 - k + 1) = -g k := by dsimp only [g]; omega
    have htop_y : g (2 * N) = -g 0 := by dsimp only [g]; omega
    have hbd1 : max |g (k + 1)| |g 0| = (N : ℤ) := by
      have h1 := hg_bd (k + 1) (by omega)
      have h2 : |g 0| = (N : ℤ) := by dsimp only [g]; simp [abs_of_nonneg]
      rw [h2]; exact max_eq_right h1
    have hbd2 : max |g k| |g 0| = (N : ℤ) := by
      have h1 := hg_bd k (by omega)
      have h2 : |g 0| = (N : ℤ) := by dsimp only [g]; simp [abs_of_nonneg]
      rw [h2]; exact max_eq_right h1
    rw [hidx1, hidx2, htop_y, hantip _ _ hbd1, hantip _ _ hbd2, wind_opp, wind_antisymm]
    ring
  have hleft_eq : -(∑ j ∈ Finset.range (2 * N), vE 0 j) = R := by
    rw [← Finset.sum_neg_distrib]
    dsimp only [R]
    rw [← Finset.sum_range_reflect (fun j => -vE 0 j) (2 * N)]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k < 2 * N := Finset.mem_range.mp hk
    dsimp only [vE]
    have hidx1 : g (2 * N - 1 - k) = -g (k + 1) := by dsimp only [g]; omega
    have hidx2 : g (2 * N - 1 - k + 1) = -g k := by dsimp only [g]; omega
    have hleft_x : g 0 = -g (2 * N) := by dsimp only [g]; omega
    have hbd1 : max |g (2 * N)| |g (k + 1)| = (N : ℤ) := by
      have h1 := hg_bd (k + 1) (by omega)
      have h2 : |g (2 * N)| = (N : ℤ) := by dsimp only [g]; rw [show -(N : ℤ) + ((2 * N : ℕ) : ℤ) = (N : ℤ) by omega]; simp
      rw [h2]; exact max_eq_left h1
    have hbd2 : max |g (2 * N)| |g k| = (N : ℤ) := by
      have h1 := hg_bd k (by omega)
      have h2 : |g (2 * N)| = (N : ℤ) := by dsimp only [g]; rw [show -(N : ℤ) + ((2 * N : ℕ) : ℤ) = (N : ℤ) by omega]; simp
      rw [h2]; exact max_eq_left h1
    rw [hidx1, hidx2, hleft_x, hantip _ _ hbd1, hantip _ _ hbd2, wind_opp, wind_antisymm]
    ring
  have hBR_zero : B + R = 0 := by
    have h1 : B + B + R + R = 0 := by linarith
    omega
  -- Now reduce `B + R` modulo `4` in `ZMod 4`: `((B + R : ℤ) : ZMod 4) = 2 ≠ 0`!
  have hB_mod : (B : ZMod 4) = (c (g (2 * N), g 0) : ZMod 4) - (c (g 0, g 0) : ZMod 4) := by
    dsimp only [B, hE]
    push_cast
    have hterm : ∀ i ∈ Finset.range (2 * N),
        (wind (c (g i, g 0)) (c (g (i + 1), g 0)) : ZMod 4) =
          (c (g (i + 1), g 0) : ZMod 4) - (c (g i, g 0) : ZMod 4) := fun i hi => by
      have hi' : i < 2 * N := Finset.mem_range.mp hi
      exact wind_mod_four _ _ (hnc _ _ _ _ (hg_bd i (by omega)) (hg_bd 0 (by omega))
        (hg_bd (i + 1) (by omega)) (hg_bd 0 (by omega))
        (by dsimp only [g]; rw [abs_le]; omega) (by simp))
    rw [Finset.sum_congr rfl hterm]
    exact sum_range_sub_zmod4 (fun i => (c (g i, g 0) : ZMod 4)) (2 * N)
  have hR_mod : (R : ZMod 4) = (c (g (2 * N), g (2 * N)) : ZMod 4) - (c (g (2 * N), g 0) : ZMod 4) := by
    dsimp only [R, vE]
    push_cast
    have hterm : ∀ j ∈ Finset.range (2 * N),
        (wind (c (g (2 * N), g j)) (c (g (2 * N), g (j + 1))) : ZMod 4) =
          (c (g (2 * N), g (j + 1)) : ZMod 4) - (c (g (2 * N), g j) : ZMod 4) := fun j hj => by
      have hj' : j < 2 * N := Finset.mem_range.mp hj
      exact wind_mod_four _ _ (hnc _ _ _ _ (hg_bd (2 * N) le_rfl) (hg_bd j (by omega))
        (hg_bd (2 * N) le_rfl) (hg_bd (j + 1) (by omega))
        (by simp) (by dsimp only [g]; rw [abs_le]; omega))
    rw [Finset.sum_congr rfl hterm]
    exact sum_range_sub_zmod4 (fun j => (c (g (2 * N), g j) : ZMod 4)) (2 * N)
  have hBR_mod : ((B + R : ℤ) : ZMod 4) = 2 := by
    push_cast
    rw [hB_mod, hR_mod]
    have hcorner_eq : (g (2 * N), g (2 * N)) = (-g 0, -g 0) := by
      ext <;> (dsimp only [g]; omega)
    have hcorner_bd : max |g 0| |g 0| = (N : ℤ) := by
      dsimp only [g]; simp
    have hanti_c : c (g (2 * N), g (2 * N)) = opp (c (g 0, g 0)) := by
      rw [hcorner_eq]; exact hantip _ _ hcorner_bd
    rw [hanti_c]
    have hopp_z : ∀ a : Fin 4, ((opp a : Fin 4) : ZMod 4) - (a : ZMod 4) = 2 := by
      intro a; fin_cases a <;> decide
    calc (c (g (2 * N), g 0) : ZMod 4) - (c (g 0, g 0) : ZMod 4) +
          ((opp (c (g 0, g 0)) : ZMod 4) - (c (g (2 * N), g 0) : ZMod 4))
        = (opp (c (g 0, g 0)) : ZMod 4) - (c (g 0, g 0) : ZMod 4) := by
          rw [add_comm]; exact sub_add_sub_cancel _ _ _
      _ = 2 := hopp_z _
  rw [hBR_zero] at hBR_mod
  exact (by decide : ((0 : ℤ) : ZMod 4) ≠ 2) hBR_mod

/-! ## Section 2: 1D Borsuk–Ulam & Lusternik–Schnirelmann on `S¹` -/

/-- Unit circle `S¹ ⊆ ℝ × ℝ`. -/
def Sphere1 : Set (ℝ × ℝ) := {p | p.1 ^ 2 + p.2 ^ 2 = 1}

/-- Unit 2-sphere `S² ⊆ ℝ × ℝ × ℝ`. -/
def Sphere2 : Set (ℝ × ℝ × ℝ) := {p | p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 = 1}

/-- **1D Borsuk–Ulam Theorem on `S¹` (100% from scratch)**:
    Every continuous map `f : ℝ × ℝ → ℝ` takes identical values at some antipodal pair `{p, -p} ⊆ S¹`. -/
theorem borsuk_ulam_S1 {f : ℝ × ℝ → ℝ} (hf : Continuous f) :
    ∃ p ∈ Sphere1, f p = f (-p.1, -p.2) := by
  let g : ℝ → ℝ := fun θ => f (Real.cos θ, Real.sin θ) - f (-Real.cos θ, -Real.sin θ)
  have hg_cont : Continuous g :=
    (hf.comp (Real.continuous_cos.prodMk Real.continuous_sin)).sub
      (hf.comp (Real.continuous_cos.neg.prodMk Real.continuous_sin.neg))
  have hg_pi : g Real.pi = -g 0 := by
    dsimp only [g]; simp [Real.cos_pi, Real.sin_pi, Real.cos_zero, Real.sin_zero]
  have h0_mem : (0 : ℝ) ∈ Set.Icc (min (g 0) (g Real.pi)) (max (g 0) (g Real.pi)) := by
    rw [hg_pi]
    rcases le_total (g 0) 0 with h | h
    · exact ⟨by rw [min_eq_left (by linarith)]; linarith, by rw [max_eq_right (by linarith)]; linarith⟩
    · exact ⟨by rw [min_eq_right (by linarith)]; linarith, by rw [max_eq_left (by linarith)]; linarith⟩
  have h0_in : (0 : ℝ) ∈ g '' Set.Icc (0 : ℝ) Real.pi := by
    rcases le_total (g 0) (g Real.pi) with hle | hle
    · exact intermediate_value_Icc (le_of_lt Real.pi_pos) hg_cont.continuousOn
        ⟨by simpa [min_eq_left hle] using h0_mem.1, by simpa [max_eq_right hle] using h0_mem.2⟩
    · exact intermediate_value_Icc' (le_of_lt Real.pi_pos) hg_cont.continuousOn
        ⟨by simpa [min_eq_right hle] using h0_mem.1, by simpa [max_eq_left hle] using h0_mem.2⟩
  obtain ⟨θ, _, hθ⟩ := h0_in
  refine ⟨(Real.cos θ, Real.sin θ), ?_, sub_eq_zero.mp hθ⟩
  change Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1
  exact Real.cos_sq_add_sin_sq θ

/-- **1D Lusternik–Schnirelmann Closed-Cover Theorem on `S¹`**:
    If `S¹ ⊆ F₁ ∪ F₂` with `F₁, F₂` closed, then at least one `F_k` contains an antipodal pair. -/
theorem lusternik_schnirelmann_S1 {F₁ F₂ : Set (ℝ × ℝ)}
    (hF₁ : IsClosed F₁) (hF₂ : IsClosed F₂) (hcov : Sphere1 ⊆ F₁ ∪ F₂) :
    (∃ p ∈ Sphere1, p ∈ F₁ ∧ (-p.1, -p.2) ∈ F₁) ∨
    (∃ p ∈ Sphere1, p ∈ F₂ ∧ (-p.1, -p.2) ∈ F₂) := by
  have _ := hF₂
  by_cases hne1 : F₁.Nonempty
  · obtain ⟨p, hpS, heq⟩ := borsuk_ulam_S1 (f := fun x => Metric.infDist x F₁)
      (Metric.continuous_infDist_pt F₁)
    by_cases h0 : Metric.infDist p F₁ = 0
    · left
      have hp1 : p ∈ F₁ := (hF₁.mem_iff_infDist_zero hne1).mpr h0
      have hnp1 : (-p.1, -p.2) ∈ F₁ := (hF₁.mem_iff_infDist_zero hne1).mpr (heq ▸ h0)
      exact ⟨p, hpS, hp1, hnp1⟩
    · right
      have hp_not1 : p ∉ F₁ := fun h => h0 ((hF₁.mem_iff_infDist_zero hne1).mp h)
      have hnp_not1 : (-p.1, -p.2) ∉ F₁ := fun h => h0 (heq.trans ((hF₁.mem_iff_infDist_zero hne1).mp h))
      have hnpS : (-p.1, -p.2) ∈ Sphere1 := by
        change (-p.1) ^ 2 + (-p.2) ^ 2 = 1; have := hpS; change p.1 ^ 2 + p.2 ^ 2 = 1 at this; linarith
      have hp2 : p ∈ F₂ := (hcov hpS).resolve_left hp_not1
      have hnp2 : (-p.1, -p.2) ∈ F₂ := (hcov hnpS).resolve_left hnp_not1
      exact ⟨p, hpS, hp2, hnp2⟩
  · right
    rw [Set.not_nonempty_iff_eq_empty] at hne1
    subst hne1
    have hpS : ((1 : ℝ), (0 : ℝ)) ∈ Sphere1 := by change (1 : ℝ) ^ 2 + 0 ^ 2 = 1; norm_num
    have hnpS : ((-1 : ℝ), (0 : ℝ)) ∈ Sphere1 := by change (-1 : ℝ) ^ 2 + 0 ^ 2 = 1; norm_num
    have hp2 : ((1 : ℝ), (0 : ℝ)) ∈ F₂ := by simpa using hcov hpS
    have hnp2 : ((-1 : ℝ), (0 : ℝ)) ∈ F₂ := by simpa using hcov hnpS
    exact ⟨(1, 0), hpS, hp2, by simpa using hnp2⟩

/-! ## Section 3: 2D Borsuk–Ulam Theorem on `S²` (1933) & Lusternik–Schnirelmann (1930) -/

/-- Explicit continuous map `sqToHemi : [-1, 1]² → S²_+` sending the unit square radially onto the
    upper hemisphere `S²_+`, satisfying antipodality `sqToHemi (-u, -v) = -sqToHemi (u, v)` on
    the boundary `max |u| |v| = 1`. -/
noncomputable def sqToHemi (p : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  let r := max |p.1| |p.2|
  let m := Real.sqrt (p.1 ^ 2 + p.2 ^ 2)
  (if m = 0 then 0 else r * p.1 / m,
   if m = 0 then 0 else r * p.2 / m,
   Real.sqrt (1 - r ^ 2))

lemma sqToHemi_mem_sphere2 {p : ℝ × ℝ} (hp : max |p.1| |p.2| ≤ 1) :
    sqToHemi p ∈ Sphere2 := by
  unfold sqToHemi Sphere2
  set r := max |p.1| |p.2|
  set m := Real.sqrt (p.1 ^ 2 + p.2 ^ 2)
  have hr_nn : 0 ≤ r := le_trans (abs_nonneg p.1) (le_max_left _ _)
  have h1mr : 0 ≤ 1 - r ^ 2 := by nlinarith
  by_cases hm : m = 0
  · have hsq0 : p.1 ^ 2 + p.2 ^ 2 = 0 := by
      have := Real.sqrt_eq_zero (by positivity : 0 ≤ p.1 ^ 2 + p.2 ^ 2) |>.mp hm
      exact this
    have hp1 : p.1 = 0 := by nlinarith
    have hp2 : p.2 = 0 := by nlinarith
    have hr0 : r = 0 := by simp [r, hp1, hp2]
    simp [hm, hr0]
  · simp only [hm, ↓reduceIte]
    change (r * p.1 / m) ^ 2 + (r * p.2 / m) ^ 2 + Real.sqrt (1 - r ^ 2) ^ 2 = 1
    have hm2 : m ^ 2 = p.1 ^ 2 + p.2 ^ 2 := Real.sq_sqrt (by positivity)
    have hsqrt2 : Real.sqrt (1 - r ^ 2) ^ 2 = 1 - r ^ 2 := Real.sq_sqrt h1mr
    rw [hsqrt2]
    have hne : m ^ 2 ≠ 0 := pow_ne_zero 2 hm
    field_simp [hm]
    rw [hm2]; ring

lemma sqToHemi_antipodal_bdry {p : ℝ × ℝ} (hbd : max |p.1| |p.2| = 1) :
    sqToHemi (-p.1, -p.2) = (-(sqToHemi p).1, -(sqToHemi p).2.1, -(sqToHemi p).2.2) := by
  unfold sqToHemi
  have hr : max |-p.1| |-p.2| = 1 := by simpa [abs_neg] using hbd
  have hm_eq : Real.sqrt ((-p.1) ^ 2 + (-p.2) ^ 2) = Real.sqrt (p.1 ^ 2 + p.2 ^ 2) := by
    congr 1; ring
  simp only [hr, hbd, hm_eq]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · split_ifs <;> ring
  · split_ifs <;> ring
  · norm_num

lemma continuous_sqToHemi : Continuous sqToHemi := by
  have hr_cont : Continuous (fun p : ℝ × ℝ => max |p.1| |p.2|) :=
    (continuous_abs.comp continuous_fst).max (continuous_abs.comp continuous_snd)
  have hm_cont : Continuous (fun p : ℝ × ℝ => Real.sqrt (p.1 ^ 2 + p.2 ^ 2)) :=
    Real.continuous_sqrt.comp ((continuous_fst.pow 2).add (continuous_snd.pow 2))
  have h3 : Continuous (fun p : ℝ × ℝ => Real.sqrt (1 - (max |p.1| |p.2|) ^ 2)) :=
    Real.continuous_sqrt.comp (continuous_const.sub (hr_cont.pow 2))
  have hcoord : ∀ (coord : ℝ × ℝ → ℝ), Continuous coord → (∀ p, |coord p| ≤ Real.sqrt (p.1 ^ 2 + p.2 ^ 2)) →
      Continuous (fun p : ℝ × ℝ =>
        if Real.sqrt (p.1 ^ 2 + p.2 ^ 2) = 0 then 0
        else max |p.1| |p.2| * coord p / Real.sqrt (p.1 ^ 2 + p.2 ^ 2)) := by
    intro coord hc hle
    rw [continuous_iff_continuousAt]
    intro p₀
    by_cases hm0 : Real.sqrt (p₀.1 ^ 2 + p₀.2 ^ 2) = 0
    · -- At `p₀ = (0, 0)`, bound `|f(p)| ≤ max |p.1| |p.2| → 0`!
      rw [Metric.continuousAt_iff]
      intro ε hε
      have hp0_1 : p₀.1 = 0 := by
        have := (Real.sqrt_eq_zero (by positivity : 0 ≤ p₀.1 ^ 2 + p₀.2 ^ 2)).mp hm0
        nlinarith
      have hp0_2 : p₀.2 = 0 := by
        have := (Real.sqrt_eq_zero (by positivity : 0 ≤ p₀.1 ^ 2 + p₀.2 ^ 2)).mp hm0
        nlinarith
      refine ⟨ε, hε, fun p hp => ?_⟩
      simp only [hm0, ↓reduceIte, Real.dist_eq, sub_zero]
      have hd1 : |p.1| < ε := by
        have h1 : dist p.1 p₀.1 ≤ dist p p₀ := le_max_left _ _
        rw [Real.dist_eq, hp0_1, sub_zero] at h1
        linarith
      have hd2 : |p.2| < ε := by
        have h2 : dist p.2 p₀.2 ≤ dist p p₀ := le_max_right _ _
        rw [Real.dist_eq, hp0_2, sub_zero] at h2
        linarith
      have hrmax : max |p.1| |p.2| < ε := max_lt hd1 hd2
      split_ifs with hmp
      · simpa using hε
      · have hmp_pos : 0 < Real.sqrt (p.1 ^ 2 + p.2 ^ 2) :=
          lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hmp)
        have hbound : |max |p.1| |p.2| * coord p / Real.sqrt (p.1 ^ 2 + p.2 ^ 2)| ≤ max |p.1| |p.2| := by
          rw [abs_div, abs_mul, abs_of_pos hmp_pos, abs_of_nonneg (le_trans (abs_nonneg _) (le_max_left _ _))]
          rw [div_le_iff₀ hmp_pos]
          exact mul_le_mul_of_nonneg_left (hle p) (le_trans (abs_nonneg _) (le_max_left _ _))
        linarith
    · -- Away from `(0, 0)`, `m(p) > 0` on an open neighborhood so the quotient is continuous!
      have hopen : IsOpen {p : ℝ × ℝ | Real.sqrt (p.1 ^ 2 + p.2 ^ 2) ≠ 0} :=
        isOpen_ne.preimage hm_cont
      have hmem : p₀ ∈ {p : ℝ × ℝ | Real.sqrt (p.1 ^ 2 + p.2 ^ 2) ≠ 0} := hm0
      have hquot : ContinuousAt (fun p : ℝ × ℝ => max |p.1| |p.2| * coord p / Real.sqrt (p.1 ^ 2 + p.2 ^ 2)) p₀ :=
        ((hr_cont.continuousAt.mul hc.continuousAt).div hm_cont.continuousAt hm0)
      refine hquot.congr ?_
      filter_upwards [hopen.mem_nhds hmem] with p hp
      have hp' : Real.sqrt (p.1 ^ 2 + p.2 ^ 2) ≠ 0 := hp
      simp only [hp', ↓reduceIte]
  have h1 := hcoord Prod.fst continuous_fst fun p => by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith)
  have h2 := hcoord Prod.snd continuous_snd fun p => by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by nlinarith)
  exact h1.prodMk (h2.prodMk h3)

/-- **The Borsuk–Ulam Theorem on `S²` (1933) (100% from scratch via 2D Tucker's Lemma)**:
    For every continuous map `f : ℝ × ℝ × ℝ → ℝ × ℝ`, there exists a point `p ∈ S²` such that
    `f p = f (-p)`. -/
theorem borsuk_ulam_S2 {f : ℝ × ℝ × ℝ → ℝ × ℝ} (hf : Continuous f) :
    ∃ p ∈ Sphere2, f p = f (-p.1, -p.2.1, -p.2.2) := by
  let Q : Set (ℝ × ℝ) := Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (-1 : ℝ) 1
  have hQ_comp : IsCompact Q := isCompact_Icc.prod isCompact_Icc
  have hQ_mem : ∀ p : ℝ × ℝ, p ∈ Q ↔ max |p.1| |p.2| ≤ 1 := fun p => by
    simp only [Q, Set.mem_prod, Set.mem_Icc, max_le_iff, abs_le]
  let g : ℝ × ℝ → ℝ × ℝ := fun p =>
    let q := sqToHemi p
    let v₁ := f q
    let v₂ := f (-q.1, -q.2.1, -q.2.2)
    (v₁.1 - v₂.1, v₁.2 - v₂.2)
  have hg_cont : Continuous g := by
    have hf1 : Continuous (fun p => f (sqToHemi p)) := hf.comp continuous_sqToHemi
    have hf2 : Continuous (fun p => f (-(sqToHemi p).1, -(sqToHemi p).2.1, -(sqToHemi p).2.2)) :=
      hf.comp ((continuous_fst.comp continuous_sqToHemi).neg.prodMk
        (((continuous_fst.comp (continuous_snd.comp continuous_sqToHemi)).neg).prodMk
          ((continuous_snd.comp (continuous_snd.comp continuous_sqToHemi)).neg)))
    exact ((continuous_fst.comp hf1).sub (continuous_fst.comp hf2)).prodMk
      ((continuous_snd.comp hf1).sub (continuous_snd.comp hf2))
  have hg_anti : ∀ p : ℝ × ℝ, max |p.1| |p.2| = 1 → g (-p.1, -p.2) = (-(g p).1, -(g p).2) := by
    intro p hbd
    dsimp only [g]
    rw [sqToHemi_antipodal_bdry hbd]
    simp only [neg_neg]
    exact Prod.ext (by ring) (by ring)
  by_contra hno
  -- Under `hno`, `g p ≠ (0, 0)` on the compact square `Q`, so `min_{p ∈ Q} max(|(g p).1|, |(g p).2|) = δ > 0`!
  have hg_ne0 : ∀ p ∈ Q, 0 < max |(g p).1| |(g p).2| := by
    intro p hp
    have hmemS := sqToHemi_mem_sphere2 ((hQ_mem p).mp hp)
    by_contra hle; push Not at hle
    have h1 : (g p).1 = 0 := abs_eq_zero.mp (le_antisymm (le_trans (le_max_left _ _) hle) (abs_nonneg _))
    have h2 : (g p).2 = 0 := abs_eq_zero.mp (le_antisymm (le_trans (le_max_right _ _) hle) (abs_nonneg _))
    apply hno
    refine ⟨sqToHemi p, hmemS, Prod.ext (sub_eq_zero.mp h1) (sub_eq_zero.mp h2)⟩
  have hnorm_cont : Continuous (fun p : ℝ × ℝ => max |(g p).1| |(g p).2|) :=
    (continuous_abs.comp (continuous_fst.comp hg_cont)).max
      (continuous_abs.comp (continuous_snd.comp hg_cont))
  have hQ_ne : Q.Nonempty := ⟨(0, 0), by simp [Q]⟩
  obtain ⟨p₀, hp₀Q, hp₀_min⟩ := hQ_comp.exists_isMinOn hQ_ne hnorm_cont.continuousOn
  set δ := max |(g p₀).1| |(g p₀).2|
  have hδ_pos : 0 < δ := hg_ne0 p₀ hp₀Q
  have hδ_le : ∀ p ∈ Q, δ ≤ max |(g p).1| |(g p).2| := fun p hp => hp₀_min hp
  -- Uniform continuity of `g` on the compact square `Q`!
  have hg_uc : UniformContinuousOn g Q := hQ_comp.uniformContinuousOn_of_continuous hg_cont.continuousOn
  rw [Metric.uniformContinuousOn_iff] at hg_uc
  obtain ⟨η, hη_pos, hη⟩ := hg_uc (2 * δ) (by positivity)
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (1 / η)
  let M := max 1 N
  have hM_ge1 : 1 ≤ M := le_max_left 1 N
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_ge1
  have hinv_lt : 1 / (M : ℝ) < η := by
    have h1 : 1 / η < (M : ℝ) := lt_of_lt_of_le hN_gt (Nat.cast_le.mpr (le_max_right 1 N))
    rw [div_lt_iff₀ hM_pos]
    have := (div_lt_iff₀ hη_pos).mp h1
    linarith
  -- Define boundary-antipodal Tucker labeling `c : ℤ × ℤ → Fin 4` on `[-M, M]²`!
  let pt (x y : ℤ) : ℝ × ℝ := ((x : ℝ) / (M : ℝ), (y : ℝ) / (M : ℝ))
  let c : ℤ × ℤ → Fin 4 := fun z =>
    let v := g (pt z.1 z.2)
    if |v.2| ≤ |v.1| then
      if 0 ≤ v.1 then 0 else 2
    else
      if 0 ≤ v.2 then 1 else 3
  have hc_anti : ∀ x y : ℤ, max |x| |y| = (M : ℤ) → c (-x, -y) = opp (c (x, y)) := by
    intro x y hbd
    have hpt_bd : max |(pt x y).1| |(pt x y).2| = 1 := by
      dsimp only [pt]
      rw [abs_div, abs_div, abs_of_pos hM_pos]
      have hmax_div : max (|(x : ℝ)| / (M : ℝ)) (|(y : ℝ)| / (M : ℝ)) = max |(x : ℝ)| |(y : ℝ)| / (M : ℝ) := by
        rcases le_total |(x : ℝ)| |(y : ℝ)| with h | h
        · rw [max_eq_right h, max_eq_right (div_le_div_of_nonneg_right h (le_of_lt hM_pos))]
        · rw [max_eq_left h, max_eq_left (div_le_div_of_nonneg_right h (le_of_lt hM_pos))]
      rw [hmax_div]
      have hmax_r : max |(x : ℝ)| |(y : ℝ)| = (M : ℝ) := by exact_mod_cast hbd
      rw [hmax_r, div_self (ne_of_gt hM_pos)]
    have hpt_neg : pt (-x) (-y) = (-(pt x y).1, -(pt x y).2) := by
      dsimp only [pt]; push_cast; exact Prod.ext (neg_div _ _) (neg_div _ _)
    have hv_neg : g (pt (-x) (-y)) = (-(g (pt x y)).1, -(g (pt x y)).2) := by
      rw [hpt_neg]; exact hg_anti (pt x y) hpt_bd
    have hmem : pt x y ∈ Q := (hQ_mem _).mpr (le_of_eq hpt_bd)
    have hgeδ := hδ_le (pt x y) hmem
    dsimp only [c]
    rw [hv_neg]
    simp only [abs_neg]
    by_cases h12 : |(g (pt x y)).2| ≤ |(g (pt x y)).1|
    · simp only [h12, ↓reduceIte]
      have hv1_ne : (g (pt x y)).1 ≠ 0 := by
        intro h0
        have : max |(g (pt x y)).1| |(g (pt x y)).2| = 0 := by
          rw [max_eq_left h12, h0, abs_zero]
        linarith
      by_cases hpos : 0 ≤ (g (pt x y)).1
      · have hneg : ¬ 0 ≤ -(g (pt x y)).1 := by
          have : 0 < (g (pt x y)).1 := lt_of_le_of_ne hpos (Ne.symm hv1_ne)
          linarith
        simp only [hpos, hneg, ↓reduceIte]; rfl
      · have hneg : 0 ≤ -(g (pt x y)).1 := by linarith
        simp only [hpos, hneg, ↓reduceIte]; rfl
    · simp only [h12, ↓reduceIte]
      have hv2_ne : (g (pt x y)).2 ≠ 0 := by
        intro h0
        have : max |(g (pt x y)).1| |(g (pt x y)).2| = 0 := by
          rw [max_eq_right (le_of_not_ge h12), h0, abs_zero]
        linarith
      by_cases hpos : 0 ≤ (g (pt x y)).2
      · have hneg : ¬ 0 ≤ -(g (pt x y)).2 := by
          have : 0 < (g (pt x y)).2 := lt_of_le_of_ne hpos (Ne.symm hv2_ne)
          linarith
        simp only [hpos, hneg, ↓reduceIte]; rfl
      · have hneg : 0 ≤ -(g (pt x y)).2 := by linarith
        simp only [hpos, hneg, ↓reduceIte]; rfl
  -- Apply 2D Tucker's Lemma!
  obtain ⟨x₁, y₁, x₂, y₂, hx₁, hy₁, hx₂, hy₂, hdx, hdy, hcomp⟩ := tucker_2d hM_ge1 c hc_anti
  have hp1Q : pt x₁ y₁ ∈ Q := (hQ_mem _).mpr (by
    dsimp only [pt]; rw [max_le_iff, abs_div, abs_div, abs_of_pos hM_pos, div_le_one hM_pos, div_le_one hM_pos]
    exact ⟨by exact_mod_cast hx₁, by exact_mod_cast hy₁⟩)
  have hp2Q : pt x₂ y₂ ∈ Q := (hQ_mem _).mpr (by
    dsimp only [pt]; rw [max_le_iff, abs_div, abs_div, abs_of_pos hM_pos, div_le_one hM_pos, div_le_one hM_pos]
    exact ⟨by exact_mod_cast hx₂, by exact_mod_cast hy₂⟩)
  have hdist_lt : dist (pt x₁ y₁) (pt x₂ y₂) < η := by
    have hd1 : dist (pt x₁ y₁).1 (pt x₂ y₂).1 ≤ 1 / (M : ℝ) := by
      dsimp only [pt]; rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos hM_pos]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hdx) (le_of_lt hM_pos)
    have hd2 : dist (pt x₁ y₁).2 (pt x₂ y₂).2 ≤ 1 / (M : ℝ) := by
      dsimp only [pt]; rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos hM_pos]
      exact div_le_div_of_nonneg_right (by exact_mod_cast hdy) (le_of_lt hM_pos)
    have hprod : dist (pt x₁ y₁) (pt x₂ y₂) = max (dist (pt x₁ y₁).1 (pt x₂ y₂).1) (dist (pt x₁ y₁).2 (pt x₂ y₂).2) := rfl
    rw [hprod]
    exact lt_of_le_of_lt (max_le hd1 hd2) hinv_lt
  have hgap_lt : dist (g (pt x₁ y₁)) (g (pt x₂ y₂)) < 2 * δ := hη _ hp1Q _ hp2Q hdist_lt
  -- Yet `c (x₁, y₁) = opp (c (x₂, y₂))` forces `dist (g (pt x₁ y₁)) (g (pt x₂ y₂)) ≥ 2 * δ`!
  have h1δ := hδ_le _ hp1Q
  have h2δ := hδ_le _ hp2Q
  set v₁ := g (pt x₁ y₁)
  set v₂ := g (pt x₂ y₂)
  have hdist_ge : 2 * δ ≤ dist v₁ v₂ := by
    have hge1 : |v₁.1 - v₂.1| ≤ dist v₁ v₂ := by
      rw [← Real.dist_eq]; exact le_max_left _ _
    have hge2 : |v₁.2 - v₂.2| ≤ dist v₁ v₂ := by
      rw [← Real.dist_eq]; exact le_max_right _ _
    change (if |v₁.2| ≤ |v₁.1| then if 0 ≤ v₁.1 then (0 : Fin 4) else 2 else if 0 ≤ v₁.2 then 1 else 3) =
      opp (if |v₂.2| ≤ |v₂.1| then if 0 ≤ v₂.1 then 0 else 2 else if 0 ≤ v₂.2 then 1 else 3) at hcomp
    by_cases a1 : |v₁.2| ≤ |v₁.1| <;> by_cases a2 : |v₂.2| ≤ |v₂.1|
    · simp only [a1, a2, ↓reduceIte] at hcomp
      have hv1_ge : δ ≤ |v₁.1| := by rwa [max_eq_left a1] at h1δ
      have hv2_ge : δ ≤ |v₂.1| := by rwa [max_eq_left a2] at h2δ
      by_cases s1 : 0 ≤ v₁.1 <;> by_cases s2 : 0 ≤ v₂.1 <;> simp only [s1, s2, ↓reduceIte] at hcomp
      · exact (by decide : (0 : Fin 4) ≠ opp 0) hcomp |>.elim
      · rw [abs_of_nonneg s1] at hv1_ge; rw [abs_of_neg (lt_of_not_ge s2)] at hv2_ge
        have : 2 * δ ≤ |v₁.1 - v₂.1| := by rw [abs_of_nonneg (by linarith)]; linarith
        linarith
      · rw [abs_of_neg (lt_of_not_ge s1)] at hv1_ge; rw [abs_of_nonneg s2] at hv2_ge
        have : 2 * δ ≤ |v₁.1 - v₂.1| := by rw [abs_of_neg (by linarith)]; linarith
        linarith
      · exact (by decide : (2 : Fin 4) ≠ opp 2) hcomp |>.elim
    · simp only [a1, a2, ↓reduceIte] at hcomp
      by_cases s1 : 0 ≤ v₁.1 <;> by_cases s2 : 0 ≤ v₂.2 <;> simp only [s1, s2, ↓reduceIte] at hcomp <;>
        exact absurd hcomp (by decide)
    · simp only [a1, a2, ↓reduceIte] at hcomp
      by_cases s1 : 0 ≤ v₁.2 <;> by_cases s2 : 0 ≤ v₂.1 <;> simp only [s1, s2, ↓reduceIte] at hcomp <;>
        exact absurd hcomp (by decide)
    · simp only [a1, a2, ↓reduceIte] at hcomp
      have hv1_ge : δ ≤ |v₁.2| := by rwa [max_eq_right (le_of_not_ge a1)] at h1δ
      have hv2_ge : δ ≤ |v₂.2| := by rwa [max_eq_right (le_of_not_ge a2)] at h2δ
      by_cases s1 : 0 ≤ v₁.2 <;> by_cases s2 : 0 ≤ v₂.2 <;> simp only [s1, s2, ↓reduceIte] at hcomp
      · exact (by decide : (1 : Fin 4) ≠ opp 1) hcomp |>.elim
      · rw [abs_of_nonneg s1] at hv1_ge; rw [abs_of_neg (lt_of_not_ge s2)] at hv2_ge
        have : 2 * δ ≤ |v₁.2 - v₂.2| := by rw [abs_of_nonneg (by linarith)]; linarith
        linarith
      · rw [abs_of_neg (lt_of_not_ge s1)] at hv1_ge; rw [abs_of_nonneg s2] at hv2_ge
        have : 2 * δ ≤ |v₁.2 - v₂.2| := by rw [abs_of_neg (by linarith)]; linarith
        linarith
      · exact (by decide : (3 : Fin 4) ≠ opp 3) hcomp |>.elim
  linarith

/-- **Antipodal No-Map Theorem (`S² ↛_odd S¹`)**:
    There exists NO continuous odd map from `S²` into `S¹`. -/
theorem no_odd_map_S2_to_S1 {g : ℝ × ℝ × ℝ → ℝ × ℝ} (hg : Continuous g)
    (hmaps : ∀ p ∈ Sphere2, g p ∈ Sphere1)
    (hodd : ∀ p ∈ Sphere2, g (-p.1, -p.2.1, -p.2.2) = (-(g p).1, -(g p).2)) : False := by
  obtain ⟨p, hpS, heq⟩ := borsuk_ulam_S2 hg
  rw [hodd p hpS] at heq
  have h1 : (g p).1 = 0 := by have := congrArg Prod.fst heq; dsimp only at this; linarith
  have h2 : (g p).2 = 0 := by have := congrArg Prod.snd heq; dsimp only at this; linarith
  have hS1 := hmaps p hpS
  change (g p).1 ^ 2 + (g p).2 ^ 2 = 1 at hS1
  rw [h1, h2] at hS1
  norm_num at hS1

/-- **Lusternik–Schnirelmann Closed-Cover Theorem on `S²` (1930) (100% from scratch)**:
    For every cover of `S²` by three closed sets `F₁, F₂, F₃ ⊆ ℝ³`, at least one set contains an
    antipodal pair `{p, -p} ⊆ S²`. -/
theorem lusternik_schnirelmann_S2 {F₁ F₂ F₃ : Set (ℝ × ℝ × ℝ)}
    (hF₁ : IsClosed F₁) (hF₂ : IsClosed F₂) (hF₃ : IsClosed F₃)
    (hcov : Sphere2 ⊆ F₁ ∪ F₂ ∪ F₃) :
    (∃ p ∈ Sphere2, p ∈ F₁ ∧ (-p.1, -p.2.1, -p.2.2) ∈ F₁) ∨
    (∃ p ∈ Sphere2, p ∈ F₂ ∧ (-p.1, -p.2.1, -p.2.2) ∈ F₂) ∨
    (∃ p ∈ Sphere2, p ∈ F₃ ∧ (-p.1, -p.2.1, -p.2.2) ∈ F₃) := by
  classical
  have _ := hF₃
  let d₁ : ℝ × ℝ × ℝ → ℝ := fun x => if F₁.Nonempty then Metric.infDist x F₁ else 1
  let d₂ : ℝ × ℝ × ℝ → ℝ := fun x => if F₂.Nonempty then Metric.infDist x F₂ else 1
  have hd₁_cont : Continuous d₁ := by
    by_cases h : F₁.Nonempty
    · simp only [d₁, h, ↓reduceIte]; exact Metric.continuous_infDist_pt F₁
    · simp only [d₁, h, ↓reduceIte]; exact continuous_const
  have hd₂_cont : Continuous d₂ := by
    by_cases h : F₂.Nonempty
    · simp only [d₂, h, ↓reduceIte]; exact Metric.continuous_infDist_pt F₂
    · simp only [d₂, h, ↓reduceIte]; exact continuous_const
  obtain ⟨p, hpS, heq⟩ := borsuk_ulam_S2 (f := fun x => (d₁ x, d₂ x)) (hd₁_cont.prodMk hd₂_cont)
  have heq1 : d₁ p = d₁ (-p.1, -p.2.1, -p.2.2) := congrArg Prod.fst heq
  have heq2 : d₂ p = d₂ (-p.1, -p.2.1, -p.2.2) := congrArg Prod.snd heq
  have hnpS : (-p.1, -p.2.1, -p.2.2) ∈ Sphere2 := by
    change (-p.1) ^ 2 + (-p.2.1) ^ 2 + (-p.2.2) ^ 2 = 1
    have := hpS; change p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 = 1 at this; linarith
  by_cases h1 : d₁ p = 0
  · left
    have hne1 : F₁.Nonempty := by
      by_contra hempty; simp [d₁, hempty] at h1
    simp only [d₁, hne1, ↓reduceIte] at h1 heq1
    exact ⟨p, hpS, (hF₁.mem_iff_infDist_zero hne1).mpr h1,
      (hF₁.mem_iff_infDist_zero hne1).mpr (heq1 ▸ h1)⟩
  · by_cases h2 : d₂ p = 0
    · right; left
      have hne2 : F₂.Nonempty := by
        by_contra hempty; simp [d₂, hempty] at h2
      simp only [d₂, hne2, ↓reduceIte] at h2 heq2
      exact ⟨p, hpS, (hF₂.mem_iff_infDist_zero hne2).mpr h2,
        (hF₂.mem_iff_infDist_zero hne2).mpr (heq2 ▸ h2)⟩
    · right; right
      have hp_not1 : p ∉ F₁ := fun hm => by
        have hne1 : F₁.Nonempty := ⟨p, hm⟩
        apply h1; simp only [d₁, hne1, ↓reduceIte]; exact (hF₁.mem_iff_infDist_zero hne1).mp hm
      have hnp_not1 : (-p.1, -p.2.1, -p.2.2) ∉ F₁ := fun hm => by
        have hne1 : F₁.Nonempty := ⟨_, hm⟩
        apply h1; rw [heq1]; simp only [d₁, hne1, ↓reduceIte]; exact (hF₁.mem_iff_infDist_zero hne1).mp hm
      have hp_not2 : p ∉ F₂ := fun hm => by
        have hne2 : F₂.Nonempty := ⟨p, hm⟩
        apply h2; simp only [d₂, hne2, ↓reduceIte]; exact (hF₂.mem_iff_infDist_zero hne2).mp hm
      have hnp_not2 : (-p.1, -p.2.1, -p.2.2) ∉ F₂ := fun hm => by
        have hne2 : F₂.Nonempty := ⟨_, hm⟩
        apply h2; rw [heq2]; simp only [d₂, hne2, ↓reduceIte]; exact (hF₂.mem_iff_infDist_zero hne2).mp hm
      have hp3 : p ∈ F₃ := by
        rcases hcov hpS with (h | h) | h
        · exact (hp_not1 h).elim
        · exact (hp_not2 h).elim
        · exact h
      have hnp3 : (-p.1, -p.2.1, -p.2.2) ∈ F₃ := by
        rcases hcov hnpS with (h | h) | h
        · exact (hnp_not1 h).elim
        · exact (hnp_not2 h).elim
        · exact h
      exact ⟨p, hpS, hp3, hnp3⟩

end TuckerBorsukUlam
