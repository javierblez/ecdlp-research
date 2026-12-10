/-
  WeightedMacaulayLowerBound.lean

  Core Lean 4 formalization of the S-00211 weighted Macaulay monomial-count
  Omega(B^3) column lower bound for symmetric Semaev S_4~ systems with
  elementary-symmetric weights (deg e_1, deg e_2, deg e_3) = (1, 2, 3).

  Zero imports, self-contained core Lean 4 proof.
-/

namespace WeightedMacaulay

/-- Exact count of pairs (a, b) in Nat x Nat with a + 2*b <= M. -/
def wmon2 : Nat → Nat
  | 0 => 1
  | 1 => 2
  | M + 2 => (M + 3) + wmon2 M

/-- Exact count of triples (a, b, c) in Nat^3 with a + 2*b + 3*c <= D. -/
def WMon : Nat → Nat
  | 0 => 1
  | 1 => 2
  | 2 => 4
  | D + 3 => wmon2 (D + 3) + WMon D

/-- Explicit list of all (a, b) with a + 2*b <= M, grouped by b. -/
def wmon2ListAux : Nat → Nat → List (Nat × Nat)
  | 0, b => [(0, b)]
  | 1, b => [(0, b), (1, b)]
  | M + 2, b => (List.range (M + 3)).map (fun a => (a, b)) ++ wmon2ListAux M (b + 1)

/-- Explicit list of all (a, b) with a + 2*b <= M. -/
def wmon2List (M : Nat) : List (Nat × Nat) :=
  wmon2ListAux M 0

/-- Explicit list of all (a, b, c) with a + 2*b + 3*c <= D, grouped by c. -/
def wmonListAux : Nat → Nat → List (Nat × Nat × Nat)
  | 0, c => (wmon2List 0).map (fun p => (p.1, p.2, c))
  | 1, c => (wmon2List 1).map (fun p => (p.1, p.2, c))
  | 2, c => (wmon2List 2).map (fun p => (p.1, p.2, c))
  | D + 3, c => (wmon2List (D + 3)).map (fun p => (p.1, p.2, c)) ++ wmonListAux D (c + 1)

/-- Explicit enumeration of all triples (a, b, c) with a + 2*b + 3*c <= D. -/
def wmonList (D : Nat) : List (Nat × Nat × Nat) :=
  wmonListAux D 0

/-- Helper: mapping an injective function preserves Nodup. -/
theorem nodup_map_inj {α β : Type} {f : α → β} {l : List α}
    (hf : ∀ x y, f x = f y → x = y) (hl : l.Nodup) : (l.map f).Nodup := by
  induction hl with
  | nil => exact List.Pairwise.nil
  | @cons x xs hnotin _ ih =>
    refine List.Pairwise.cons ?_ ih
    intro y hy
    simp [List.mem_map] at hy
    rcases hy with ⟨z, hz, rfl⟩
    intro heq
    exact hnotin z hz (hf x z heq)

/-- Every entry of wmon2ListAux M b0 satisfies b >= b0 and a + 2*(b - b0) <= M. -/
theorem wmon2ListAux_sound (M b0 : Nat) :
    ∀ p ∈ wmon2ListAux M b0, p.2 ≥ b0 ∧ p.1 + 2 * (p.2 - b0) ≤ M := by
  induction M using Nat.strongRecOn generalizing b0 with
  | ind M ih =>
    match M with
    | 0 =>
      intro p hp
      simp [wmon2ListAux] at hp
      subst hp
      omega
    | 1 =>
      intro p hp
      simp [wmon2ListAux] at hp
      rcases hp with rfl | rfl <;> omega
    | m + 2 =>
      intro p hp
      simp [wmon2ListAux] at hp
      rcases hp with ⟨a, ha, rfl⟩ | htail
      · omega
      · have h := ih m (by omega) (b0 + 1) p htail
        omega

/-- Every pair (a, b) with b >= b0 and a + 2*(b - b0) <= M appears in wmon2ListAux M b0. -/
theorem wmon2ListAux_complete (M b0 : Nat) :
    ∀ a b : Nat, b ≥ b0 → a + 2 * (b - b0) ≤ M → (a, b) ∈ wmon2ListAux M b0 := by
  induction M using Nat.strongRecOn generalizing b0 with
  | ind M ih =>
    match M with
    | 0 =>
      intro a b hb hle
      have ha : a = 0 := by omega
      have hbb : b = b0 := by omega
      subst ha; subst hbb
      simp [wmon2ListAux]
    | 1 =>
      intro a b hb hle
      have hbb : b = b0 := by omega
      subst hbb
      have ha : a = 0 ∨ a = 1 := by omega
      rcases ha with rfl | rfl <;> simp [wmon2ListAux]
    | m + 2 =>
      intro a b hb hle
      simp [wmon2ListAux]
      by_cases hbeq : b = b0
      · left
        subst hbeq
        exact ⟨a, by omega, rfl, rfl⟩
      · right
        exact ih m (by omega) (b0 + 1) a b (by omega) (by omega)

/-- wmon2ListAux M b0 has no duplicate entries. -/
theorem wmon2ListAux_nodup (M b0 : Nat) : (wmon2ListAux M b0).Nodup := by
  induction M using Nat.strongRecOn generalizing b0 with
  | ind M ih =>
    match M with
    | 0 => simp [wmon2ListAux]
    | 1 => simp [wmon2ListAux]
    | m + 2 =>
      rw [wmon2ListAux, List.nodup_append]
      refine ⟨?_, ih m (by omega) (b0 + 1), ?_⟩
      · exact nodup_map_inj (fun x y h => by injection h) List.nodup_range
      · intro p hp1 q hp2 hpq
        subst hpq
        simp at hp1
        rcases hp1 with ⟨a, _, rfl⟩
        have h := wmon2ListAux_sound m (b0 + 1) (a, b0) hp2
        omega

/-- Length of wmon2ListAux M b0 equals wmon2 M. -/
theorem wmon2ListAux_length (M b0 : Nat) : (wmon2ListAux M b0).length = wmon2 M := by
  induction M using Nat.strongRecOn generalizing b0 with
  | ind M ih =>
    match M with
    | 0 => rfl
    | 1 => rfl
    | m + 2 =>
      simp [wmon2ListAux, wmon2, ih m (by omega) (b0 + 1)]

/-- wmon2 M is the exact cardinality of {(a, b) | a + 2*b <= M}. -/
theorem wmon2_eq_list_length (M : Nat) : wmon2 M = (wmon2List M).length :=
  (wmon2ListAux_length M 0).symm

/-- Soundness of wmonListAux D c0. -/
theorem wmonListAux_sound (D c0 : Nat) :
    ∀ t ∈ wmonListAux D c0, t.2.2 ≥ c0 ∧ t.1 + 2 * t.2.1 + 3 * (t.2.2 - c0) ≤ D := by
  induction D using Nat.strongRecOn generalizing c0 with
  | ind D ih =>
    match D with
    | 0 =>
      intro t ht
      simp [wmonListAux] at ht
      rcases ht with ⟨a, b, hab, rfl⟩
      have h := wmon2ListAux_sound 0 0 (a, b) hab
      dsimp at h ⊢
      omega
    | 1 =>
      intro t ht
      simp [wmonListAux] at ht
      rcases ht with ⟨a, b, hab, rfl⟩
      have h := wmon2ListAux_sound 1 0 (a, b) hab
      dsimp at h ⊢
      omega
    | 2 =>
      intro t ht
      simp [wmonListAux] at ht
      rcases ht with ⟨a, b, hab, rfl⟩
      have h := wmon2ListAux_sound 2 0 (a, b) hab
      dsimp at h ⊢
      omega
    | d + 3 =>
      intro t ht
      simp [wmonListAux] at ht
      rcases ht with ⟨a, b, hab, rfl⟩ | htail
      · have h := wmon2ListAux_sound (d + 3) 0 (a, b) hab
        dsimp at h ⊢
        omega
      · have h := ih d (by omega) (c0 + 1) t htail
        omega

/-- Completeness of wmonListAux D c0. -/
theorem wmonListAux_complete (D c0 : Nat) :
    ∀ a b c : Nat, c ≥ c0 → a + 2 * b + 3 * (c - c0) ≤ D → (a, b, c) ∈ wmonListAux D c0 := by
  induction D using Nat.strongRecOn generalizing c0 with
  | ind D ih =>
    match D with
    | 0 =>
      intro a b c hc hle
      have hcc : c = c0 := by omega
      subst hcc
      rw [wmonListAux, List.mem_map]
      exact ⟨(a, b), wmon2ListAux_complete 0 0 a b (by omega) (by omega), rfl⟩
    | 1 =>
      intro a b c hc hle
      have hcc : c = c0 := by omega
      subst hcc
      rw [wmonListAux, List.mem_map]
      exact ⟨(a, b), wmon2ListAux_complete 1 0 a b (by omega) (by omega), rfl⟩
    | 2 =>
      intro a b c hc hle
      have hcc : c = c0 := by omega
      subst hcc
      rw [wmonListAux, List.mem_map]
      exact ⟨(a, b), wmon2ListAux_complete 2 0 a b (by omega) (by omega), rfl⟩
    | d + 3 =>
      intro a b c hc hle
      rw [wmonListAux, List.mem_append]
      by_cases hceq : c = c0
      · left
        subst hceq
        rw [List.mem_map]
        exact ⟨(a, b), wmon2ListAux_complete (d + 3) 0 a b (by omega) (by omega), rfl⟩
      · right
        exact ih d (by omega) (c0 + 1) a b c (by omega) (by omega)

/-- wmonListAux D c0 has no duplicate triples. -/
theorem wmonListAux_nodup (D c0 : Nat) : (wmonListAux D c0).Nodup := by
  induction D using Nat.strongRecOn generalizing c0 with
  | ind D ih =>
    match D with
    | 0 =>
      exact nodup_map_inj (fun p q h => by cases p; cases q; injection h with h1 h2; injection h2 with h3 _; subst h1; subst h3; rfl) (wmon2ListAux_nodup 0 0)
    | 1 =>
      exact nodup_map_inj (fun p q h => by cases p; cases q; injection h with h1 h2; injection h2 with h3 _; subst h1; subst h3; rfl) (wmon2ListAux_nodup 1 0)
    | 2 =>
      exact nodup_map_inj (fun p q h => by cases p; cases q; injection h with h1 h2; injection h2 with h3 _; subst h1; subst h3; rfl) (wmon2ListAux_nodup 2 0)
    | d + 3 =>
      rw [wmonListAux, List.nodup_append]
      refine ⟨?_, ih d (by omega) (c0 + 1), ?_⟩
      · exact nodup_map_inj (fun p q h => by cases p; cases q; injection h with h1 h2; injection h2 with h3 _; subst h1; subst h3; rfl) (wmon2ListAux_nodup (d + 3) 0)
      · intro t ht1 u ht2 htu
        subst htu
        simp at ht1
        rcases ht1 with ⟨a, b, _, rfl⟩
        have h := wmonListAux_sound d (c0 + 1) (a, b, c0) ht2
        dsimp at h
        omega

/-- Exact length identity: (wmonListAux D c0).length = WMon D. -/
theorem wmonListAux_length (D c0 : Nat) : (wmonListAux D c0).length = WMon D := by
  induction D using Nat.strongRecOn generalizing c0 with
  | ind D ih =>
    match D with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl
    | d + 3 =>
      simp [wmonListAux, WMon, wmon2List, wmon2ListAux_length, ih d (by omega) (c0 + 1)]

/-- Certification theorem: wmonList D is duplicate-free, contains exactly the
    triples (a, b, c) with a + 2*b + 3*c <= D, and has length WMon D. -/
theorem wmon_exact_cardinality (D : Nat) :
    (wmonList D).Nodup ∧
    (∀ a b c : Nat, (a, b, c) ∈ wmonList D ↔ a + 2 * b + 3 * c ≤ D) ∧
    WMon D = (wmonList D).length := by
  refine ⟨wmonListAux_nodup D 0, ?_, (wmonListAux_length D 0).symm⟩
  intro a b c
  constructor
  · intro h
    have hs := wmonListAux_sound D 0 (a, b, c) h
    dsimp at hs
    omega
  · intro hle
    exact wmonListAux_complete D 0 a b c (Nat.zero_le c) (by omega)

/-- Exact closed form for 2D weighted count: 4 * wmon2 M = (M + 2)^2 - M % 2. -/
theorem four_mul_wmon2_exact (M : Nat) :
    4 * wmon2 M + M % 2 = (M + 2) * (M + 2) := by
  induction M using Nat.strongRecOn with
  | ind M ih =>
    match M with
    | 0 => decide
    | 1 => decide
    | m + 2 =>
      have h := ih m (by omega)
      simp only [wmon2]
      have hmod : (m + 2) % 2 = m % 2 := by omega
      rw [hmod]
      grind

/-- Sharp quadratic lower bound on wmon2: 4 * wmon2 M >= (M + 1) * (M + 3). -/
theorem four_mul_wmon2_ge (M : Nat) :
    4 * wmon2 M ≥ (M + 1) * (M + 3) := by
  have h := four_mul_wmon2_exact M
  have hmod : M % 2 ≤ 1 := by omega
  grind

/-- Monotonicity of wmon2. -/
theorem wmon2_mono_step (M : Nat) : wmon2 M ≤ wmon2 (M + 1) := by
  induction M using Nat.strongRecOn with
  | ind M ih =>
    match M with
    | 0 => decide
    | 1 => decide
    | m + 2 =>
      have h : m + 2 + 1 = (m + 1) + 2 := by omega
      rw [h]
      simp only [wmon2]
      have hih := ih m (by omega)
      omega

/-- Monotonicity of WMon by single step. -/
theorem WMon_mono_step (D : Nat) : WMon D ≤ WMon (D + 1) := by
  induction D using Nat.strongRecOn with
  | ind D ih =>
    match D with
    | 0 => decide
    | 1 => decide
    | 2 => decide
    | d + 3 =>
      have h : d + 3 + 1 = (d + 1) + 3 := by omega
      rw [h]
      simp only [WMon]
      have h1 : wmon2 (d + 3) ≤ wmon2 (d + 1 + 3) := by
        have hstep := wmon2_mono_step (d + 3)
        have heq : d + 3 + 1 = d + 1 + 3 := by omega
        rw [← heq]
        exact hstep
      have h2 := ih d (by omega)
      omega

/-- General monotonicity of WMon. -/
theorem WMon_mono {D1 D2 : Nat} (h : D1 ≤ D2) : WMon D1 ≤ WMon D2 := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (WMon_mono_step _)

/-- Strong cubic lower bound: 36 * WMon D >= (D + 3)^3 for all D : Nat. -/
theorem thirty_six_mul_WMon_ge_cube_plus_three (D : Nat) :
    36 * WMon D ≥ (D + 3) ^ 3 := by
  induction D using Nat.strongRecOn with
  | ind D ih =>
    match D with
    | 0 => decide
    | 1 => decide
    | 2 => decide
    | d + 3 =>
      have hprev := ih d (by omega)
      have hw := four_mul_wmon2_ge (d + 3)
      simp only [WMon]
      grind

/-- Direct cubic lower bound: 36 * WMon D >= D^3 for all D : Nat. -/
theorem thirty_six_mul_WMon_ge_cube (D : Nat) :
    36 * WMon D ≥ D ^ 3 := by
  have h := thirty_six_mul_WMon_ge_cube_plus_three D
  grind

/-- Main S-00211 Macaulay column lower bound:
    Whenever D >= 3*B + 2, 4 * WMon D >= 3 * B^3 + 15 * B^2 + 25 * B + 13. -/
theorem macaulay_cubic_column_lower_bound_strong {B D : Nat} (hD : D ≥ 3 * B + 2) :
    4 * WMon D ≥ 3 * B ^ 3 + 15 * B ^ 2 + 25 * B + 13 := by
  have hmono : WMon (3 * B + 2) ≤ WMon D := WMon_mono hD
  have h36 : 36 * WMon (3 * B + 2) ≥ (3 * B + 5) ^ 3 :=
    thirty_six_mul_WMon_ge_cube_plus_three (3 * B + 2)
  have h36D : 36 * WMon D ≥ (3 * B + 5) ^ 3 := by omega
  grind

/-- Clean headline S-00211 column floor:
    Whenever D >= 3*B + 2, 4 * WMon D >= 3 * B^3 (i.e. WMon D >= (3/4) * B^3). -/
theorem macaulay_cubic_column_lower_bound {B D : Nat} (hD : D ≥ 3 * B + 2) :
    4 * WMon D ≥ 3 * B ^ 3 := by
  have h := macaulay_cubic_column_lower_bound_strong hD
  omega

/-- Kernel-verified exact small values of WMon(D) for D = 0..12. -/
theorem WMon_small_values :
    WMon 0 = 1 ∧
    WMon 1 = 2 ∧
    WMon 2 = 4 ∧
    WMon 3 = 7 ∧
    WMon 4 = 11 ∧
    WMon 5 = 16 ∧
    WMon 6 = 23 ∧
    WMon 7 = 31 ∧
    WMon 8 = 41 ∧
    WMon 9 = 53 ∧
    WMon 10 = 67 ∧
    WMon 11 = 83 ∧
    WMon 12 = 102 := by
  decide

/-- Kernel-verified exact small values at D = 3*B + 2 for B = 1, 2, 3. -/
theorem WMon_s00211_checkpoints :
    WMon 5 = 16 ∧
    WMon 8 = 41 ∧
    WMon 11 = 83 := by
  decide

end WeightedMacaulay
