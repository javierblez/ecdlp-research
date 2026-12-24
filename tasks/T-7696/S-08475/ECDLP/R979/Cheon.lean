import Mathlib

/-!
# T-7696: Cheon Auxiliary-Input MITM Recovery Theorem in `ZMod r`

Standalone Lean 4 + Mathlib formalization (`ECDLP/R979/Cheon.lean`, namespace `ECDLP.R979`)
over `ZMod r` with `r` prime, modelling an order-`r` cyclic subgroup additively with generator
`P = (1 : ZMod r)` and auxiliary input `A = d⁻¹` (`(d : ZMod r) * A = 1`), plus a bridge to
arbitrary prime-order `ZMod r`-modules `G`.

Main theorems:
- `cheon_exists` / `cheon_exists_strict`: `0 < d < m * m` implies `d = d1 + d2 * m` with
  `d1 = d % m < m` and `d2 = d / m < m` (hence `d2 ≤ m`).
- `cheon_unique_val`: for `d1 < m + 1`, `d2 ≤ m`, `e1 < m + 1`, `e2 ≤ m` and `m * (m + 2) < r`,
  `(d1 + d2 * m : ℤ) ≡ (e1 + e2 * m : ℤ) [ZMOD r]` implies `d1 + d2 * m = e1 + e2 * m`.
- `cheon_unique` / `cheon_unique_zmod`: for baby-table digits `d1 < m`, `e1 < m` and
  `d2 ≤ m`, `e2 ≤ m` with `m * (m + 2) < r`, modular equality mod `r` implies both
  `d1 = e1` and `d2 = e2`. (We also record `cheon_digit_nonunique_at_m` showing that allowing
  `d1 = m` permits `m + 0 * m = 0 + 1 * m` with distinct digits even in `ℕ`, while the value
  `d1 + d2 * m` remains unique.)
- `cheon_cost` / `cheon_cost_tables` / `cheon_sqrt_choice`: baby table has `m` entries,
  giant scan has `m + 1` entries, total evaluations `= 2 * m + 1` (`= 2 * Nat.sqrt d + 3`
  when `m = Nat.sqrt d + 1`).
- `cheon_recover` / `cheon_recover_unique`: given `(d : ZMod r) * A = 1`, `0 < d < m * m`,
  and `m * (m + 2) < r`, there is a unique MITM collision `(j : Fin m, i : Fin (m + 1))`
  between `babyEntry A j = 1 - j * A` and `giantEntry A m i = (i * m) * A`, and it recovers
  `d = j.1 + i.1 * m` exactly in `[0, m * (m + 1))`.
- `cheon_recover_module`: exact transfer to any `[AddCommGroup G] [Module (ZMod r) G]` with
  generator `P ≠ 0` and auxiliary `A` satisfying `(d : ZMod r) • A = P`.
-/

namespace ECDLP.R979

/-- Baby-step entry `P - j • A` in `ZMod r` (with generator `P = 1`). -/
def babyEntry {r : ℕ} (A : ZMod r) (j : ℕ) : ZMod r :=
  1 - (j : ZMod r) * A

/-- Giant-step entry `(i * m) • A` in `ZMod r`. -/
def giantEntry {r : ℕ} (A : ZMod r) (m i : ℕ) : ZMod r :=
  ((i * m : ℕ) : ZMod r) * A

/-- Baby-step table of size `m`. -/
def babyTable {r : ℕ} (A : ZMod r) (m : ℕ) : Fin m → ZMod r :=
  fun j => babyEntry A j.1

/-- Giant-step scan of size `m + 1`. -/
def giantTable {r : ℕ} (A : ZMod r) (m : ℕ) : Fin (m + 1) → ZMod r :=
  fun i => giantEntry A m i.1

/-- (a) Decomposition existence with strict bound `d2 < m`:
`0 < d < m * m` implies `d = (d % m) + (d / m) * m` with `d % m < m` and `d / m < m`. -/
theorem cheon_exists_strict {d m : ℕ} (hd_pos : 0 < d) (hd_lt : d < m * m) :
    ∃ d1 d2 : ℕ, d1 < m ∧ d2 < m ∧ d = d1 + d2 * m := by
  have hm_pos : 0 < m := by
    by_contra h
    have hm0 : m = 0 := by omega
    subst hm0
    omega
  refine ⟨d % m, d / m, Nat.mod_lt d hm_pos, ?_, ?_⟩
  · exact Nat.div_lt_of_lt_mul hd_lt
  · have hdiv := Nat.div_add_mod d m
    have hmul : m * (d / m) = (d / m) * m := Nat.mul_comm m (d / m)
    omega

/-- (a') Decomposition existence in the exact task statement form:
`0 < d < m * m` implies `d = d1 + d2 * m` with `0 ≤ d1 < m` and `0 ≤ d2 ≤ m`. -/
theorem cheon_exists {d m : ℕ} (hd_pos : 0 < d) (hd_lt : d < m * m) :
    ∃ d1 d2 : ℕ, d1 < m ∧ d2 ≤ m ∧ d = d1 + d2 * m := by
  obtain ⟨d1, d2, h1, h2, hEq⟩ := cheon_exists_strict hd_pos hd_lt
  exact ⟨d1, d2, h1, Nat.le_of_lt h2, hEq⟩

/-- Pure integer window lemma: if `a, b < r` and `(a : ℤ) ≡ (b : ℤ) [ZMOD (r : ℤ)]`,
then `a = b`. -/
theorem nat_eq_of_int_modEq {r a b : ℕ} (ha : a < r) (hb : b < r)
    (hmod : (a : ℤ) ≡ (b : ℤ) [ZMOD (r : ℤ)]) : a = b := by
  have hdvd : (r : ℤ) ∣ ((a : ℤ) - (b : ℤ)) := (Int.modEq_iff_dvd.mp hmod.symm)
  rcases hdvd with ⟨k, hk⟩
  have hlt : |(a : ℤ) - (b : ℤ)| < (r : ℤ) := by
    rw [abs_lt]
    omega
  have hk0 : k = 0 := by
    by_contra hkne
    have hge1 : (1 : ℤ) ≤ |k| := Int.one_le_abs hkne
    have hr0 : (0 : ℤ) ≤ (r : ℤ) := by omega
    have habs : |(a : ℤ) - (b : ℤ)| = (r : ℤ) * |k| := by
      rw [hk, abs_mul, abs_of_nonneg hr0]
    have hge : (r : ℤ) ≤ |(a : ℤ) - (b : ℤ)| := by
      rw [habs]
      nlinarith
    linarith
  have hab : (a : ℤ) - (b : ℤ) = 0 := by rw [hk, hk0, mul_zero]
  omega

/-- Upper window bound for `d1 < m + 1` and `d2 ≤ m`:
`d1 + d2 * m ≤ m * (m + 1) ≤ m * (m + 2)`. -/
theorem cheon_window_le {d1 d2 m : ℕ} (hd1 : d1 < m + 1) (hd2 : d2 ≤ m) :
    d1 + d2 * m ≤ m * (m + 2) := by
  have hd1' : d1 ≤ m := Nat.le_of_lt_succ hd1
  have hmul : d2 * m ≤ m * m := Nat.mul_le_mul_right m hd2
  nlinarith

/-- Strict window bound `d1 + d2 * m < m * (m + 1)` when `d1 < m` and `d2 ≤ m`. -/
theorem cheon_window_lt {d1 d2 m : ℕ} (hd1 : d1 < m) (hd2 : d2 ≤ m) :
    d1 + d2 * m < m * (m + 1) := by
  have hmul : d2 * m ≤ m * m := Nat.mul_le_mul_right m hd2
  nlinarith

/-- (b1) Value uniqueness under `d1, e1 < m + 1`, `d2, e2 ≤ m`, and `m * (m + 2) < r`:
congruence mod `r` forces exact equality `d1 + d2 * m = e1 + e2 * m` in `ℕ`. -/
theorem cheon_unique_val {r m d1 d2 e1 e2 : ℕ}
    (hd1 : d1 < m + 1) (hd2 : d2 ≤ m)
    (he1 : e1 < m + 1) (he2 : e2 ≤ m)
    (hmr : m * (m + 2) < r)
    (hmod : ((d1 + d2 * m : ℕ) : ℤ) ≡ ((e1 + e2 * m : ℕ) : ℤ) [ZMOD (r : ℤ)]) :
    d1 + d2 * m = e1 + e2 * m := by
  have hlt1 : d1 + d2 * m < r := lt_of_le_of_lt (cheon_window_le hd1 hd2) hmr
  have hlt2 : e1 + e2 * m < r := lt_of_le_of_lt (cheon_window_le he1 he2) hmr
  exact nat_eq_of_int_modEq hlt1 hlt2 hmod

/-- (b2) Full digit uniqueness (`d1 = e1 ∧ d2 = e2`) for baby-table digits `d1, e1 < m`
and giant indices `d2, e2 ≤ m` under `m * (m + 2) < r`. -/
theorem cheon_unique {r m d1 d2 e1 e2 : ℕ}
    (hd1 : d1 < m) (hd2 : d2 ≤ m)
    (he1 : e1 < m) (he2 : e2 ≤ m)
    (hmr : m * (m + 2) < r)
    (hmod : ((d1 + d2 * m : ℕ) : ℤ) ≡ ((e1 + e2 * m : ℕ) : ℤ) [ZMOD (r : ℤ)]) :
    d1 = e1 ∧ d2 = e2 := by
  have heq : d1 + d2 * m = e1 + e2 * m :=
    cheon_unique_val (Nat.lt_succ_of_lt hd1) hd2 (Nat.lt_succ_of_lt he1) he2 hmr hmod
  have hm_pos : 0 < m := lt_of_le_of_lt (Nat.zero_le d1) hd1
  have h1 : d1 = e1 := by
    have hmod1 : (d1 + d2 * m) % m = d1 := by
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hd1]
    have hmod2 : (e1 + e2 * m) % m = e1 := by
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt he1]
    rw [← hmod1, heq, hmod2]
  have h2 : d2 = e2 := by
    rw [h1] at heq
    have hmul : d2 * m = e2 * m := Nat.add_left_cancel heq
    exact Nat.eq_of_mul_eq_mul_right hm_pos hmul
  exact ⟨h1, h2⟩

/-- `ZMod r` version of `cheon_unique`. -/
theorem cheon_unique_zmod {r m d1 d2 e1 e2 : ℕ}
    (hd1 : d1 < m) (hd2 : d2 ≤ m)
    (he1 : e1 < m) (he2 : e2 ≤ m)
    (hmr : m * (m + 2) < r)
    (hmod : ((d1 + d2 * m : ℕ) : ZMod r) = ((e1 + e2 * m : ℕ) : ZMod r)) :
    d1 = e1 ∧ d2 = e2 := by
  have hnat : (d1 + d2 * m) ≡ (e1 + e2 * m) [MOD r] :=
    (ZMod.natCast_eq_natCast_iff _ _ r).mp hmod
  have hint : ((d1 + d2 * m : ℕ) : ℤ) ≡ ((e1 + e2 * m : ℕ) : ℤ) [ZMOD (r : ℤ)] :=
    Int.natCast_modEq_iff.mpr hnat
  exact cheon_unique hd1 hd2 he1 he2 hmr hint

/-- Boundary remark: if `d1 = m` were allowed (`d1 < m + 1`), digit representation is not
unique (`m + 0 * m = 0 + 1 * m`), though the recovered scalar value `d1 + d2 * m` is still
unique by `cheon_unique_val`. -/
theorem cheon_digit_nonunique_at_m {m : ℕ} (hm : 1 ≤ m) :
    m < m + 1 ∧ 0 ≤ m ∧ 0 < m + 1 ∧ 1 ≤ m ∧
    m + 0 * m = 0 + 1 * m ∧ m ≠ 0 ∧ (0 : ℕ) ≠ 1 := by
  refine ⟨Nat.lt_succ_self m, Nat.zero_le m, Nat.succ_pos m, hm, ?_, ?_, by decide⟩
  · ring
  · omega

/-- (c) Exact evaluation cost: baby table of `m` entries plus giant scan of `m + 1` entries
equals `2 * m + 1` group evaluations. -/
theorem cheon_cost (m : ℕ) :
    Fintype.card (Fin m) + Fintype.card (Fin (m + 1)) = 2 * m + 1 := by
  simp
  omega

/-- Table-length formulation of `cheon_cost` for `babyTable` and `giantTable`. -/
theorem cheon_cost_tables {r : ℕ} (A : ZMod r) (m : ℕ) :
    (List.ofFn (babyTable A m)).length + (List.ofFn (giantTable A m)).length = 2 * m + 1 := by
  simp
  omega

/-- Concrete `O(√d)` parameter choice: `m = Nat.sqrt d + 1` satisfies `d < m * m` and yields
`2 * Nat.sqrt d + 3` evaluations. -/
theorem cheon_sqrt_choice (d : ℕ) :
    let m := Nat.sqrt d + 1
    d < m * m ∧ Fintype.card (Fin m) + Fintype.card (Fin (m + 1)) = 2 * Nat.sqrt d + 3 := by
  refine ⟨?_, ?_⟩
  · exact Nat.lt_succ_sqrt d
  · simp
    omega

/-- Algebraic MITM collision equivalence in `ZMod r` (for `r` prime) given `(d : ZMod r) * A = 1`:
`babyEntry A j = giantEntry A m i ↔ ((j + i * m : ℕ) : ZMod r) = (d : ZMod r)`. -/
theorem cheon_mitm_iff {r : ℕ} [Fact (Nat.Prime r)] {A : ZMod r} {d m j i : ℕ}
    (haux : (d : ZMod r) * A = 1) :
    babyEntry A j = giantEntry A m i ↔ ((j + i * m : ℕ) : ZMod r) = (d : ZMod r) := by
  have hAne : A ≠ 0 := by
    intro hA0
    rw [hA0, mul_zero] at haux
    exact zero_ne_one haux
  unfold babyEntry giantEntry
  constructor
  · intro hcol
    have hmul : ((j + i * m : ℕ) : ZMod r) * A = (d : ZMod r) * A := by
      rw [Nat.cast_add, haux]
      linear_combination -hcol
    exact mul_right_cancel₀ hAne hmul
  · intro heq
    have hmul : ((j + i * m : ℕ) : ZMod r) * A = 1 := by
      rw [heq, haux]
    rw [Nat.cast_add] at hmul
    linear_combination -hmul

/-- (d1) Soundness of every MITM collision: if `(j, i)` satisfies `babyEntry A j = giantEntry A m i`,
then `j + i * m = d`, `j = d % m`, `i = d / m`, and `j + i * m < m * (m + 1)`. -/
theorem cheon_recover_sound {r : ℕ} [Fact (Nat.Prime r)] {A : ZMod r} {d m : ℕ}
    (_hd_pos : 0 < d) (hd_lt : d < m * m) (hmr : m * (m + 2) < r)
    (haux : (d : ZMod r) * A = 1)
    (j : Fin m) (i : Fin (m + 1))
    (hcol : babyTable A m j = giantTable A m i) :
    j.1 + i.1 * m = d ∧ j.1 = d % m ∧ i.1 = d / m ∧ j.1 + i.1 * m < m * (m + 1) := by
  have hmod : ((j.1 + i.1 * m : ℕ) : ZMod r) = (d : ZMod r) :=
    (cheon_mitm_iff haux).mp hcol
  have hm_pos : 0 < m := lt_of_le_of_lt (Nat.zero_le j.1) j.2
  have hd_eq : d % m + (d / m) * m = d := by
    have h := Nat.div_add_mod d m
    have hcomm : m * (d / m) = (d / m) * m := Nat.mul_comm m (d / m)
    omega
  have hmod' : ((j.1 + i.1 * m : ℕ) : ZMod r) = ((d % m + (d / m) * m : ℕ) : ZMod r) := by
    rw [hd_eq]
    exact hmod
  have hdi_lt : d / m < m := Nat.div_lt_of_lt_mul hd_lt
  have huniq := cheon_unique_zmod j.2 (Nat.le_of_lt_succ i.2)
    (Nat.mod_lt d hm_pos) (Nat.le_of_lt hdi_lt) hmr hmod'
  have hval : j.1 + i.1 * m = d := by
    rw [huniq.1, huniq.2, hd_eq]
  refine ⟨hval, huniq.1, huniq.2, ?_⟩
  exact cheon_window_lt j.2 (Nat.le_of_lt_succ i.2)

/-- (d2) Main theorem `cheon_recover`: given a valid auxiliary `(d : ZMod r) * A = 1` over prime
`r` with `0 < d < m * m` and `m * (m + 2) < r`, there exists a unique MITM pair
`(j, i) : Fin m × Fin (m + 1)` with `babyTable A m j = giantTable A m i`, it determines `d`
exactly as `j.1 + i.1 * m` in `[0, m * (m + 1))`, and the two tables require exactly `2 * m + 1`
evaluations. -/
theorem cheon_recover {r : ℕ} [Fact (Nat.Prime r)] {A : ZMod r} {d m : ℕ}
    (hd_pos : 0 < d) (hd_lt : d < m * m) (hmr : m * (m + 2) < r)
    (haux : (d : ZMod r) * A = 1) :
    (∃! pair : Fin m × Fin (m + 1),
      babyTable A m pair.1 = giantTable A m pair.2) ∧
    (∀ (j : Fin m) (i : Fin (m + 1)),
      babyTable A m j = giantTable A m i →
        j.1 + i.1 * m = d ∧ j.1 + i.1 * m < m * (m + 1)) ∧
    (Fintype.card (Fin m) + Fintype.card (Fin (m + 1)) = 2 * m + 1) := by
  obtain ⟨d1, d2, hd1, hd2, hd_eq⟩ := cheon_exists_strict hd_pos hd_lt
  let j0 : Fin m := ⟨d1, hd1⟩
  let i0 : Fin (m + 1) := ⟨d2, Nat.lt_succ_of_lt hd2⟩
  have hcol0 : babyTable A m j0 = giantTable A m i0 := by
    change babyEntry A d1 = giantEntry A m d2
    exact (cheon_mitm_iff haux).mpr (by rw [← hd_eq])
  refine ⟨⟨(j0, i0), hcol0, ?_⟩, ?_, cheon_cost m⟩
  · rintro ⟨j, i⟩ hcol
    have hs := cheon_recover_sound hd_pos hd_lt hmr haux j i hcol
    have hs0 := cheon_recover_sound hd_pos hd_lt hmr haux j0 i0 hcol0
    apply Prod.ext
    · apply Fin.ext
      exact hs.2.1.trans hs0.2.1.symm
    · apply Fin.ext
      exact hs.2.2.1.trans hs0.2.2.1.symm
  · intro j i hcol
    have hs := cheon_recover_sound hd_pos hd_lt hmr haux j i hcol
    exact ⟨hs.1, hs.2.2.2⟩

/-- General prime-order subgroup (`ZMod r`-module) bridge: in any additive group `G` with
`Module (ZMod r) G` (e.g. an order-`r` elliptic-curve subgroup `⟨P⟩`) with `P ≠ 0` and
auxiliary `(d : ZMod r) • A = P`, the group MITM collision `P - j • A = (i * m) • A`
uniquely recovers `d = j + i * m` in `[0, m * (m + 1))`. -/
theorem cheon_recover_module {r : ℕ} [Fact (Nat.Prime r)]
    {G : Type*} [AddCommGroup G] [Module (ZMod r) G]
    {P A : G} (hP : P ≠ 0) {d m : ℕ}
    (hd_pos : 0 < d) (hd_lt : d < m * m) (hmr : m * (m + 2) < r)
    (haux : (d : ZMod r) • A = P) :
    (∃ (j : Fin m) (i : Fin (m + 1)),
      P - (j.1 : ZMod r) • A = ((i.1 * m : ℕ) : ZMod r) • A ∧
      j.1 + i.1 * m = d ∧ j.1 + i.1 * m < m * (m + 1)) ∧
    (∀ (j : Fin m) (i : Fin (m + 1)),
      P - (j.1 : ZMod r) • A = ((i.1 * m : ℕ) : ZMod r) • A →
        j.1 + i.1 * m = d ∧ j.1 + i.1 * m < m * (m + 1)) := by
  have hd_lt_r : d < r := lt_trans hd_lt (lt_of_le_of_lt (by nlinarith) hmr)
  have hd_ne0 : (d : ZMod r) ≠ 0 := by
    intro h0
    have hdvd : r ∣ d := (ZMod.natCast_eq_zero_iff d r).mp h0
    have hle : r ≤ d := Nat.le_of_dvd hd_pos hdvd
    omega
  have hA_ne0 : A ≠ 0 := by
    intro hA0
    rw [hA0, smul_zero] at haux
    exact hP haux.symm
  have hcol_iff : ∀ (j : Fin m) (i : Fin (m + 1)),
      P - (j.1 : ZMod r) • A = ((i.1 * m : ℕ) : ZMod r) • A ↔
      ((j.1 + i.1 * m : ℕ) : ZMod r) = (d : ZMod r) := by
    intro j i
    constructor
    · intro hcol
      have h1 : (((j.1 + i.1 * m : ℕ) : ZMod r) - (d : ZMod r)) • A = 0 := by
        rw [sub_smul, haux, Nat.cast_add, add_smul]
        have hsub : (j.1 : ZMod r) • A + ((i.1 * m : ℕ) : ZMod r) • A = P := by
          have : P - (j.1 : ZMod r) • A + (j.1 : ZMod r) • A =
              ((i.1 * m : ℕ) : ZMod r) • A + (j.1 : ZMod r) • A :=
            congrArg (· + (j.1 : ZMod r) • A) hcol
          rw [sub_add_cancel, add_comm] at this
          exact this.symm
        rw [hsub, sub_self]
      have hzero : ((j.1 + i.1 * m : ℕ) : ZMod r) - (d : ZMod r) = 0 :=
        (smul_eq_zero.mp h1).resolve_right hA_ne0
      exact sub_eq_zero.mp hzero
    · intro heq
      have hsum : (j.1 : ZMod r) • A + ((i.1 * m : ℕ) : ZMod r) • A = P := by
        have h1 : ((j.1 + i.1 * m : ℕ) : ZMod r) • A = P := by rw [heq, haux]
        rw [Nat.cast_add, add_smul] at h1
        exact h1
      exact sub_eq_of_eq_add' hsum.symm
  have hinv : (d : ZMod r) * (d : ZMod r)⁻¹ = 1 := mul_inv_cancel₀ hd_ne0
  obtain ⟨⟨⟨j0, i0⟩, hcol0, _⟩, hsound, _⟩ := cheon_recover hd_pos hd_lt hmr hinv
  have hmod0 : ((j0.1 + i0.1 * m : ℕ) : ZMod r) = (d : ZMod r) :=
    (cheon_mitm_iff hinv).mp hcol0
  refine ⟨⟨j0, i0, (hcol_iff j0 i0).mpr hmod0, hsound j0 i0 hcol0⟩, ?_⟩
  intro j i hcol
  have hmod : ((j.1 + i.1 * m : ℕ) : ZMod r) = (d : ZMod r) := (hcol_iff j i).mp hcol
  have hcolZ : babyTable (d : ZMod r)⁻¹ m j = giantTable (d : ZMod r)⁻¹ m i :=
    (cheon_mitm_iff hinv).mpr hmod
  exact hsound j i hcolZ

end ECDLP.R979
