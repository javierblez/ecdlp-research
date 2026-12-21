import Mathlib

/-!
# Johnson List-Decoding Bound (1962) & Elias-Bassalygo Bound (1965)
# in Standalone Lean 4 + Mathlib

Machine-checked formalization of two foundational coding-theory upper bounds proved from scratch
via exact double-counting and Cauchy-Schwarz over finite binary Hamming spaces:

1. **Finite Cauchy-Schwarz Inequality (`nat_cauchy_schwarz_fin`)**:
   `(∑ j : Fin n, a j) ^ 2 ≤ n * ∑ j : Fin n, (a j) ^ 2`.

2. **Johnson Binary List-Decoding Bound (Johnson, IRE TIT 1962)** (`johnson_list_decoding_bound`):
   for ANY binary code `C : Finset (Fin n → Bool)` with minimum Hamming distance `d` contained
   inside the Hamming ball of radius `e` around ANY center `r : Fin n → Bool`, whenever
   `2 * e ≤ n`:
   1. **`n * d * C.card * (C.card - 1) ≤ 2 * e * (n - e) * C.card ^ 2`**, AND
   2. inside the Johnson radius (`2 * e * (n - e) < n * d`),
      **`(n * d - 2 * e * (n - e)) * C.card ≤ n * d`**!

3. **Elias-Bassalygo Translation Covering Lemma & Full Bound (1965)** (`elias_covering_exists`,
   `elias_bassalygo_bound`):
   - Proves exact translation invariance of Hamming ball volume `|B(r, e)| = |B(0, e)|`.
   - Proves by averaging that EVERY code `C` has a center `r0` satisfying
     `C.card * |B(0, e)| ≤ 2 ^ n * |C ∩ B(r0, e)|`.
   - Combines covering with Johnson's list-decoding bound to prove the full **Elias-Bassalygo Bound**:
     whenever `2 * e ≤ n` and `2 * e * (n - e) < n * d`,
     **`(n * d - 2 * e * (n - e)) * C.card * |B(0, e)| ≤ 2 ^ n * n * d`**!

No `sorry`, no custom axioms, no `native_decide`, no macros, no `#commands`.
-/

namespace JohnsonEliasBounds

/-- Binary Hamming distance on `Fin n → Bool`. -/
def binHamDist {n : ℕ} (x y : Fin n → Bool) : ℕ :=
  (Finset.univ.filter (fun i : Fin n => x i ≠ y i)).card

/-- Binary Hamming ball of radius `e` around `r`. -/
def hamBall {n : ℕ} (r : Fin n → Bool) (e : ℕ) : Finset (Fin n → Bool) :=
  Finset.univ.filter (fun v : Fin n → Bool => binHamDist v r ≤ e)

/-- **Finite Cauchy-Schwarz Inequality on `Fin n → ℕ`**:
    `(∑ j : Fin n, a j) ^ 2 ≤ n * ∑ j : Fin n, (a j) ^ 2`. -/
theorem nat_cauchy_schwarz_fin {n : ℕ} (a : Fin n → ℕ) :
    (∑ j : Fin n, a j) ^ 2 ≤ n * ∑ j : Fin n, (a j) ^ 2 := by
  have hnonneg : (0 : ℤ) ≤ ∑ i : Fin n, ∑ j : Fin n, ((a i : ℤ) - (a j : ℤ)) ^ 2 :=
    Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hexpand :
      (∑ i : Fin n, ∑ j : Fin n, ((a i : ℤ) - (a j : ℤ)) ^ 2) =
        2 * ((n : ℤ) * (∑ i : Fin n, (a i : ℤ) ^ 2) - (∑ i : Fin n, (a i : ℤ)) ^ 2) := by
    have hterm : ∀ i j : Fin n,
        ((a i : ℤ) - (a j : ℤ)) ^ 2 = (a i : ℤ) ^ 2 + (a j : ℤ) ^ 2 - 2 * ((a i : ℤ) * (a j : ℤ)) := by
      intro i j; ring
    simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
    have h1 : (∑ i : Fin n, ∑ _j : Fin n, (a i : ℤ) ^ 2) = (n : ℤ) * ∑ i : Fin n, (a i : ℤ) ^ 2 := by
      simp [Finset.sum_const, Finset.mul_sum]
    have h2 : (∑ _i : Fin n, ∑ j : Fin n, (a j : ℤ) ^ 2) = (n : ℤ) * ∑ j : Fin n, (a j : ℤ) ^ 2 := by
      simp [Finset.sum_const]
    have h3 : (∑ i : Fin n, ∑ j : Fin n, (2 : ℤ) * ((a i : ℤ) * (a j : ℤ))) =
        2 * (∑ i : Fin n, (a i : ℤ)) ^ 2 := by
      calc (∑ i : Fin n, ∑ j : Fin n, (2 : ℤ) * ((a i : ℤ) * (a j : ℤ)))
          = 2 * ∑ i : Fin n, ∑ j : Fin n, (a i : ℤ) * (a j : ℤ) := by
              simp_rw [← Finset.mul_sum]
        _ = 2 * ∑ i : Fin n, (a i : ℤ) * ∑ j : Fin n, (a j : ℤ) := by
              congr 1; refine Finset.sum_congr rfl fun i _ => (Finset.mul_sum _ _ _).symm
        _ = 2 * (∑ i : Fin n, (a i : ℤ)) ^ 2 := by
              rw [← Finset.sum_mul, sq]
    rw [h1, h2, h3]
    ring
  rw [hexpand] at hnonneg
  zify
  linarith

private lemma col_diff_pairs_eq {n : ℕ} (C : Finset (Fin n → Bool))
    (r : Fin n → Bool) (j : Fin n) :
    (∑ x ∈ C, ∑ y ∈ C, if x j ≠ y j then (1 : ℕ) else 0) =
      2 * (C.filter (fun c => c j ≠ r j)).card *
          (C.card - (C.filter (fun c => c j ≠ r j)).card) := by
  let A := C.filter (fun c => c j ≠ r j)
  let B := C.filter (fun c => c j = r j)
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_filter]
    intro c _ h1 h2; exact h1 h2
  have hunion : A ∪ B = C := by
    ext c
    simp only [A, B, Finset.mem_union, Finset.mem_filter]
    tauto
  have hpart : A.card + B.card = C.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hB : B.card = C.card - A.card := by omega
  have hinner : ∀ x ∈ C,
      (∑ y ∈ C, if x j ≠ y j then (1 : ℕ) else 0) = if x j ≠ r j then B.card else A.card := by
    intro x _
    split_ifs with hxr
    · calc (∑ y ∈ C, if x j ≠ y j then (1 : ℕ) else 0)
          = (C.filter (fun y => x j ≠ y j)).card := by rw [Finset.sum_boole, Nat.cast_id]
        _ = B.card := by
            congr 1; ext y; simp only [B, Finset.mem_filter]
            generalize x j = bx at hxr ⊢
            generalize r j = br at hxr ⊢
            generalize y j = byv
            cases bx <;> cases br <;> cases byv <;> simp_all
    · push Not at hxr
      calc (∑ y ∈ C, if x j ≠ y j then (1 : ℕ) else 0)
          = (C.filter (fun y => x j ≠ y j)).card := by rw [Finset.sum_boole, Nat.cast_id]
        _ = A.card := by
            congr 1; ext y; simp only [A, Finset.mem_filter]
            rw [hxr]
            constructor <;> (rintro ⟨hy, hne⟩; exact ⟨hy, hne.symm⟩)
  rw [Finset.sum_congr rfl hinner, ← Finset.sum_filter_add_sum_filter_not C (fun x => x j ≠ r j)]
  have h1 : (∑ x ∈ C.filter (fun x => x j ≠ r j), if x j ≠ r j then B.card else A.card) =
      A.card * B.card := by
    have hc : ∀ x ∈ A, (if x j ≠ r j then B.card else A.card) = B.card := by
      intro x hx; simp only [A, Finset.mem_filter] at hx; simp [hx.2]
    rw [Finset.sum_congr rfl hc, Finset.sum_const, smul_eq_mul]
  have h2 : (∑ x ∈ C.filter (fun x => ¬ x j ≠ r j), if x j ≠ r j then B.card else A.card) =
      B.card * A.card := by
    have hnot : C.filter (fun x => ¬ x j ≠ r j) = B := by
      ext x; simp only [B, Finset.mem_filter, not_not]
    rw [hnot]
    have hc : ∀ x ∈ B, (if x j ≠ r j then B.card else A.card) = A.card := by
      intro x hx; simp only [B, Finset.mem_filter] at hx; simp [hx.2]
    rw [Finset.sum_congr rfl hc, Finset.sum_const, smul_eq_mul]
  rw [h1, h2, hB]
  ring

/-- **Johnson Binary List-Decoding Bound (IRE TIT 1962)**:
    for ANY binary code `C` of minimum Hamming distance `d` contained in the Hamming ball
    `B(r, e)` with `2 * e ≤ n`:
    1. `n * d * C.card * (C.card - 1) ≤ 2 * e * (n - e) * C.card ^ 2`, AND
    2. inside the Johnson radius (`2 * e * (n - e) < n * d`),
       **`(n * d - 2 * e * (n - e)) * C.card ≤ n * d`**! -/
theorem johnson_list_decoding_bound {n d e : ℕ} (C : Finset (Fin n → Bool))
    (r : Fin n → Bool) (he : 2 * e ≤ n)
    (hdist : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ binHamDist x y)
    (hrad : ∀ c ∈ C, binHamDist c r ≤ e) :
    n * d * C.card * (C.card - 1) ≤ 2 * e * (n - e) * C.card ^ 2 ∧
    (2 * e * (n - e) < n * d → (n * d - 2 * e * (n - e)) * C.card ≤ n * d) := by
  let k : Fin n → ℕ := fun j => (C.filter (fun c => c j ≠ r j)).card
  let S : ℕ := ∑ j : Fin n, k j
  have hk_le : ∀ j : Fin n, k j ≤ C.card := fun j => Finset.card_filter_le C _
  have hS_eq : S = ∑ c ∈ C, binHamDist c r := by
    dsimp only [S, k]
    have hkj : ∀ j : Fin n,
        (C.filter (fun c => c j ≠ r j)).card = ∑ c ∈ C, if c j ≠ r j then (1 : ℕ) else 0 := by
      intro j; rw [Finset.sum_boole, Nat.cast_id]
    simp_rw [hkj]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    unfold binHamDist
    rw [Finset.sum_boole, Nat.cast_id]
  have hS_le : S ≤ C.card * e := by
    rw [hS_eq]
    calc (∑ c ∈ C, binHamDist c r)
        ≤ ∑ _c ∈ C, e := Finset.sum_le_sum fun c hc => hrad c hc
      _ = C.card * e := by rw [Finset.sum_const, smul_eq_mul]
  have hlb : C.card * (C.card - 1) * d ≤ ∑ x ∈ C, ∑ y ∈ C, binHamDist x y := by
    have hinner : ∀ x ∈ C, (C.card - 1) * d ≤ ∑ y ∈ C, binHamDist x y := by
      intro x hx
      have h1 : ∑ y ∈ C.erase x, d ≤ ∑ y ∈ C.erase x, binHamDist x y :=
        Finset.sum_le_sum fun y hy =>
          hdist x hx y (Finset.mem_of_mem_erase hy) (Finset.ne_of_mem_erase hy).symm
      have h2 : ∑ y ∈ C.erase x, binHamDist x y ≤ ∑ y ∈ C, binHamDist x y :=
        Finset.sum_le_sum_of_subset (Finset.erase_subset x C)
      rw [Finset.sum_const, Finset.card_erase_of_mem hx, smul_eq_mul] at h1
      exact le_trans h1 h2
    calc C.card * (C.card - 1) * d
        = ∑ _x ∈ C, (C.card - 1) * d := by rw [Finset.sum_const, smul_eq_mul, mul_assoc]
      _ ≤ ∑ x ∈ C, ∑ y ∈ C, binHamDist x y := Finset.sum_le_sum hinner
  have hswap : (∑ x ∈ C, ∑ y ∈ C, binHamDist x y) =
      ∑ j : Fin n, 2 * k j * (C.card - k j) := by
    have hdist_eq : ∀ x y : Fin n → Bool,
        binHamDist x y = ∑ j : Fin n, if x j ≠ y j then (1 : ℕ) else 0 := by
      intro x y; unfold binHamDist; rw [Finset.sum_boole, Nat.cast_id]
    simp_rw [hdist_eq]
    calc (∑ x ∈ C, ∑ y ∈ C, ∑ j : Fin n, if x j ≠ y j then (1 : ℕ) else 0)
        = ∑ x ∈ C, ∑ j : Fin n, ∑ y ∈ C, if x j ≠ y j then (1 : ℕ) else 0 :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ j : Fin n, ∑ x ∈ C, ∑ y ∈ C, if x j ≠ y j then (1 : ℕ) else 0 :=
            Finset.sum_comm
      _ = ∑ j : Fin n, 2 * k j * (C.card - k j) :=
            Finset.sum_congr rfl fun j _ => col_diff_pairs_eq C r j
  have hcs := nat_cauchy_schwarz_fin k
  have hmain : n * d * C.card * (C.card - 1) ≤ 2 * e * (n - e) * C.card ^ 2 := by
    have hsum_z : ((∑ j : Fin n, 2 * k j * (C.card - k j) : ℕ) : ℤ) =
        2 * (C.card : ℤ) * (S : ℤ) - 2 * ((∑ j : Fin n, (k j) ^ 2 : ℕ) : ℤ) := by
      push_cast
      have hterm : ∀ j : Fin n,
          (2 : ℤ) * (k j : ℤ) * ((C.card - k j : ℕ) : ℤ) =
            2 * (C.card : ℤ) * (k j : ℤ) - 2 * (k j : ℤ) ^ 2 := by
        intro j
        have hkj := hk_le j
        zify [hkj]
        ring
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
      dsimp only [S]
      push_cast
      rfl
    have hlb_z : ((C.card * (C.card - 1) * d : ℕ) : ℤ) ≤
        ((∑ j : Fin n, 2 * k j * (C.card - k j) : ℕ) : ℤ) := by
      rw [← hswap]
      exact Nat.cast_le.mpr hlb
    rw [hsum_z] at hlb_z
    have hcs_z : (S : ℤ) ^ 2 ≤ (n : ℤ) * ((∑ j : Fin n, (k j) ^ 2 : ℕ) : ℤ) := by
      exact_mod_cast hcs
    have hS_le_z : (S : ℤ) ≤ (C.card : ℤ) * (e : ℤ) := by exact_mod_cast hS_le
    have he_z : 2 * (e : ℤ) ≤ (n : ℤ) := by exact_mod_cast he
    have hn_sub : ((n - e : ℕ) : ℤ) = (n : ℤ) - (e : ℤ) := by omega
    zify [show e ≤ n by omega]
    have h1 : (n : ℤ) * ((C.card : ℤ) * ((C.card - 1 : ℕ) : ℤ) * (d : ℤ)) ≤
        2 * (S : ℤ) * ((n : ℤ) * (C.card : ℤ) - (S : ℤ)) := by
      push_cast at hlb_z hcs_z
      have hn0 : (0 : ℤ) ≤ (n : ℤ) := Nat.cast_nonneg n
      nlinarith
    have hmono : 2 * (S : ℤ) * ((n : ℤ) * (C.card : ℤ) - (S : ℤ)) ≤
        2 * ((C.card : ℤ) * (e : ℤ)) * ((n : ℤ) * (C.card : ℤ) - (C.card : ℤ) * (e : ℤ)) := by
      have hdiff :
          2 * ((C.card : ℤ) * (e : ℤ)) * ((n : ℤ) * (C.card : ℤ) - (C.card : ℤ) * (e : ℤ)) -
            2 * (S : ℤ) * ((n : ℤ) * (C.card : ℤ) - (S : ℤ)) =
          2 * ((C.card : ℤ) * (e : ℤ) - (S : ℤ)) *
            ((n : ℤ) * (C.card : ℤ) - (C.card : ℤ) * (e : ℤ) - (S : ℤ)) := by ring
      have ha : 0 ≤ (C.card : ℤ) * (e : ℤ) - (S : ℤ) := by linarith
      have hb : 0 ≤ (n : ℤ) * (C.card : ℤ) - (C.card : ℤ) * (e : ℤ) - (S : ℤ) := by nlinarith
      nlinarith
    have h2 : (n : ℤ) * ((C.card : ℤ) * ((C.card - 1 : ℕ) : ℤ) * (d : ℤ)) =
        (n : ℤ) * (d : ℤ) * (C.card : ℤ) * ((C.card - 1 : ℕ) : ℤ) := by ring
    have h3 : 2 * ((C.card : ℤ) * (e : ℤ)) * ((n : ℤ) * (C.card : ℤ) - (C.card : ℤ) * (e : ℤ)) =
        2 * (e : ℤ) * ((n : ℤ) - (e : ℤ)) * (C.card : ℤ) ^ 2 := by ring
    linarith
  refine ⟨hmain, fun hlt => ?_⟩
  by_cases hC0 : C.card = 0
  · simp [hC0]
  · have hCpos : 1 ≤ C.card := Nat.pos_of_ne_zero hC0
    zify [hCpos, le_of_lt hlt, show e ≤ n by omega] at hmain ⊢
    nlinarith

/-! ### Section 2: Elias-Bassalygo Translation Covering & Full Bound (1965) -/

/-- Exact symmetry and translation invariance of binary Hamming ball volume. -/
theorem hamBall_card_eq {n : ℕ} (r : Fin n → Bool) (e : ℕ) :
    (hamBall r e).card = (hamBall (fun _ : Fin n => false) e).card := by
  let f : (Fin n → Bool) ≃ (Fin n → Bool) :=
    { toFun := fun v i => xor (v i) (r i)
      invFun := fun v i => xor (v i) (r i)
      left_inv := fun v => by funext i; dsimp only; cases v i <;> cases r i <;> rfl
      right_inv := fun v => by funext i; dsimp only; cases v i <;> cases r i <;> rfl }
  have hdist : ∀ v : Fin n → Bool, binHamDist v r = binHamDist (f v) (fun _ : Fin n => false) := by
    intro v
    unfold binHamDist
    congr 1; ext i; simp only [f, Equiv.coe_fn_mk, Finset.mem_filter, Finset.mem_univ, true_and]
    cases v i <;> cases r i <;> decide
  refine Finset.card_bij (fun v _ => f v) ?_ ?_ ?_
  · intro v hv
    simp only [hamBall, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    rwa [← hdist v]
  · intro v1 _ v2 _ heq
    exact f.injective heq
  · intro w hw
    refine ⟨f.symm w, ?_, f.apply_symm_apply w⟩
    simp only [hamBall, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    rw [hdist (f.symm w), f.apply_symm_apply w]
    exact hw

/-- **Elias-Bassalygo Covering Averaging Lemma (1965)**:
    for ANY binary code `C : Finset (Fin n → Bool)` and radius `e`, there exists a center
    `r0 : Fin n → Bool` whose Hamming ball captures at least the average fraction of `C`:
    **`C.card * |B(0, e)| ≤ 2 ^ n * |C ∩ B(r0, e)|`**! -/
theorem elias_covering_exists {n : ℕ} (C : Finset (Fin n → Bool)) (e : ℕ) :
    ∃ r0 : Fin n → Bool,
      C.card * (hamBall (fun _ : Fin n => false) e).card ≤ 2 ^ n * (C ∩ hamBall r0 e).card := by
  have hsum : (∑ r : Fin n → Bool, (C ∩ hamBall r e).card) =
      C.card * (hamBall (fun _ : Fin n => false) e).card := by
    have hcard_inter : ∀ r : Fin n → Bool,
        (C ∩ hamBall r e).card = ∑ c ∈ C, if binHamDist c r ≤ e then (1 : ℕ) else 0 := by
      intro r
      rw [Finset.sum_boole, Nat.cast_id]
      congr 1; ext c
      simp [hamBall]
    simp_rw [hcard_inter]
    rw [Finset.sum_comm]
    have hsym : ∀ c r : Fin n → Bool, binHamDist c r = binHamDist r c := by
      intro c r; unfold binHamDist; congr 1; ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_comm]
    have hinner : ∀ c ∈ C,
        (∑ r : Fin n → Bool, if binHamDist c r ≤ e then (1 : ℕ) else 0) =
          (hamBall (fun _ : Fin n => false) e).card := by
      intro c _
      calc (∑ r : Fin n → Bool, if binHamDist c r ≤ e then (1 : ℕ) else 0)
          = (∑ r : Fin n → Bool, if binHamDist r c ≤ e then (1 : ℕ) else 0) :=
              Finset.sum_congr rfl fun r _ => by rw [hsym c r]
        _ = (hamBall c e).card := by unfold hamBall; rw [Finset.sum_boole, Nat.cast_id]
        _ = (hamBall (fun _ : Fin n => false) e).card := hamBall_card_eq c e
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul]
  have hcard_univ : (Finset.univ : Finset (Fin n → Bool)).card = 2 ^ n := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  have hne : (Finset.univ : Finset (Fin n → Bool)).Nonempty :=
    ⟨fun _ => false, Finset.mem_univ _⟩
  obtain ⟨r0, _, hr0_max⟩ :=
    Finset.exists_max_image Finset.univ (fun r : Fin n → Bool => (C ∩ hamBall r e).card) hne
  refine ⟨r0, ?_⟩
  calc C.card * (hamBall (fun _ : Fin n => false) e).card
      = ∑ r : Fin n → Bool, (C ∩ hamBall r e).card := hsum.symm
    _ ≤ ∑ _r : Fin n → Bool, (C ∩ hamBall r0 e).card :=
          Finset.sum_le_sum fun r hr => hr0_max r hr
    _ = 2 ^ n * (C ∩ hamBall r0 e).card := by
          rw [Finset.sum_const, hcard_univ, smul_eq_mul]

/-- **Full Elias-Bassalygo Binary Coding Bound (1965)**:
    combining the Elias-Bassalygo covering lemma with Johnson's list-decoding bound:
    for ANY binary code `C : Finset (Fin n → Bool)` with minimum Hamming distance `d`,
    and ANY radius `e` with `2 * e ≤ n` and `2 * e * (n - e) < n * d`:
    **`(n * d - 2 * e * (n - e)) * C.card * |B(0, e)| ≤ 2 ^ n * n * d`**! -/
theorem elias_bassalygo_bound {n d e : ℕ} (C : Finset (Fin n → Bool))
    (he : 2 * e ≤ n) (hlt : 2 * e * (n - e) < n * d)
    (hdist : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → d ≤ binHamDist x y) :
    (n * d - 2 * e * (n - e)) * C.card * (hamBall (fun _ : Fin n => false) e).card ≤ 2 ^ n * n * d := by
  obtain ⟨r0, hcov⟩ := elias_covering_exists C e
  let L := C ∩ hamBall r0 e
  have hL_dist : ∀ x ∈ L, ∀ y ∈ L, x ≠ y → d ≤ binHamDist x y := by
    intro x hx y hy hne
    exact hdist x (Finset.mem_of_mem_inter_left hx) y (Finset.mem_of_mem_inter_left hy) hne
  have hL_rad : ∀ c ∈ L, binHamDist c r0 ≤ e := by
    intro c hc
    exact (Finset.mem_filter.mp (Finset.mem_of_mem_inter_right hc)).2
  have hjohn : (n * d - 2 * e * (n - e)) * L.card ≤ n * d :=
    (johnson_list_decoding_bound L r0 he hL_dist hL_rad).2 hlt
  calc (n * d - 2 * e * (n - e)) * C.card * (hamBall (fun _ : Fin n => false) e).card
      = (n * d - 2 * e * (n - e)) * (C.card * (hamBall (fun _ : Fin n => false) e).card) := by ring
    _ ≤ (n * d - 2 * e * (n - e)) * (2 ^ n * L.card) :=
          Nat.mul_le_mul_left _ hcov
    _ = 2 ^ n * ((n * d - 2 * e * (n - e)) * L.card) := by ring
    _ ≤ 2 ^ n * (n * d) := Nat.mul_le_mul_left _ hjohn
    _ = 2 ^ n * n * d := by ring

end JohnsonEliasBounds
