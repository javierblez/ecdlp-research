import Mathlib

namespace ECDLP.OMDL

/-- Evaluation points of the hidden discrete-log vector `x ∈ F_r^k`. -/
abbrev Point (r k : ℕ) := Fin k → ZMod r

/-- An affine linear form `L(x) = c + ∑ i, a_i x_i` over `F_r`. -/
structure AffineForm (r k : ℕ) where
  c : ZMod r
  a : Fin k → ZMod r

/-- Evaluation of an affine form at a point `x`. -/
def AffineForm.eval {r k : ℕ} (L : AffineForm r k) (x : Point r k) : ZMod r :=
  L.c + ∑ i, L.a i * x i

/-- Difference equation equivalent to `L₁(x) = L₂(x)`. -/
lemma eval_sub_eq_zero_iff {r k : ℕ} (L₁ L₂ : AffineForm r k) (x : Point r k) :
    L₁.eval x = L₂.eval x ↔
    (L₁.c - L₂.c) + ∑ i, (L₁.a i - L₂.a i) * x i = 0 := by
  unfold AffineForm.eval
  have hsum : (∑ i, (L₁.a i - L₂.a i) * x i) =
      (∑ i, L₁.a i * x i) - (∑ i, L₂.a i * x i) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hsum]
  have hring :
      (L₁.c - L₂.c) + ((∑ i, L₁.a i * x i) - (∑ i, L₂.a i * x i))
        = (L₁.c + ∑ i, L₁.a i * x i) - (L₂.c + ∑ i, L₂.a i * x i) := by
    ring
  constructor
  · intro h
    rw [hring]
    exact sub_eq_zero.mpr h
  · intro h
    rw [hring] at h
    exact sub_eq_zero.mp h

/-- The collision set of two distinct affine forms on `F_r^k` has cardinality
at most `r^(k-1)`. -/
theorem collision_card_le (r k : ℕ) [Fact (Nat.Prime r)]
    (L₁ L₂ : AffineForm r k) (hne : L₁ ≠ L₂) :
    Fintype.card {x : Point r k // L₁.eval x = L₂.eval x} ≤ r ^ (k - 1) := by
  by_cases hex : ∃ i₀ : Fin k, L₁.a i₀ ≠ L₂.a i₀
  · obtain ⟨i₀, hi₀⟩ := hex
    let coef : Fin k → ZMod r := fun i => L₁.a i - L₂.a i
    let const : ZMod r := L₁.c - L₂.c
    have hcoef : coef i₀ ≠ 0 := sub_ne_zero.mpr hi₀
    let f : {x : Point r k // L₁.eval x = L₂.eval x} →
        ({i : Fin k // i ≠ i₀} → ZMod r) :=
      fun x j => x.1 j.1
    have hinj : Function.Injective f := by
      intro x y hxy
      apply Subtype.ext
      funext i
      by_cases hi : i = i₀
      · subst hi
        have hx : const + ∑ j, coef j * x.1 j = 0 := by
          simpa [const, coef] using (eval_sub_eq_zero_iff L₁ L₂ x.1).mp x.2
        have hy : const + ∑ j, coef j * y.1 j = 0 := by
          simpa [const, coef] using (eval_sub_eq_zero_iff L₁ L₂ y.1).mp y.2
        have hxsum : ∑ j, coef j * x.1 j = -const := by
          rw [eq_neg_iff_add_eq_zero]
          simpa [add_comm] using hx
        have hysum : ∑ j, coef j * y.1 j = -const := by
          rw [eq_neg_iff_add_eq_zero]
          simpa [add_comm] using hy
        have hsumdiff : ∑ j, (coef j * x.1 j - coef j * y.1 j) = 0 := by
          rw [Finset.sum_sub_distrib, hxsum, hysum, sub_self]
        have hsingle :
            ∑ j, (coef j * x.1 j - coef j * y.1 j) =
              coef i * (x.1 i - y.1 i) := by
          rw [Finset.sum_eq_single i]
          · ring
          · intro j _ hj
            have hxyj : x.1 j = y.1 j := congrFun hxy ⟨j, hj⟩
            rw [hxyj]
            ring
          · intro hnot
            exact absurd (Finset.mem_univ i) hnot
        have hprod : coef i * (x.1 i - y.1 i) = 0 := by
          rw [← hsingle, hsumdiff]
        have hdiff : x.1 i - y.1 i = 0 := by
          rcases mul_eq_zero.mp hprod with hzero | hzero
          · exact absurd hzero hcoef
          · exact hzero
        exact sub_eq_zero.mp hdiff
      · exact congrFun hxy ⟨i, hi⟩
    have hcard := Fintype.card_le_of_injective f hinj
    have hdom : Fintype.card ({i : Fin k // i ≠ i₀} → ZMod r) =
        r ^ (k - 1) := by
      rw [Fintype.card_fun, ZMod.card]
      congr 1
      rw [Fintype.card_subtype_compl (fun i : Fin k => i = i₀)]
      simp
    rwa [hdom] at hcard
  · have hexall : ∀ i, L₁.a i = L₂.a i := by
      intro i
      by_contra hi
      exact hex ⟨i, hi⟩
    have hc : L₁.c ≠ L₂.c := by
      intro hc
      apply hne
      cases L₁ with
      | mk c₁ a₁ =>
        cases L₂ with
        | mk c₂ a₂ =>
          simp only at hc hexall
          simp [hc, funext hexall]
    have hempty : IsEmpty {x : Point r k // L₁.eval x = L₂.eval x} := by
      refine ⟨fun x => ?_⟩
      apply hc
      have hxeq : L₁.c + ∑ i, L₁.a i * x.1 i = L₂.c + ∑ i, L₂.a i * x.1 i := x.2
      have hsum : (∑ i, L₁.a i * x.1 i) = ∑ i, L₂.a i * x.1 i := by
        apply Finset.sum_congr rfl
        intro i _
        rw [hexall i]
      rw [hsum] at hxeq
      exact add_right_cancel hxeq
    have hzero : Fintype.card {x : Point r k // L₁.eval x = L₂.eval x} = 0 :=
      Fintype.card_eq_zero
    rw [hzero]
    exact Nat.zero_le _


/-- Oracle-only winning inputs: `{x : g(h(x)) = x}` as a finite set. -/
noncomputable def oracleWinFinset (r k m : ℕ) [Fact (Nat.Prime r)]
    (H : Point r k → (Fin m → ZMod r))
    (G : (Fin m → ZMod r) → Point r k) : Finset (Point r k) := by
  classical
  exact Finset.univ.filter (fun x => G (H x) = x)

/-- Cardinality of the oracle-only winning set is at most `r^m`. -/
theorem oracle_wins_card_le (r k m : ℕ) [Fact (Nat.Prime r)]
    (H : Point r k → (Fin m → ZMod r))
    (G : (Fin m → ZMod r) → Point r k) :
    Fintype.card {x : Point r k // G (H x) = x} ≤ r ^ m := by
  let f : {x : Point r k // G (H x) = x} → (Fin m → ZMod r) :=
    fun x => H x.1
  have hinj : Function.Injective f := by
    intro x y hxy
    change H x.1 = H y.1 at hxy
    apply Subtype.ext
    calc
      x.1 = G (H x.1) := x.2.symm
      _ = G (H y.1) := by rw [hxy]
      _ = y.1 := y.2
  have hcard := Fintype.card_le_of_injective f hinj
  have hdom : Fintype.card (Fin m → ZMod r) = r ^ m := by
    rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
  rwa [hdom] at hcard

/-- Oracle-only winning set cardinality in Finset form. -/
theorem oracleWinFinset_card_le (r k m : ℕ) [Fact (Nat.Prime r)]
    (H : Point r k → (Fin m → ZMod r))
    (G : (Fin m → ZMod r) → Point r k) :
    (oracleWinFinset r k m H G).card ≤ r ^ m := by
  classical
  have hcard : Fintype.card {x : Point r k // G (H x) = x} =
      (oracleWinFinset r k m H G).card := by
    exact Fintype.card_ofFinset (oracleWinFinset r k m H G)
      (p := {x : Point r k | G (H x) = x})
      (by intro x; simp [oracleWinFinset])
  rw [← hcard]
  exact oracle_wins_card_le r k m H G

/-- Collision set of two affine forms as a Finset. -/
noncomputable def collisionFinset (r k : ℕ) [Fact (Nat.Prime r)] (L₁ L₂ : AffineForm r k) :
    Finset (Point r k) := by
  classical
  exact Finset.univ.filter (fun x => L₁.eval x = L₂.eval x)

theorem collisionFinset_card_le (r k : ℕ) [Fact (Nat.Prime r)]
    (L₁ L₂ : AffineForm r k) (hne : L₁ ≠ L₂) :
    (collisionFinset r k L₁ L₂).card ≤ r ^ (k - 1) := by
  classical
  have hcard : Fintype.card {x : Point r k // L₁.eval x = L₂.eval x} =
      (collisionFinset r k L₁ L₂).card := by
    exact Fintype.card_ofFinset (collisionFinset r k L₁ L₂)
      (p := {x : Point r k | L₁.eval x = L₂.eval x})
      (by intro x; simp [collisionFinset])
  rw [← hcard]
  exact collision_card_le r k L₁ L₂ hne

/-- Index type of unordered pairs `u < v` among `Fin q`. -/
abbrev CollisionPair (q : ℕ) := {p : Fin q × Fin q // p.1 < p.2}

/-- There are exactly `C(q, 2) = q(q-1)/2` unordered pairs. -/
theorem card_collisionPair (q : ℕ) :
    Fintype.card (CollisionPair q) = q.choose 2 := by
  classical
  rw [Fintype.card_subtype]
  have h := Finset.card_product_filter_lt (s := (Finset.univ : Finset (Fin q)))
  simpa using h

/-- Union of all pairwise collision sets over unordered query pairs. -/
noncomputable def collisionUnionFinset (r k q : ℕ) [Fact (Nat.Prime r)]
    (L : Fin q → AffineForm r k) : Finset (Point r k) := by
  classical
  exact Finset.univ.biUnion (fun p : CollisionPair q =>
    collisionFinset r k (L p.1.1) (L p.1.2))

theorem collisionUnionFinset_card_le (r k q : ℕ) [Fact (Nat.Prime r)]
    (L : Fin q → AffineForm r k) (hL : Function.Injective L) :
    (collisionUnionFinset r k q L).card ≤ q.choose 2 * r ^ (k - 1) := by
  classical
  calc
    (collisionUnionFinset r k q L).card
        ≤ ∑ p : CollisionPair q,
            (collisionFinset r k (L p.1.1) (L p.1.2)).card := by
      simpa [collisionUnionFinset] using
        (Finset.card_biUnion_le (s := (Finset.univ : Finset (CollisionPair q)))
          (t := fun p : CollisionPair q =>
            collisionFinset r k (L p.1.1) (L p.1.2)))
    _ ≤ ∑ _p : CollisionPair q, r ^ (k - 1) := by
      apply Finset.sum_le_sum
      intro p _
      apply collisionFinset_card_le
      intro heq
      have hp : p.1.1 = p.1.2 := hL heq
      exact (ne_of_lt p.2) hp
    _ = (Finset.univ : Finset (CollisionPair q)).card * r ^ (k - 1) := by
      rw [Finset.sum_const, nsmul_eq_mul, Nat.cast_id]
    _ = q.choose 2 * r ^ (k - 1) := by
      rw [Finset.card_univ, card_collisionPair]

/-- Total winning-or-collision set
`W = {x : g(h(x)) = x ∨ ∃ u < v, L_u(x) = L_v(x)}`. -/
noncomputable def winningFinset (r k q m : ℕ) [Fact (Nat.Prime r)]
    (L : Fin q → AffineForm r k)
    (H : Point r k → (Fin m → ZMod r))
    (G : (Fin m → ZMod r) → Point r k) : Finset (Point r k) :=
  oracleWinFinset r k m H G ∪ collisionUnionFinset r k q L

theorem mem_winningFinset_pair {r k q m : ℕ} [Fact (Nat.Prime r)]
    (L : Fin q → AffineForm r k)
    (H : Point r k → (Fin m → ZMod r))
    (G : (Fin m → ZMod r) → Point r k) (x : Point r k) :
    x ∈ winningFinset r k q m L H G ↔
      G (H x) = x ∨
        ∃ p : CollisionPair q, (L p.1.1).eval x = (L p.1.2).eval x := by
  classical
  simp [winningFinset, oracleWinFinset, collisionUnionFinset, collisionFinset]

/-- Membership characterization of `W` directly in terms of `u < v`. -/
theorem mem_winningFinset {r k q m : ℕ} [Fact (Nat.Prime r)]
    (L : Fin q → AffineForm r k)
    (H : Point r k → (Fin m → ZMod r))
    (G : (Fin m → ZMod r) → Point r k) (x : Point r k) :
    x ∈ winningFinset r k q m L H G ↔
      G (H x) = x ∨
        ∃ u v : Fin q, u < v ∧ (L u).eval x = (L v).eval x := by
  rw [mem_winningFinset_pair]
  constructor
  · rintro (h | ⟨p, hp⟩)
    · exact Or.inl h
    · exact Or.inr ⟨p.1.1, p.1.2, p.2, hp⟩
  · rintro (h | ⟨u, v, huv, hc⟩)
    · exact Or.inl h
    · refine Or.inr ⟨⟨(u, v), huv⟩, ?_⟩
      simpa using hc

/-- Combined union bound: `|W| ≤ (C(q,2) + 1) r^{k-1}` for `m ≤ k - 1`. -/
theorem winning_card_le (r k q m : ℕ) [Fact (Nat.Prime r)]
    (hm : m ≤ k - 1)
    (L : Fin q → AffineForm r k) (hL : Function.Injective L)
    (H : Point r k → (Fin m → ZMod r))
    (G : (Fin m → ZMod r) → Point r k) :
    (winningFinset r k q m L H G).card ≤
      (q.choose 2 + 1) * r ^ (k - 1) := by
  classical
  have horacle : (oracleWinFinset r k m H G).card ≤ r ^ m :=
    oracleWinFinset_card_le r k m H G
  have hcoll : (collisionUnionFinset r k q L).card ≤
      q.choose 2 * r ^ (k - 1) :=
    collisionUnionFinset_card_le r k q L hL
  have hpow : r ^ m ≤ r ^ (k - 1) :=
    Nat.pow_le_pow_right (Fact.out : Nat.Prime r).pos hm
  have hunion := Finset.card_union_le
    (oracleWinFinset r k m H G) (collisionUnionFinset r k q L)
  calc
    (winningFinset r k q m L H G).card
        ≤ (oracleWinFinset r k m H G).card +
            (collisionUnionFinset r k q L).card := by
      simpa [winningFinset] using hunion
    _ ≤ r ^ m + q.choose 2 * r ^ (k - 1) :=
      Nat.add_le_add horacle hcoll
    _ ≤ r ^ (k - 1) + q.choose 2 * r ^ (k - 1) :=
      Nat.add_le_add_right hpow _
    _ = (q.choose 2 + 1) * r ^ (k - 1) := by ring

/-- Exact doubling identity for `C(q,2)`. -/
theorem two_mul_choose_two (q : ℕ) :
    2 * q.choose 2 = q * (q - 1) := by
  rw [Nat.choose_two_right]
  exact Nat.mul_div_cancel' (Nat.even_mul_pred_self q).two_dvd

/-- Combined union bound in the task's doubled form:
`2 |W| ≤ (q(q-1) + 2) r^{k-1}` for `m ≤ k - 1`. -/
theorem two_winning_card_le (r k q m : ℕ) [Fact (Nat.Prime r)]
    (hm : m ≤ k - 1)
    (L : Fin q → AffineForm r k) (hL : Function.Injective L)
    (H : Point r k → (Fin m → ZMod r))
    (G : (Fin m → ZMod r) → Point r k) :
    2 * (winningFinset r k q m L H G).card ≤
      (q * (q - 1) + 2) * r ^ (k - 1) := by
  have hw := winning_card_le r k q m hm L hL H G
  have htwo := two_mul_choose_two q
  calc
    2 * (winningFinset r k q m L H G).card
        ≤ 2 * ((q.choose 2 + 1) * r ^ (k - 1)) :=
      Nat.mul_le_mul_left 2 hw
    _ = (2 * (q.choose 2 + 1)) * r ^ (k - 1) := by ring
    _ = (q * (q - 1) + 2) * r ^ (k - 1) := by
      congr 1
      calc
        2 * (q.choose 2 + 1) = 2 * q.choose 2 + 2 := by ring
        _ = q * (q - 1) + 2 := by rw [htwo]

/-- OMDL query lower bound: for prime `r`, `k ≥ 1`, `m ≤ k - 1`, and
success probability at least `1/2` (`r^k ≤ 2 |W|`), we have
`q(q-1) ≥ r - 2`. -/
theorem query_lower_bound (r k q m : ℕ) [Fact (Nat.Prime r)] (hk : 1 ≤ k)
    (hm : m ≤ k - 1)
    (L : Fin q → AffineForm r k) (hL : Function.Injective L)
    (H : Point r k → (Fin m → ZMod r))
    (G : (Fin m → ZMod r) → Point r k)
    (hW : r ^ k ≤ 2 * (winningFinset r k q m L H G).card) :
    r - 2 ≤ q * (q - 1) := by
  have hr : Nat.Prime r := Fact.out
  have hbound := two_winning_card_le r k q m hm L hL H G
  have hpow_eq : r ^ k = r * r ^ (k - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hk]
    rw [pow_succ, mul_comm]
  have hmul : r * r ^ (k - 1) ≤ (q * (q - 1) + 2) * r ^ (k - 1) := by
    calc
      r * r ^ (k - 1) = r ^ k := hpow_eq.symm
      _ ≤ 2 * (winningFinset r k q m L H G).card := hW
      _ ≤ (q * (q - 1) + 2) * r ^ (k - 1) := hbound
  have hpos : 0 < r ^ (k - 1) := Nat.pow_pos hr.pos
  have hle : r ≤ q * (q - 1) + 2 := Nat.le_of_mul_le_mul_right hmul hpos
  omega

end ECDLP.OMDL
