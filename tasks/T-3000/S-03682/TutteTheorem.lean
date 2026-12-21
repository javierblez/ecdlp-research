import Mathlib

/-!
# Tutte's 1-Factor (Perfect Matching) Theorem (1947)

Standalone Lean 4 + Mathlib formalization proved 100% from scratch via
Lovász's (1975) edge-maximal counterexample proof and involution-orbit surgery:

1. **Matching equivalence**: `HasPerfectMatching G` (fixed-point-free involution
   `f : V → V` with `∀ v, G.Adj v (f v)`) and equivalence with a covering set of
   pairwise disjoint edges in `G.edgeFinset`.
2. **Necessity (`tutte_necessary`)**: If `G` admits a perfect matching, then for
   every vertex subset `S : Finset V`, the number of odd connected components of
   `G - S` is at most `S.card`.
3. **Supergraph monotonicity (`tutteCondition_mono`)**: Adding edges to `G` never
   increases the number of odd components of `G - S` (every odd component of
   `G' - S` contains at least one odd component of `G - S`).
4. **Clique-component case (`hasPerfectMatching_of_clique_components`)**: If every
   component of `G - U` (where `U` is the set of universal vertices of `G`) is a
   clique and `TutteCondition G` holds, then `G` admits a perfect matching.
5. **Involution-orbit surgery (`lovasz_orbit_surgery`)**: For any two perfect
   matchings `f₁` of `G + ac` and `f₂` of `G + bd` (where `G.Adj a b`, `G.Adj b c`,
   `¬ G.Adj a c`, `¬ G.Adj b d`), the orbit of `b` under `φ = f₁ ∘ f₂` is disjoint
   from its `f₂`-image and yields a direct perfect matching of `G`.
6. **Tutte's 1-Factor Theorem (`tutte_theorem`)**: A finite simple graph `G` admits
   a perfect matching if and only if `(oddComps G S).card ≤ S.card` for every
   `S : Finset V`.
-/

namespace TutteTheorem

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Part 1: Definitions & Parity of Involution-Paired Finsets -/

/-- A graph `G` has a perfect matching iff there exists a fixed-point-free
    involution `f : V → V` pairing every vertex with an adjacent neighbor. -/
def HasPerfectMatching (G : SimpleGraph V) : Prop :=
  ∃ f : V → V, (∀ v, f (f v) = v) ∧ (∀ v, G.Adj v (f v))

/-- Reachability inside an induced vertex subset `R : Finset V`. -/
def ReachOn (G : SimpleGraph V) (R : Finset V) (u v : V) : Prop :=
  Relation.ReflTransGen (fun a b => a ∈ R ∧ b ∈ R ∧ G.Adj a b) u v

omit [Fintype V] [DecidableEq V] in
private lemma reachOn_symm {G : SimpleGraph V} {R : Finset V} {u v : V}
    (h : ReachOn G R u v) : ReachOn G R v u :=
  h.head_induction_on .refl fun hab _ ih => ih.tail ⟨hab.2.1, hab.1, G.symm.symm _ _ hab.2.2⟩

/-- The connected component of `v` in `G - S` (inside `Finset.univ \ S`). -/
noncomputable def compOf (G : SimpleGraph V) (S : Finset V) (v : V) : Finset V :=
  open Classical in
  (Finset.univ \ S).filter fun w => ReachOn G (Finset.univ \ S) v w

/-- The finset of odd-cardinality connected components of `G - S`. -/
noncomputable def oddComps (G : SimpleGraph V) (S : Finset V) : Finset (Finset V) :=
  open Classical in
  ((Finset.univ \ S).image (compOf G S)).filter fun C => Odd C.card

/-- **Tutte's Condition**: for every vertex subset `S : Finset V`, the number of
    odd connected components of `G - S` is at most `S.card`. -/
def TutteCondition (G : SimpleGraph V) : Prop :=
  ∀ S : Finset V, (oddComps G S).card ≤ S.card

/-- Basic properties of connected components of `G - S`. -/
private lemma mem_compOf_self {G : SimpleGraph V} {S : Finset V} {v : V}
    (hv : v ∈ Finset.univ \ S) : v ∈ compOf G S v := by
  classical
  unfold compOf
  exact Finset.mem_filter.mpr ⟨hv, .refl⟩

private lemma compOf_subset {G : SimpleGraph V} {S : Finset V} (v : V) :
    compOf G S v ⊆ Finset.univ \ S := by
  classical
  unfold compOf
  exact Finset.filter_subset _ _

private lemma compOf_eq_of_mem {G : SimpleGraph V} {S : Finset V} {u v : V}
    (hv : v ∈ compOf G S u) : compOf G S v = compOf G S u := by
  classical
  unfold compOf at hv ⊢
  have hru : ReachOn G (Finset.univ \ S) u v := (Finset.mem_filter.mp hv).2
  ext w
  simp only [Finset.mem_filter]
  constructor
  · rintro ⟨hw, hrw⟩; exact ⟨hw, hru.trans hrw⟩
  · rintro ⟨hw, hrw⟩; exact ⟨hw, (reachOn_symm hru).trans hrw⟩

private lemma compOf_closed {G : SimpleGraph V} {S : Finset V} {u a b : V}
    (ha : a ∈ compOf G S u) (hb : b ∈ Finset.univ \ S) (hab : G.Adj a b) :
    b ∈ compOf G S u := by
  classical
  unfold compOf at ha ⊢
  have ha1 := (Finset.mem_filter.mp ha).1
  have ha2 := (Finset.mem_filter.mp ha).2
  exact Finset.mem_filter.mpr ⟨hb, ha2.tail ⟨ha1, hb, hab⟩⟩

omit [Fintype V] in
/-- Any finite set admitting a fixed-point-free involution has even cardinality. -/
private lemma even_card_of_involution_no_fix {A : Finset V} {f : V → V}
    (hf : ∀ x ∈ A, f x ∈ A ∧ f (f x) = x ∧ f x ≠ x) : Even A.card := by
  classical
  suffices ∀ n : ℕ, ∀ A : Finset V, A.card = n →
      (∀ x ∈ A, f x ∈ A ∧ f (f x) = x ∧ f x ≠ x) → Even A.card from
    this A.card A rfl hf
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro A hcard hinv
    rcases A.eq_empty_or_nonempty with rfl | ⟨a, haA⟩
    · exact ⟨0, rfl⟩
    · obtain ⟨hfaA, hffa, hfane⟩ := hinv a haA
      let A' := (A.erase a).erase (f a)
      have hfa_er : f a ∈ A.erase a := Finset.mem_erase.mpr ⟨hfane, hfaA⟩
      have hcard' : A'.card + 2 = A.card := by
        dsimp only [A']
        have h1 := Finset.card_erase_add_one hfa_er
        have h2 := Finset.card_erase_add_one haA
        omega
      have hlt : A'.card < n := by omega
      have hinv' : ∀ x ∈ A', f x ∈ A' ∧ f (f x) = x ∧ f x ≠ x := by
        intro x hx
        have hxfa : x ≠ f a := (Finset.mem_erase.mp hx).1
        have hxa : x ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
        have hxA : x ∈ A := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).2
        obtain ⟨hfxA, hffx, hfxne⟩ := hinv x hxA
        refine ⟨Finset.mem_erase.mpr ⟨?_, Finset.mem_erase.mpr ⟨?_, hfxA⟩⟩, hffx, hfxne⟩
        · intro h
          have : f (f x) = f (f a) := congrArg f h
          rw [hffx, hffa] at this
          exact hxa this
        · intro h
          have : f (f x) = f a := congrArg f h
          rw [hffx] at this
          exact hxfa this
      obtain ⟨k, hk⟩ := ih A'.card hlt A' rfl hinv'
      exact ⟨k + 1, by omega⟩

/-- Equivalence between `HasPerfectMatching G` and an edge-set perfect matching
    (a set of edges of `G` whose incident edges cover every vertex uniquely). -/
theorem hasPerfectMatching_iff_edgeSet (G : SimpleGraph V) :
    HasPerfectMatching G ↔
    ∃ M : Finset (Sym2 V), (∀ e ∈ M, e ∈ G.edgeSet) ∧
      (∀ v : V, ∃! e ∈ M, v ∈ e) := by
  classical
  constructor
  · rintro ⟨f, hinv, hadj⟩
    let M : Finset (Sym2 V) := Finset.univ.image fun v => s(v, f v)
    refine ⟨M, ?_, fun v => ⟨s(v, f v), ⟨Finset.mem_image.mpr ⟨v, Finset.mem_univ v, rfl⟩,
      Sym2.mem_mk_left v (f v)⟩, ?_⟩⟩
    · intro e he
      obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp he
      exact hadj v
    · rintro e ⟨heM, hve⟩
      obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp heM
      rcases Sym2.mem_iff.mp hve with rfl | rfl
      · rfl
      · rw [hinv w, Sym2.eq_swap]
  · rintro ⟨M, hMG, hcov⟩
    have hex_partner : ∀ v : V, ∃ w : V, s(v, w) ∈ M := fun v => by
      obtain ⟨e, ⟨heM, hve⟩, _⟩ := hcov v
      obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hve
      exact ⟨w, heM⟩
    let f : V → V := fun v => Classical.choose (hex_partner v)
    have hfM : ∀ v : V, s(v, f v) ∈ M := fun v => Classical.choose_spec (hex_partner v)
    refine ⟨f, fun v => ?_, fun v => hMG s(v, f v) (hfM v)⟩
    have heq : s(f v, f (f v)) = s(v, f v) :=
      (hcov (f v)).unique ⟨hfM (f v), Sym2.mem_mk_left _ _⟩ ⟨hfM v, Sym2.mem_mk_right _ _⟩
    have hmem : f (f v) ∈ s(v, f v) := heq ▸ Sym2.mem_mk_right (f v) (f (f v))
    rcases Sym2.mem_iff.mp hmem with h | h
    · exact h
    · exact (G.loopless.irrefl (f v) (by simpa [h] using hMG s(f v, f (f v)) (hfM (f v)))).elim

/-! ### Part 2: Necessity & Supergraph Monotonicity of Tutte's Condition -/

/-- **Necessity of Tutte's Condition**: if `G` has a perfect matching, then for every
    `S : Finset V`, the number of odd components of `G - S` is at most `S.card`. -/
theorem tutte_necessary (G : SimpleGraph V) (hpm : HasPerfectMatching G) :
    TutteCondition G := by
  classical
  obtain ⟨f, hinv, hadj⟩ := hpm
  intro S
  have hex_out : ∀ C ∈ oddComps G S, ∃ v ∈ C, f v ∈ S := by
    intro C hC
    unfold oddComps at hC
    have hCimg := (Finset.mem_filter.mp hC).1
    have hCodd := (Finset.mem_filter.mp hC).2
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hCimg
    by_contra hno
    push Not at hno
    have hclosed : ∀ x ∈ compOf G S u, f x ∈ compOf G S u ∧ f (f x) = x ∧ f x ≠ x := by
      intro x hx
      have hfxS : f x ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hno x hx⟩
      exact ⟨compOf_closed hx hfxS (hadj x), hinv x, (G.ne_of_adj (hadj x)).symm⟩
    have heven := even_card_of_involution_no_fix hclosed
    exact Nat.not_even_iff_odd.mpr hCodd heven
  rcases (oddComps G S).eq_empty_or_nonempty with hemp | ⟨C₀, hC₀⟩
  · simp [hemp]
  · obtain ⟨v₀, _⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero (by
      have hodd := (Finset.mem_filter.mp hC₀).2
      intro h0; rw [h0] at hodd; exact Nat.not_odd_zero hodd))
    let mapC : Finset V → V := fun C =>
      if h : C ∈ oddComps G S then f (Classical.choose (hex_out C h)) else v₀
    refine Finset.card_le_card_of_injOn mapC ?_ ?_
    · intro C hC
      dsimp only [mapC]
      split_ifs with h
      · exact (Classical.choose_spec (hex_out C h)).2
      · exact (h hC).elim
    · intro C₁ hC₁ C₂ hC₂ heq
      dsimp only [mapC] at heq
      split_ifs at heq with h1' h2'
      · have h1 := Classical.choose_spec (hex_out C₁ h1')
        have h2 := Classical.choose_spec (hex_out C₂ h2')
        have hv : Classical.choose (hex_out C₁ h1') = Classical.choose (hex_out C₂ h2') := by
          have := congrArg f heq
          rwa [hinv, hinv] at this
        unfold oddComps at hC₁ hC₂
        obtain ⟨u₁, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hC₁).1
        obtain ⟨u₂, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hC₂).1
        rw [← compOf_eq_of_mem h1.1, hv, compOf_eq_of_mem h2.1]
      · exact (h2' hC₂).elim
      · exact (h1' hC₁).elim
      · exact (h1' hC₁).elim

/-- **Supergraph Monotonicity of Odd Components**: if `G ≤ G'`, then for every
    `S : Finset V`, every odd component of `G' - S` contains an odd component of `G - S`,
    and hence `(oddComps G' S).card ≤ (oddComps G S).card`. -/
theorem oddComps_card_le_of_le {G G' : SimpleGraph V} (hle : G ≤ G') (S : Finset V) :
    (oddComps G' S).card ≤ (oddComps G S).card := by
  classical
  have hreach_le : ∀ u v, ReachOn G (Finset.univ \ S) u v → ReachOn G' (Finset.univ \ S) u v :=
    fun _ _ h => h.head_induction_on .refl fun hab _ ih =>
      Relation.ReflTransGen.head ⟨hab.1, hab.2.1, hle hab.2.2⟩ ih
  have hex_sub : ∀ C' ∈ oddComps G' S, ∃ C ∈ oddComps G S, C ⊆ C' := by
    intro C' hC'
    unfold oddComps at hC'
    have hC'img := (Finset.mem_filter.mp hC').1
    have hC'odd := (Finset.mem_filter.mp hC').2
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hC'img
    let subs : Finset (Finset V) := (compOf G' S u).image (compOf G S)
    have hsub_in : ∀ C ∈ subs, C ⊆ compOf G' S u := by
      intro C hC
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hC
      intro z hz
      have hzw : ReachOn G (Finset.univ \ S) w z := (Finset.mem_filter.mp hz).2
      have hwu : ReachOn G' (Finset.univ \ S) u w := (Finset.mem_filter.mp hw).2
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).1, hwu.trans (hreach_le w z hzw)⟩
    have hdisj : (subs : Set (Finset V)).PairwiseDisjoint id := by
      intro A hA B hB hne
      change Disjoint A B
      rw [Finset.disjoint_left]
      intro z hzA hzB
      obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hA
      obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hB
      exact hne ((compOf_eq_of_mem hzA).symm.trans (compOf_eq_of_mem hzB))
    have hbiU : subs.biUnion id = compOf G' S u := by
      ext z
      simp only [Finset.mem_biUnion, id_eq]
      constructor
      · rintro ⟨C, hC, hzC⟩; exact hsub_in C hC hzC
      · intro hz
        exact ⟨compOf G S z, Finset.mem_image.mpr ⟨z, hz, rfl⟩,
          mem_compOf_self (compOf_subset u hz)⟩
    have hsum : (compOf G' S u).card = ∑ C ∈ subs, C.card := by
      simpa using (hbiU ▸ Finset.card_biUnion hdisj : (compOf G' S u).card = ∑ C ∈ subs, (id C).card)
    by_contra hno
    push Not at hno
    have hall_even : ∀ C ∈ subs, Even C.card := by
      intro C hC
      obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hC
      by_contra hneven
      have hodd : Odd (compOf G S w).card := Nat.not_even_iff_odd.mp hneven
      have hmem : compOf G S w ∈ oddComps G S := by
        unfold oddComps
        exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨w, compOf_subset u hw, rfl⟩, hodd⟩
      exact hno (compOf G S w) hmem (hsub_in (compOf G S w) hC)
    have hsum_even : Even (∑ C ∈ subs, C.card) := by
      have haux : ∀ s : Finset (Finset V), (∀ C ∈ s, Even C.card) → Even (∑ C ∈ s, C.card) := by
        intro s
        induction s using Finset.induction_on with
        | empty => intro _; exact ⟨0, rfl⟩
        | @insert A s hAs ih =>
          intro h
          rw [Finset.sum_insert hAs]
          exact (h A (Finset.mem_insert_self A s)).add
            (ih (fun C hC => h C (Finset.mem_insert_of_mem hC)))
      exact haux subs hall_even
    rw [← hsum] at hsum_even
    exact Nat.not_even_iff_odd.mpr hC'odd hsum_even
  let mapSub : Finset V → Finset V := fun C' =>
    if h : C' ∈ oddComps G' S then Classical.choose (hex_sub C' h) else ∅
  refine Finset.card_le_card_of_injOn mapSub ?_ ?_
  · intro C' hC'
    dsimp only [mapSub]
    split_ifs with h
    · exact (Classical.choose_spec (hex_sub C' h)).1
    · exact (h hC').elim
  · intro C₁ hC₁ C₂ hC₂ heq
    dsimp only [mapSub] at heq
    split_ifs at heq with h1' h2'
    · have h1 := Classical.choose_spec (hex_sub C₁ h1')
      have h2 := Classical.choose_spec (hex_sub C₂ h2')
      have hC1odd : Odd (Classical.choose (hex_sub C₁ h1')).card :=
        (Finset.mem_filter.mp h1.1).2
      obtain ⟨z, hz⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero fun h0 => by
        rw [h0] at hC1odd; exact Nat.not_odd_zero hC1odd)
      have hz1 : z ∈ C₁ := h1.2 hz
      have hz2 : z ∈ C₂ := h2.2 (heq ▸ hz)
      unfold oddComps at hC₁ hC₂
      obtain ⟨u₁, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hC₁).1
      obtain ⟨u₂, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hC₂).1
      exact (compOf_eq_of_mem hz1).symm.trans (compOf_eq_of_mem hz2)
    · exact (h2' hC₂).elim
    · exact (h1' hC₁).elim
    · exact (h1' hC₁).elim

theorem tutteCondition_mono {G G' : SimpleGraph V} (hle : G ≤ G') (hT : TutteCondition G) :
    TutteCondition G' := fun S => le_trans (oddComps_card_le_of_le hle S) (hT S)

/-- Under `TutteCondition G`, `Fintype.card V` is even (take `S = ∅`). -/
private lemma even_card_of_tutteCondition {G : SimpleGraph V} (hT : TutteCondition G) :
    Even (Fintype.card V) := by
  classical
  have h0 : (oddComps G ∅).card = 0 := Nat.eq_zero_of_le_zero (by simpa using hT ∅)
  let comps : Finset (Finset V) := (Finset.univ \ ∅).image (compOf G ∅)
  have hdisj : (comps : Set (Finset V)).PairwiseDisjoint id := by
    intro A hA B hB hne
    change Disjoint A B
    rw [Finset.disjoint_left]
    intro z hzA hzB
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hB
    exact hne ((compOf_eq_of_mem hzA).symm.trans (compOf_eq_of_mem hzB))
  have hbiU : comps.biUnion id = Finset.univ := by
    ext z
    simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
    exact ⟨compOf G ∅ z, Finset.mem_image.mpr ⟨z, by simp, rfl⟩, mem_compOf_self (by simp)⟩
  have hsum : Fintype.card V = ∑ C ∈ comps, C.card := by
    rw [← Finset.card_univ]
    simpa using (hbiU ▸ Finset.card_biUnion hdisj : (Finset.univ : Finset V).card = ∑ C ∈ comps, (id C).card)
  have hall_even : ∀ C ∈ comps, Even C.card := by
    intro C hC
    by_contra hneven
    have hmem : C ∈ oddComps G ∅ :=
      Finset.mem_filter.mpr ⟨hC, Nat.not_even_iff_odd.mp hneven⟩
    have hpos : 0 < (oddComps G ∅).card := Finset.card_pos.mpr ⟨C, hmem⟩
    omega
  rw [hsum]
  have haux : ∀ s : Finset (Finset V), (∀ C ∈ s, Even C.card) → Even (∑ C ∈ s, C.card) := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro _; exact ⟨0, rfl⟩
    | @insert A s hAs ih =>
      intro h
      rw [Finset.sum_insert hAs]
      exact (h A (Finset.mem_insert_self A s)).add
        (ih (fun C hC => h C (Finset.mem_insert_of_mem hC)))
  exact haux comps hall_even

/-! ### Part 3: Clique-Component Base Case (Universal Vertices `U`) -/

omit [Fintype V] in
/-- Any even-cardinality finset `A` can be paired up by a fixed-point-free involution on `A`. -/
private lemma exists_pairing_on_even (A : Finset V) (heven : Even A.card) :
    ∃ f : V → V, (∀ v ∈ A, f v ∈ A ∧ f (f v) = v ∧ f v ≠ v) ∧
      (∀ v ∉ A, f v = v) := by
  classical
  suffices ∀ k : ℕ, ∀ A : Finset V, A.card = 2 * k →
      ∃ f : V → V, (∀ v ∈ A, f v ∈ A ∧ f (f v) = v ∧ f v ≠ v) ∧
        (∀ v ∉ A, f v = v) by
    obtain ⟨k, hk⟩ := heven
    exact this k A (by omega)
  intro k
  induction k with
  | zero =>
    intro A hA
    have hemp : A = ∅ := Finset.card_eq_zero.mp (by omega)
    subst hemp
    exact ⟨id, fun _ h => by simp at h, fun _ _ => rfl⟩
  | succ k ih =>
    intro A hA
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
    obtain ⟨b, hb⟩ := Finset.card_pos.mp (by
      have := Finset.card_erase_add_one ha; omega : 0 < (A.erase a).card)
    have hba : b ≠ a := (Finset.mem_erase.mp hb).1
    have hbA : b ∈ A := (Finset.mem_erase.mp hb).2
    let A' := (A.erase a).erase b
    have hA'card : A'.card = 2 * k := by
      dsimp only [A']
      have h1 := Finset.card_erase_add_one hb
      have h2 := Finset.card_erase_add_one ha
      omega
    obtain ⟨f', hf'in, hf'out⟩ := ih A' hA'card
    let f : V → V := fun v => if v = a then b else if v = b then a else f' v
    have haA' : a ∉ A' := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).1 rfl
    have hbA' : b ∉ A' := fun h => (Finset.mem_erase.mp h).1 rfl
    refine ⟨f, fun v hv => ?_, fun v hv => ?_⟩
    · by_cases hva : v = a
      · subst v; dsimp only [f]; simp [hba, hba.symm, hbA]
      · by_cases hvb : v = b
        · subst v; dsimp only [f]; simp [hba, hba.symm, ha]
        · have hvA' : v ∈ A' := Finset.mem_erase.mpr ⟨hvb, Finset.mem_erase.mpr ⟨hva, hv⟩⟩
          obtain ⟨h1, h2, h3⟩ := hf'in v hvA'
          have hfva : f' v ≠ a := fun h => haA' (h ▸ h1)
          have hfvb : f' v ≠ b := fun h => hbA' (h ▸ h1)
          dsimp only [f]
          simp only [hva, hvb, hfva, hfvb, ↓reduceIte]
          exact ⟨(Finset.mem_erase.mp (Finset.mem_erase.mp h1).2).2, h2, h3⟩
    · have hva : v ≠ a := fun h => hv (h ▸ ha)
      have hvb : v ≠ b := fun h => hv (h ▸ hbA)
      have hvA' : v ∉ A' := fun h => hv (Finset.mem_erase.mp (Finset.mem_erase.mp h).2).2
      dsimp only [f]
      simp only [hva, hvb, ↓reduceIte]
      exact hf'out v hvA'

/-- Existence of an injective map from a smaller finset into a larger finset. -/
private lemma exists_inj_finset {α β : Type*} [DecidableEq α] [DecidableEq β] [Nonempty β]
    (s : Finset α) (t : Finset β) (hle : s.card ≤ t.card) :
    ∃ g : α → β, (∀ a ∈ s, g a ∈ t) ∧ Set.InjOn g s := by
  classical
  induction s using Finset.induction_on generalizing t with
  | empty =>
    exact ⟨fun _ => Classical.arbitrary β, fun _ h => by simp at h, fun _ h => by simp at h⟩
  | @insert a s has ih =>
    have htne : t.Nonempty := Finset.card_pos.mp (by rw [Finset.card_insert_of_notMem has] at hle; omega)
    obtain ⟨b, hb⟩ := htne
    have hle' : s.card ≤ (t.erase b).card := by
      have h1 := Finset.card_insert_of_notMem has
      have h2 := Finset.card_erase_add_one hb
      omega
    obtain ⟨g, hg_mem, hg_inj⟩ := ih (t.erase b) hle'
    refine ⟨fun x => if x = a then b else g x, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_insert.mp hx with hxa | hxs
      · subst x; simp [hb]
      · have hxa : x ≠ a := fun h => has (h ▸ hxs)
        simp only [hxa, ↓reduceIte]
        exact Finset.erase_subset b t (hg_mem x hxs)
    · intro x hx y hy hxy
      rcases Finset.mem_insert.mp hx with hxa | hxs <;>
      rcases Finset.mem_insert.mp hy with hya | hys
      · exact hxa.trans hya.symm
      · subst x
        have hya : y ≠ a := fun h => has (h ▸ hys)
        simp only [↓reduceIte, hya] at hxy
        exact ((Finset.mem_erase.mp (hg_mem y hys)).1 hxy.symm).elim
      · subst y
        have hxa : x ≠ a := fun h => has (h ▸ hxs)
        simp only [hxa, ↓reduceIte] at hxy
        exact ((Finset.mem_erase.mp (hg_mem x hxs)).1 hxy).elim
      · have hxa : x ≠ a := fun h => has (h ▸ hxs)
        have hya : y ≠ a := fun h => has (h ▸ hys)
        simp only [hxa, hya, ↓reduceIte] at hxy
        exact hg_inj hxs hys hxy

/-- The set of universal vertices of `G` (adjacent to every other vertex). -/
noncomputable def universalVerts (G : SimpleGraph V) : Finset V :=
  open Classical in
  Finset.univ.filter fun u => ∀ w, w ≠ u → G.Adj u w

/-- **Case 1 (All components of `G - U` are cliques)**: if `U = universalVerts G`,
    every component of `G - U` is a clique, and `TutteCondition G` holds,
    then `G` admits a perfect matching. -/
theorem hasPerfectMatching_of_clique_components (G : SimpleGraph V)
    (hT : TutteCondition G)
    (hclique : ∀ v ∈ Finset.univ \ universalVerts G,
      ∀ a ∈ compOf G (universalVerts G) v,
      ∀ b ∈ compOf G (universalVerts G) v,
      a ≠ b → G.Adj a b) :
    HasPerfectMatching G := by
  classical
  let U : Finset V := universalVerts G
  have hUadj : ∀ u ∈ U, ∀ w : V, w ≠ u → G.Adj u w := fun u hu => by
    unfold U universalVerts at hu
    exact (Finset.mem_filter.mp hu).2
  let comps : Finset (Finset V) := (Finset.univ \ U).image (compOf G U)
  let odds : Finset (Finset V) := oddComps G U
  have hcard_le : odds.card ≤ U.card := hT U
  -- For each odd component C, pick a representative vertex rep C ∈ C.
  have hrep_ex : ∀ C ∈ odds, ∃ v : V, v ∈ C := fun C hC => by
    have hodd := (Finset.mem_filter.mp hC).2
    exact Finset.card_pos.mp (Nat.pos_of_ne_zero fun h0 => by rw [h0] at hodd; exact Nat.not_odd_zero hodd)
  -- If V is empty, HasPerfectMatching G is trivial!
  rcases (Finset.univ : Finset V).eq_empty_or_nonempty with hV | ⟨v_any, _⟩
  · refine ⟨id, fun _ => rfl, fun v => ?_⟩
    have := Finset.mem_univ v
    rw [hV] at this
    simp at this
  haveI : Nonempty V := ⟨v_any⟩
  obtain ⟨g, hg_mem, hg_inj⟩ := exists_inj_finset odds U hcard_le
  -- Define for each C ∈ comps the remaining even subset `rem C` after removing `rep C` (if C ∈ odds).
  let rep : Finset V → V := fun C => if h : C ∈ odds then Classical.choose (hrep_ex C h) else v_any
  have hrep_mem : ∀ C ∈ odds, rep C ∈ C := fun C hC => by
    dsimp only [rep]; simp only [hC, ↓reduceDIte]; exact Classical.choose_spec (hrep_ex C hC)
  let rem : Finset V → Finset V := fun C => if C ∈ odds then C.erase (rep C) else C
  have hrem_even : ∀ C ∈ comps, Even (rem C).card := by
    intro C hC
    dsimp only [rem]
    by_cases hodd : C ∈ odds
    · simp only [hodd, ↓reduceIte]
      have hCodd : Odd C.card := (Finset.mem_filter.mp hodd).2
      have h1 := Finset.card_erase_add_one (hrep_mem C hodd)
      obtain ⟨m, hm⟩ := hCodd
      exact ⟨m, by omega⟩
    · simp only [hodd, ↓reduceIte]
      by_contra hneven
      exact hodd (Finset.mem_filter.mpr ⟨hC, Nat.not_even_iff_odd.mp hneven⟩)
  -- For each C ∈ comps, choose an internal pairing `pairC C` on `rem C`.
  let pairC : Finset V → (V → V) := fun C =>
    if h : C ∈ comps then Classical.choose (exists_pairing_on_even (rem C) (hrem_even C h)) else id
  have hpairC_spec : ∀ C ∈ comps,
      (∀ v ∈ rem C, pairC C v ∈ rem C ∧ pairC C (pairC C v) = v ∧ pairC C v ≠ v) := fun C hC => by
    dsimp only [pairC]; simp only [hC, ↓reduceDIte]
    exact (Classical.choose_spec (exists_pairing_on_even (rem C) (hrem_even C hC))).1
  -- Remaining unmatched vertices of U: `Urem := U \ odds.image g`.
  let Uused : Finset V := odds.image g
  let Urem : Finset V := U \ Uused
  have hUused_sub : Uused ⊆ U := fun u hu => by
    obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hu
    exact hg_mem C hC
  have hUused_card : Uused.card = odds.card := Finset.card_image_of_injOn hg_inj
  -- Prove `Even Urem.card` by counting: `|V| = |U| + ∑_{C ∈ comps} |C|`!
  have hcomps_disj : (comps : Set (Finset V)).PairwiseDisjoint id := by
    intro A hA B hB hne
    change Disjoint A B
    rw [Finset.disjoint_left]
    intro z hzA hzB
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hA
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hB
    exact hne ((compOf_eq_of_mem hzA).symm.trans (compOf_eq_of_mem hzB))
  have hcomps_biU : comps.biUnion id = Finset.univ \ U := by
    ext z
    simp only [Finset.mem_biUnion, id_eq]
    constructor
    · rintro ⟨C, hC, hzC⟩
      obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hC
      exact compOf_subset w hzC
    · intro hz
      exact ⟨compOf G U z, Finset.mem_image.mpr ⟨z, hz, rfl⟩, mem_compOf_self hz⟩
  have hsum_V : Fintype.card V = U.card + ∑ C ∈ comps, C.card := by
    have h1 : Fintype.card V = U.card + (Finset.univ \ U).card := by
      rw [← Finset.card_univ, ← Finset.card_sdiff_add_card_eq_card (Finset.subset_univ U)]
      omega
    have h2 : (Finset.univ \ U).card = ∑ C ∈ comps, C.card := by
      simpa using (hcomps_biU ▸ Finset.card_biUnion hcomps_disj : (Finset.univ \ U).card = ∑ C ∈ comps, (id C).card)
    omega
  have hsum_rem : ∑ C ∈ comps, C.card = odds.card + ∑ C ∈ comps, (rem C).card := by
    have hpt : ∀ C ∈ comps, C.card = (if C ∈ odds then 1 else 0) + (rem C).card := by
      intro C hC
      dsimp only [rem]
      by_cases hodd : C ∈ odds
      · simp only [hodd, ↓reduceIte]
        have := Finset.card_erase_add_one (hrep_mem C hodd)
        omega
      · simp [hodd]
    rw [Finset.sum_congr rfl hpt, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_boole]
    have hfilt : comps.filter (fun C => C ∈ odds) = odds := by
      ext C; simp only [Finset.mem_filter, and_iff_right_iff_imp]
      intro h; exact (Finset.mem_filter.mp h).1
    rw [hfilt]
    simp
  have hsum_rem_even : Even (∑ C ∈ comps, (rem C).card) := by
    have haux : ∀ s : Finset (Finset V), (∀ C ∈ s, Even (rem C).card) → Even (∑ C ∈ s, (rem C).card) := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _; exact ⟨0, rfl⟩
      | @insert A s hAs ih =>
        intro h
        rw [Finset.sum_insert hAs]
        exact (h A (Finset.mem_insert_self A s)).add
          (ih (fun C hC => h C (Finset.mem_insert_of_mem hC)))
    exact haux comps hrem_even
  have hUrem_even : Even Urem.card := by
    have hVeven := even_card_of_tutteCondition hT
    have hUsdiff : Urem.card + Uused.card = U.card :=
      Finset.card_sdiff_add_card_eq_card hUused_sub
    obtain ⟨a, ha⟩ := hVeven
    obtain ⟨b, hb⟩ := hsum_rem_even
    rw [hUused_card] at hUsdiff
    exact ⟨a - b - odds.card, by omega⟩
  obtain ⟨pairU, hpairU_in, _⟩ := exists_pairing_on_even Urem hUrem_even
  -- Inverse of g on Uused:
  have hinv_g : ∀ u ∈ Uused, ∃ C ∈ odds, g C = u := fun u hu => Finset.mem_image.mp hu
  -- Assemble the global involution `f : V → V`!
  let f : V → V := fun v =>
    if hvU : v ∈ U then
      if hvUsed : v ∈ Uused then
        rep (Classical.choose (hinv_g v hvUsed))
      else
        pairU v
    else
      let C := compOf G U v
      if hodd : C ∈ odds ∧ v = rep C then
        g C
      else
        pairC C v
  -- Helper lemmas on `f`:
  have hf_Uused : ∀ C ∈ odds, f (g C) = rep C := by
    intro C hC
    have hgU : g C ∈ U := hg_mem C hC
    have hgUsed : g C ∈ Uused := Finset.mem_image.mpr ⟨C, hC, rfl⟩
    dsimp only [f]
    simp only [hgU, hgUsed, ↓reduceDIte]
    have hsp := Classical.choose_spec (hinv_g (g C) hgUsed)
    have hCeq : Classical.choose (hinv_g (g C) hgUsed) = C := hg_inj hsp.1 hC hsp.2
    rw [hCeq]
  have hf_rep : ∀ C ∈ odds, f (rep C) = g C := by
    intro C hC
    have hCcomps : C ∈ comps := (Finset.mem_filter.mp hC).1
    obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hCcomps
    have hrC : rep (compOf G U u) ∈ compOf G U u := hrep_mem _ hC
    have hrNotU : rep (compOf G U u) ∉ U := (Finset.mem_sdiff.mp (compOf_subset u hrC)).2
    have hcomp_eq : compOf G U (rep (compOf G U u)) = compOf G U u := compOf_eq_of_mem hrC
    dsimp only [f]
    simp only [hrNotU, hcomp_eq, hC, true_and, ↓reduceDIte]
  refine ⟨f, fun v => ?_, fun v => ?_⟩
  · -- Involution: `f (f v) = v`
    by_cases hvU : v ∈ U
    · by_cases hvUsed : v ∈ Uused
      · obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hvUsed
        rw [hf_Uused C hC, hf_rep C hC]
      · have hvUrem : v ∈ Urem := Finset.mem_sdiff.mpr ⟨hvU, hvUsed⟩
        dsimp only [f]
        simp only [hvU, hvUsed, ↓reduceDIte]
        obtain ⟨h1, h2, _⟩ := hpairU_in v hvUrem
        have h1U : pairU v ∈ U := (Finset.mem_sdiff.mp h1).1
        have h1NotUsed : pairU v ∉ Uused := (Finset.mem_sdiff.mp h1).2
        simp only [h1U, h1NotUsed, ↓reduceDIte, h2]
    · have hvS : v ∈ Finset.univ \ U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvU⟩
      let C := compOf G U v
      have hCcomps : C ∈ comps := Finset.mem_image.mpr ⟨v, hvS, rfl⟩
      have hvC : v ∈ C := mem_compOf_self hvS
      by_cases hodd : C ∈ odds ∧ v = rep C
      · rw [hodd.2, hf_rep C hodd.1, hf_Uused C hodd.1]
      · have hvRem : v ∈ rem C := by
          dsimp only [rem]
          by_cases hCo : C ∈ odds
          · simp only [hCo, ↓reduceIte]
            exact Finset.mem_erase.mpr ⟨fun h => hodd ⟨hCo, h⟩, hvC⟩
          · simp only [hCo, ↓reduceIte]; exact hvC
        obtain ⟨h1, h2, _⟩ := hpairC_spec C hCcomps v hvRem
        have h1C : pairC C v ∈ C := by
          dsimp only [rem] at h1
          by_cases hCo : C ∈ odds
          · simp only [hCo, ↓reduceIte] at h1; exact (Finset.mem_erase.mp h1).2
          · simp only [hCo, ↓reduceIte] at h1; exact h1
        have h1NotU : pairC C v ∉ U := (Finset.mem_sdiff.mp (compOf_subset v h1C)).2
        have h1comp : compOf G U (pairC C v) = C := compOf_eq_of_mem h1C
        have h1notodd : ¬ (C ∈ odds ∧ pairC C v = rep C) := by
          rintro ⟨hCo, heq⟩
          dsimp only [rem] at h1
          simp only [hCo, ↓reduceIte] at h1
          exact (Finset.mem_erase.mp h1).1 heq
        have hfv : f v = pairC C v := by
          dsimp only [f]
          dsimp only [C] at hodd
          simp only [hvU, hodd, ↓reduceDIte]
          rfl
        rw [hfv]
        dsimp only [f]
        simp only [h1NotU, h1comp, h1notodd, ↓reduceDIte, h2]
  · -- Adjacency: `G.Adj v (f v)`
    by_cases hvU : v ∈ U
    · by_cases hvUsed : v ∈ Uused
      · obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hvUsed
        rw [hf_Uused C hC]
        have hrC : rep C ∈ C := hrep_mem C hC
        obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hC).1
        have hrNotU : rep (compOf G U u) ∉ U := (Finset.mem_sdiff.mp (compOf_subset u hrC)).2
        exact hUadj (g (compOf G U u)) (hg_mem _ hC) (rep (compOf G U u)) (fun h => hrNotU (h ▸ hg_mem _ hC))
      · have hvUrem : v ∈ Urem := Finset.mem_sdiff.mpr ⟨hvU, hvUsed⟩
        dsimp only [f]
        simp only [hvU, hvUsed, ↓reduceDIte]
        obtain ⟨_, _, hne⟩ := hpairU_in v hvUrem
        exact hUadj v hvU (pairU v) hne
    · have hvS : v ∈ Finset.univ \ U := Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvU⟩
      let C := compOf G U v
      have hCcomps : C ∈ comps := Finset.mem_image.mpr ⟨v, hvS, rfl⟩
      have hvC : v ∈ C := mem_compOf_self hvS
      by_cases hodd : C ∈ odds ∧ v = rep C
      · rw [hodd.2, hf_rep C hodd.1]
        have hgU : g C ∈ U := hg_mem C hodd.1
        have hne : rep C ≠ g C := fun h => hvU (hodd.2 ▸ h ▸ hgU)
        exact G.symm.symm _ _ (hUadj (g C) hgU (rep C) hne)
      · have hvRem : v ∈ rem C := by
          dsimp only [rem]
          by_cases hCo : C ∈ odds
          · simp only [hCo, ↓reduceIte]
            exact Finset.mem_erase.mpr ⟨fun h => hodd ⟨hCo, h⟩, hvC⟩
          · simp only [hCo, ↓reduceIte]; exact hvC
        obtain ⟨h1, _, hne⟩ := hpairC_spec C hCcomps v hvRem
        have h1C : pairC C v ∈ C := by
          dsimp only [rem] at h1
          by_cases hCo : C ∈ odds
          · simp only [hCo, ↓reduceIte] at h1; exact (Finset.mem_erase.mp h1).2
          · simp only [hCo, ↓reduceIte] at h1; exact h1
        have hfv : f v = pairC C v := by
          dsimp only [f]
          dsimp only [C] at hodd
          simp only [hvU, hodd, ↓reduceDIte]
          rfl
        rw [hfv]
        exact hclique v hvS v hvC (pairC C v) h1C hne.symm

/-! ### Part 4: Lovász's Involution-Orbit Surgery & Tutte's 1-Factor Theorem -/

/-- Add a single undirected edge `{x, y}` (`x ≠ y`) to a simple graph `G`. -/
def addEdge (G : SimpleGraph V) (x y : V) : SimpleGraph V where
  Adj u v := G.Adj u v ∨ (u ≠ v ∧ ((u = x ∧ v = y) ∨ (u = y ∧ v = x)))
  symm := ⟨fun _ _ h => by
    rcases h with h | ⟨hne, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact Or.inl (G.symm.symm _ _ h)
    · exact Or.inr ⟨hne.symm, Or.inr ⟨rfl, rfl⟩⟩
    · exact Or.inr ⟨hne.symm, Or.inl ⟨rfl, rfl⟩⟩⟩
  loopless := ⟨fun u h => by
    rcases h with h | ⟨hne, _⟩
    · exact G.loopless.irrefl u h
    · exact hne rfl⟩

omit [Fintype V] [DecidableEq V] in
/-- Key parity lemma for fixed-point-free involutions `f₁, f₂`:
    for every `r : ℕ` and `x : V`, `(f₁ ∘ f₂)^[r] x ≠ f₂ x`.
    Consequently the `φ`-orbit of `b` and its `f₂`-image are completely disjoint! -/
theorem iterate_comp_ne_involution {f₁ f₂ : V → V}
    (hf₁ : ∀ v, f₁ (f₁ v) = v) (hf₂ : ∀ v, f₂ (f₂ v) = v)
    (hnf₁ : ∀ v, f₁ v ≠ v) (hnf₂ : ∀ v, f₂ v ≠ v) :
    ∀ (r : ℕ) (x : V), (f₁ ∘ f₂)^[r] x ≠ f₂ x := by
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
    intro x
    match r with
    | 0 => exact (hnf₂ x).symm
    | 1 => exact hnf₁ (f₂ x)
    | r + 2 =>
      intro heq
      have hstep : (f₁ ∘ f₂)^[r] ((f₁ ∘ f₂) x) = f₂ ((f₁ ∘ f₂) x) := by
        have h1 : (f₁ ∘ f₂)^[r + 2] x = (f₁ ∘ f₂) ((f₁ ∘ f₂)^[r + 1] x) :=
          Function.iterate_succ_apply' (f₁ ∘ f₂) (r + 1) x
        rw [h1] at heq
        have h2 := congrArg (fun z => f₂ (f₁ z)) heq
        dsimp only [Function.comp_apply] at h2
        rw [hf₁, hf₂] at h2
        rwa [Function.iterate_succ_apply] at h2
      exact ih r (by omega) ((f₁ ∘ f₂) x) hstep

/-- **Lovász's Involution-Orbit Surgery (1975)**:
    Given `a, b, c, d : V` with `G.Adj a b`, `G.Adj b c`, `¬ G.Adj a c`, `¬ G.Adj b d`,
    and perfect matchings `f₁` of `addEdge G a c` and `f₂` of `addEdge G b d`,
    construct an explicit perfect matching of `G` directly. -/
theorem lovasz_orbit_surgery (G : SimpleGraph V) {a b c d : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hnac : ¬ G.Adj a c) (hnbd : ¬ G.Adj b d)
    (hpm₁ : HasPerfectMatching (addEdge G a c))
    (hpm₂ : HasPerfectMatching (addEdge G b d)) :
    HasPerfectMatching G := by
  classical
  -- First, if either matching already avoids its extra edge, we are immediately done!
  obtain ⟨f₁, hf₁_inv, hf₁_adj⟩ := hpm₁
  obtain ⟨f₂, hf₂_inv, hf₂_adj⟩ := hpm₂
  by_cases h1G : ∀ v, G.Adj v (f₁ v)
  · exact ⟨f₁, hf₁_inv, h1G⟩
  by_cases h2G : ∀ v, G.Adj v (f₂ v)
  · exact ⟨f₂, hf₂_inv, h2G⟩
  have hf₁_ac : f₁ a = c ∧ f₁ c = a := by
    push Not at h1G
    obtain ⟨v, hv⟩ := h1G
    rcases hf₁_adj v with h | ⟨_, ⟨rfl, hfv⟩ | ⟨rfl, hfv⟩⟩
    · exact (hv h).elim
    · exact ⟨hfv, hfv ▸ hf₁_inv v⟩
    · exact ⟨hfv ▸ hf₁_inv v, hfv⟩
  have hf₂_bd : f₂ b = d ∧ f₂ d = b := by
    push Not at h2G
    obtain ⟨v, hv⟩ := h2G
    rcases hf₂_adj v with h | ⟨_, ⟨rfl, hfv⟩ | ⟨rfl, hfv⟩⟩
    · exact (hv h).elim
    · exact ⟨hfv, hfv ▸ hf₂_inv v⟩
    · exact ⟨hfv ▸ hf₂_inv v, hfv⟩
  have hnf₁ : ∀ v, f₁ v ≠ v := fun v h => (addEdge G a c).loopless.irrefl v (by simpa [h] using hf₁_adj v)
  have hnf₂ : ∀ v, f₂ v ≠ v := fun v h => (addEdge G b d).loopless.irrefl v (by simpa [h] using hf₂_adj v)
  have hf₁_G : ∀ v, v ≠ a → v ≠ c → G.Adj v (f₁ v) := by
    intro v hva hvc
    rcases hf₁_adj v with h | ⟨_, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩
    · exact h
    · exact (hva rfl).elim
    · exact (hvc rfl).elim
  have hf₂_G : ∀ v, v ≠ b → v ≠ d → G.Adj v (f₂ v) := by
    intro v hvb hvd
    rcases hf₂_adj v with h | ⟨_, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩
    · exact h
    · exact (hvb rfl).elim
    · exact (hvd rfl).elim
  -- Bijection φ := f₁ ∘ f₂ and its inverse ψ := f₂ ∘ f₁!
  let φ : V → V := f₁ ∘ f₂
  let ψ : V → V := f₂ ∘ f₁
  have hψφ : ∀ v, ψ (φ v) = v := fun v => by simp [φ, ψ, hf₁_inv, hf₂_inv]
  have hφψ : ∀ v, φ (ψ v) = v := fun v => by simp [φ, ψ, hf₁_inv, hf₂_inv]
  have hφ_inj : Function.Injective φ := Function.LeftInverse.injective hψφ
  have hφ_iter_inj : ∀ k, Function.Injective (φ^[k]) := fun k => hφ_inj.iterate k
  -- Orbit period m ≥ 1 of b under φ:
  have hper_ex : ∃ m : ℕ, 1 ≤ m ∧ φ^[m] b = b := by
    have hnot_inj : ¬ Function.Injective (fun k : ℕ => φ^[k] b) := fun hinj => by
      have := Finite.of_injective (fun k : ℕ => φ^[k] b) hinj
      exact not_finite ℕ
    unfold Function.Injective at hnot_inj
    push Not at hnot_inj
    obtain ⟨i, j, hij, hne⟩ := hnot_inj
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · refine ⟨j - i, by omega, hφ_iter_inj i ?_⟩
      rw [← Function.iterate_add_apply, Nat.add_sub_cancel' (le_of_lt hlt)]
      exact hij.symm
    · refine ⟨i - j, by omega, hφ_iter_inj j ?_⟩
      rw [← Function.iterate_add_apply, Nat.add_sub_cancel' (le_of_lt hgt)]
      exact hij
  let m : ℕ := Nat.find hper_ex
  have hm_spec : 1 ≤ m ∧ φ^[m] b = b := Nat.find_spec hper_ex
  have hm_pos : 1 ≤ m := hm_spec.1
  have hm_eq : φ^[m] b = b := hm_spec.2
  have hm_inj : ∀ i < m, ∀ j < m, φ^[i] b = φ^[j] b → i = j := by
    intro i hi j hj heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hper : φ^[j - i] b = b := hφ_iter_inj i (by
        rw [← Function.iterate_add_apply, Nat.add_sub_cancel' (le_of_lt hlt)]; exact heq.symm)
      exact Nat.find_min hper_ex (by omega : j - i < m) ⟨by omega, hper⟩
    · have hper : φ^[i - j] b = b := hφ_iter_inj j (by
        rw [← Function.iterate_add_apply, Nat.add_sub_cancel' (le_of_lt hgt)]; exact heq)
      exact Nat.find_min hper_ex (by omega : i - j < m) ⟨by omega, hper⟩
  -- Define the two halves of the cycle C: E_set = {φ^k b | k < m}, O_set = {f₂ (φ^k b) | k < m}!
  let E_set : Finset V := (Finset.range m).image (fun k => φ^[k] b)
  let O_set : Finset V := (Finset.range m).image (fun k => f₂ (φ^[k] b))
  let C : Finset V := E_set ∪ O_set
  -- Key identity: `f₂ (φ^[j] b) = ψ^[j] (f₂ b)` so `φ^[j] (f₂ (φ^[j] b)) = f₂ b`!
  have hconj : ∀ j x, φ^[j] (f₂ (φ^[j] x)) = f₂ x := by
    intro j
    induction j with
    | zero => intro x; rfl
    | succ j ih =>
      intro x
      rw [Function.iterate_succ_apply, Function.iterate_succ_apply']
      have hstep : φ (f₂ (φ (φ^[j] x))) = f₂ (φ^[j] x) := by
        dsimp only [φ, Function.comp_apply]
        rw [hf₂_inv, hf₁_inv]
      rw [hstep]
      exact ih x
  -- E_set and O_set are DISJOINT!
  have hEO_disj : Disjoint E_set O_set := by
    rw [Finset.disjoint_left]
    intro v hvE hvO
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hvE
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hvO
    have h1 := congrArg (φ^[j]) hj
    rw [hconj j b, ← Function.iterate_add_apply] at h1
    exact iterate_comp_ne_involution hf₁_inv hf₂_inv hnf₁ hnf₂ (j + i) b h1.symm
  -- C is closed under f₁ and f₂!
  have hf₂_C : ∀ v ∈ C, f₂ v ∈ C := by
    intro v hv
    rcases Finset.mem_union.mp hv with hvE | hvO
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hvE
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k, hk, rfl⟩)
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hvO
      rw [hf₂_inv]
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨k, hk, rfl⟩)
  have hf₁_O : ∀ k < m, f₁ (f₂ (φ^[k] b)) = φ^[(k + 1) % m] b := by
    intro k hk
    have hsucc : f₁ (f₂ (φ^[k] b)) = φ^[k + 1] b := (Function.iterate_succ_apply' φ k b).symm
    rw [hsucc]
    by_cases hkm : k + 1 < m
    · rw [Nat.mod_eq_of_lt hkm]
    · have hkeq : k + 1 = m := by omega
      rw [hkeq, Nat.mod_self, hm_eq]; rfl
  have hf₁_E : ∀ k < m, f₁ (φ^[k] b) = f₂ (φ^[(k + m - 1) % m] b) := by
    intro k hk
    have hk' : (k + m - 1) % m < m := Nat.mod_lt _ (by omega)
    have hmod : ((k + m - 1) % m + 1) % m = k := by
      have : ((k + m - 1) % m + 1) % m = (k + m) % m := by
        rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
        congr 1; omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hk]
    have h := hf₁_O ((k + m - 1) % m) hk'
    rw [hmod] at h
    have h2 := congrArg f₁ h
    rw [hf₁_inv] at h2
    exact h2.symm
  have hf₁_C : ∀ v ∈ C, f₁ v ∈ C := by
    intro v hv
    rcases Finset.mem_union.mp hv with hvE | hvO
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hvE
      have hk' := Finset.mem_range.mp hk
      rw [hf₁_E k hk']
      exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨(k + m - 1) % m, Finset.mem_range.mpr (Nat.mod_lt _ (by omega)), rfl⟩)
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hvO
      have hk' := Finset.mem_range.mp hk
      rw [hf₁_O k hk']
      exact Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨(k + 1) % m, Finset.mem_range.mpr (Nat.mod_lt _ (by omega)), rfl⟩)
  have hbC : b ∈ C := Finset.mem_union_left _ (Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩)
  have hdC : d ∈ C := by
    rw [← hf₂_bd.1]
    exact hf₂_C b hbC
  -- Subcase 2a: a ∉ C! Swap f₁ on C with f₂ outside C!
  by_cases haC : a ∈ C
  · -- Subcase 2b: a ∈ C (and c = f₁ a ∈ C). Exactly one of a, c lies in O_set and the other in E_set!
    have h_either : (∃ p : ℕ, 1 ≤ p ∧ p < m ∧ a = f₂ (φ^[p - 1] b) ∧ c = φ^[p] b) ∨
                    (∃ p : ℕ, 1 ≤ p ∧ p < m ∧ c = f₂ (φ^[p - 1] b) ∧ a = φ^[p] b) := by
      rcases Finset.mem_union.mp haC with haE | haO
      · right
        obtain ⟨p, hp, hap⟩ := Finset.mem_image.mp haE
        have hpm_lt : p < m := Finset.mem_range.mp hp
        have hp_pos : 1 ≤ p := by
          by_contra hp0
          have hpz : p = 0 := by omega
          rw [hpz, Function.iterate_zero_apply] at hap
          exact G.loopless.irrefl b (hap ▸ hab)
        have hcp : c = f₂ (φ^[p - 1] b) := by
          rw [← hf₁_ac.1, ← hap, hf₁_E p hpm_lt]
          have : (p + m - 1) % m = p - 1 := by
            have h1 : p + m - 1 = (p - 1) + m := by omega
            rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [this]
        exact ⟨p, hp_pos, hpm_lt, hcp, hap.symm⟩
      · left
        obtain ⟨k, hk, hak⟩ := Finset.mem_image.mp haO
        have hkm : k < m := Finset.mem_range.mp hk
        have hck : c = φ^[(k + 1) % m] b := by
          rw [← hf₁_ac.1, ← hak, hf₁_O k hkm]
        have hk1_lt : k + 1 < m := by
          by_contra hge
          have hkeq : k + 1 = m := by omega
          rw [hkeq, Nat.mod_self, Function.iterate_zero_apply] at hck
          exact G.loopless.irrefl b (by rw [hck] at hbc; exact hbc)
        rw [Nat.mod_eq_of_lt hk1_lt] at hck
        exact ⟨k + 1, by omega, hk1_lt, hak.symm, hck⟩
    -- Unified helper for the oriented pair `(x, y)` where `G.Adj b x`, `x = f₂ (φ^[p-1] b)`, `y = φ^[p] b`!
    have hbuild : ∀ (x y : V) (p : ℕ), 1 ≤ p → p < m →
        G.Adj b x → (x = a ∧ y = c ∨ x = c ∧ y = a) →
        x = f₂ (φ^[p - 1] b) → y = φ^[p] b → HasPerfectMatching G := by
      intro x y p hp1 hpm hbx hxy hx_eq hy_eq
      let P_even : Finset V := (Finset.Ico 1 p).image (fun k => φ^[k] b)
      let P_odd : Finset V := (Finset.range (p - 1)).image (fun k => f₂ (φ^[k] b))
      let P : Finset V := P_even ∪ P_odd
      have hxb : x ≠ b := (G.ne_of_adj hbx).symm
      have hbNotP : b ∉ P := by
        intro hbP
        rcases Finset.mem_union.mp hbP with hE | hO
        · obtain ⟨k, hk, hkb⟩ := Finset.mem_image.mp hE
          have hk1 := (Finset.mem_Ico.mp hk).1
          have hkp := (Finset.mem_Ico.mp hk).2
          have := hm_inj k (by omega) 0 (by omega) hkb
          omega
        · exact Finset.disjoint_left.mp hEO_disj
            (Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), rfl⟩)
            (Finset.mem_image.mpr (by
              obtain ⟨k, hk, hkb⟩ := Finset.mem_image.mp hO
              exact ⟨k, Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega), hkb⟩))
      have hxNotP : x ∉ P := by
        intro hxP
        rcases Finset.mem_union.mp hxP with hE | hO
        · obtain ⟨k, hk, hkx⟩ := Finset.mem_image.mp hE
          have hkp := (Finset.mem_Ico.mp hk).2
          exact Finset.disjoint_left.mp hEO_disj
            (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by omega), hkx⟩)
            (Finset.mem_image.mpr ⟨p - 1, Finset.mem_range.mpr (by omega), hx_eq.symm⟩)
        · obtain ⟨k, hk, hkx⟩ := Finset.mem_image.mp hO
          have hkp := Finset.mem_range.mp hk
          have h1 : φ^[k] b = φ^[p - 1] b := by
            have := congrArg f₂ (hkx.trans hx_eq)
            rwa [hf₂_inv, hf₂_inv] at this
          have := hm_inj k (by omega) (p - 1) (by omega) h1
          omega
      have hyNotP : y ∉ P := by
        intro hyP
        rcases Finset.mem_union.mp hyP with hE | hO
        · obtain ⟨k, hk, hky⟩ := Finset.mem_image.mp hE
          have hkp := (Finset.mem_Ico.mp hk).2
          have := hm_inj k (by omega) p hpm (hky.trans hy_eq)
          omega
        · obtain ⟨k, hk, hky⟩ := Finset.mem_image.mp hO
          have hkp := Finset.mem_range.mp hk
          exact Finset.disjoint_left.mp hEO_disj
            (Finset.mem_image.mpr ⟨p, Finset.mem_range.mpr hpm, hy_eq.symm⟩)
            (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr (by omega), hky⟩)
      have hd_in_P : d ∈ P := by
        have hxd : x ≠ d := fun h => hnbd (h ▸ hbx)
        have hp2 : 2 ≤ p := by
          by_contra hlt
          have hp1' : p = 1 := by omega
          rw [hp1'] at hx_eq
          exact hxd (hx_eq.trans hf₂_bd.1)
        exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), hf₂_bd.1⟩)
      -- P is closed under f₁!
      have hf₁_P : ∀ v ∈ P, f₁ v ∈ P := by
        intro v hv
        rcases Finset.mem_union.mp hv with hvE | hvO
        · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hvE
          have hk1 := (Finset.mem_Ico.mp hk).1
          have hkp := (Finset.mem_Ico.mp hk).2
          rw [hf₁_E k (by omega)]
          have hmod : (k + m - 1) % m = k - 1 := by
            have h1 : k + m - 1 = (k - 1) + m := by omega
            rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hmod]
          exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨k - 1, Finset.mem_range.mpr (by omega), rfl⟩)
        · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hvO
          have hkp := Finset.mem_range.mp hk
          rw [hf₁_O k (by omega), Nat.mod_eq_of_lt (by omega)]
          exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨k + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, rfl⟩)
      -- Outside P ∪ {b, x} is closed under f₂!
      have hf₂_out : ∀ v, v ≠ b → v ≠ x → v ∉ P → f₂ v ≠ b ∧ f₂ v ≠ x ∧ f₂ v ∉ P := by
        intro v hvb hvx hvP
        refine ⟨?_, ?_, ?_⟩
        · intro h
          have : v = d := by rw [← hf₂_inv v, h, hf₂_bd.1]
          exact hvP (this ▸ hd_in_P)
        · intro h
          have : v = φ^[p - 1] b := by
            have := congrArg f₂ (h.trans hx_eq)
            rwa [hf₂_inv, hf₂_inv] at this
          have hxd : x ≠ d := fun heq => hnbd (heq ▸ hbx)
          have hp2 : 2 ≤ p := by
            by_contra hlt
            have hp1' : p = 1 := by omega
            rw [hp1'] at hx_eq
            exact hxd (hx_eq.trans hf₂_bd.1)
          exact hvP (this ▸ Finset.mem_union_left _ (Finset.mem_image.mpr
            ⟨p - 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, rfl⟩))
        · intro hf2P
          rcases Finset.mem_union.mp hf2P with hE | hO
          · obtain ⟨k, hk, heq⟩ := Finset.mem_image.mp hE
            have hk1 := (Finset.mem_Ico.mp hk).1
            have hkp := (Finset.mem_Ico.mp hk).2
            have hv_eq : v = f₂ (φ^[k] b) := by rw [← hf₂_inv v, heq]
            by_cases hkl : k = p - 1
            · exact hvx (hv_eq.trans (hkl ▸ hx_eq.symm))
            · exact hvP (hv_eq ▸ Finset.mem_union_right _ (Finset.mem_image.mpr
                ⟨k, Finset.mem_range.mpr (by omega), rfl⟩))
          · obtain ⟨k, hk, heq⟩ := Finset.mem_image.mp hO
            have hkp := Finset.mem_range.mp hk
            have hv_eq : v = φ^[k] b := by
              have h2 := congrArg f₂ heq
              rw [hf₂_inv, hf₂_inv] at h2
              exact h2.symm
            by_cases hk0 : k = 0
            · exact hvb (hv_eq.trans (by rw [hk0]; rfl))
            · exact hvP (hv_eq ▸ Finset.mem_union_left _ (Finset.mem_image.mpr
                ⟨k, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, rfl⟩))
      -- Define the global perfect matching `f` of `G`!
      let f : V → V := fun v =>
        if v = b then x else if v = x then b else if v ∈ P then f₁ v else f₂ v
      refine ⟨f, fun v => ?_, fun v => ?_⟩
      · by_cases hvb : v = b
        · subst hvb; dsimp only [f]; simp [hxb]
        · by_cases hvx : v = x
          · subst hvx; dsimp only [f]; simp [hxb]
          · by_cases hvP : v ∈ P
            · have hf1P := hf₁_P v hvP
              have hf1b : f₁ v ≠ b := fun h => hbNotP (h ▸ hf1P)
              have hf1x : f₁ v ≠ x := fun h => hxNotP (h ▸ hf1P)
              dsimp only [f]
              simp only [hvb, hvx, hvP, hf1b, hf1x, hf1P, ↓reduceIte, hf₁_inv]
            · obtain ⟨h1, h2, h3⟩ := hf₂_out v hvb hvx hvP
              dsimp only [f]
              simp only [hvb, hvx, hvP, h1, h2, h3, ↓reduceIte, hf₂_inv]
      · by_cases hvb : v = b
        · subst hvb; dsimp only [f]; simp [hbx]
        · by_cases hvx : v = x
          · subst hvx; dsimp only [f]; simp [hxb, G.symm.symm _ _ hbx]
          · by_cases hvP : v ∈ P
            · dsimp only [f]; simp only [hvb, hvx, hvP, ↓reduceIte]
              have hva : v ≠ a := fun h => by
                rcases hxy with ⟨rfl, _⟩ | ⟨_, rfl⟩
                · exact hxNotP (h ▸ hvP)
                · exact hyNotP (h ▸ hvP)
              have hvc : v ≠ c := fun h => by
                rcases hxy with ⟨_, rfl⟩ | ⟨rfl, _⟩
                · exact hyNotP (h ▸ hvP)
                · exact hxNotP (h ▸ hvP)
              exact hf₁_G v hva hvc
            · dsimp only [f]; simp only [hvb, hvx, hvP, ↓reduceIte]
              have hvd : v ≠ d := fun h => hvP (h ▸ hd_in_P)
              exact hf₂_G v hvb hvd
    rcases h_either with ⟨p, hp1, hpm, ha_eq, hc_eq⟩ | ⟨p, hp1, hpm, hc_eq, ha_eq⟩
    · exact hbuild a c p hp1 hpm (G.symm.symm _ _ hab) (Or.inl ⟨rfl, rfl⟩) ha_eq hc_eq
    · exact hbuild c a p hp1 hpm hbc (Or.inr ⟨rfl, rfl⟩) hc_eq ha_eq
  · -- Subcase 2a: a ∉ C (so c ∉ C as well)!
    have hcC : c ∉ C := fun hc => haC (hf₁_ac.2 ▸ hf₁_C c hc)
    let f : V → V := fun v => if v ∈ C then f₁ v else f₂ v
    refine ⟨f, fun v => ?_, fun v => ?_⟩
    · by_cases hvC : v ∈ C
      · have h1 := hf₁_C v hvC
        dsimp only [f]; simp only [hvC, h1, ↓reduceIte, hf₁_inv]
      · have h2 : f₂ v ∉ C := fun h => hvC (hf₂_inv v ▸ hf₂_C (f₂ v) h)
        dsimp only [f]; simp only [hvC, h2, ↓reduceIte, hf₂_inv]
    · by_cases hvC : v ∈ C
      · dsimp only [f]; simp only [hvC, ↓reduceIte]
        exact hf₁_G v (fun h => haC (h ▸ hvC)) (fun h => hcC (h ▸ hvC))
      · dsimp only [f]; simp only [hvC, ↓reduceIte]
        exact hf₂_G v (fun h => hvC (h ▸ hbC)) (fun h => hvC (h ▸ hdC))

/-- Edge count of a finite simple graph (ordered adjacent pairs, bounded by `|V|²`). -/
private noncomputable def adjPairCard (G : SimpleGraph V) : ℕ :=
  open Classical in
  ((Finset.univ : Finset (V × V)).filter fun p => G.Adj p.1 p.2).card

omit [DecidableEq V] in
/-- Adding a non-edge `{x, y}` strictly increases `adjPairCard`. -/
private lemma adjPairCard_lt_addEdge (G : SimpleGraph V) {x y : V}
    (hxy : x ≠ y) (hnadj : ¬ G.Adj x y) :
    adjPairCard G < adjPairCard (addEdge G x y) := by
  classical
  unfold adjPairCard
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩)
  · intro p hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ p, Or.inl (Finset.mem_filter.mp hp).2⟩
  · intro heq
    have hmem : (x, y) ∈ (Finset.univ : Finset (V × V)).filter fun p => (addEdge G x y).Adj p.1 p.2 :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨hxy, Or.inl ⟨rfl, rfl⟩⟩⟩
    rw [← heq] at hmem
    exact hnadj (Finset.mem_filter.mp hmem).2

omit [Fintype V] in
/-- In any connected non-clique subset `R`, there exist `a, b, c ∈ R` with `G.Adj a b`,
    `G.Adj b c`, and `¬ G.Adj a c`. -/
private lemma exists_nonclique_triple {G : SimpleGraph V} {R : Finset V}
    (hconn : ∀ u ∈ R, ∀ v ∈ R, ReachOn G R u v)
    {p q : V} (hp : p ∈ R) (hq : q ∈ R) (hpq : p ≠ q) (hnpq : ¬ G.Adj p q) :
    ∃ a ∈ R, ∃ b ∈ R, ∃ c ∈ R, a ≠ c ∧ G.Adj a b ∧ G.Adj b c ∧ ¬ G.Adj a c := by
  classical
  have haux : ∀ (u v : V), ReachOn G R u v → u ∈ R → v ∈ R → u ≠ v → ¬ G.Adj u v →
      ∃ a ∈ R, ∃ b ∈ R, ∃ c ∈ R, a ≠ c ∧ G.Adj a b ∧ G.Adj b c ∧ ¬ G.Adj a c := by
    intro u v hreach
    induction hreach using Relation.ReflTransGen.head_induction_on with
    | refl => intro _ _ hne _; exact (hne rfl).elim
    | @head x y hxy hrest ih =>
      intro hxR hvR hxv hnxv
      by_cases hyv : y = v
      · subst hyv; exact (hnxv hxy.2.2).elim
      · by_cases hyadj : G.Adj y v
        · exact ⟨x, hxR, y, hxy.2.1, v, hvR, hxv, hxy.2.2, hyadj, hnxv⟩
        · exact ih hxy.2.1 hvR hyv hyadj
  exact haux p q (hconn p hp q hq) hp hq hpq hnpq

/-- **Tutte's 1-Factor (Perfect Matching) Theorem (1947)** (proved 100% from scratch):
    A finite simple graph `G` admits a perfect matching if and only if for every
    vertex subset `S : Finset V`, the number of odd-cardinality connected components
    of `G - S` is at most `S.card`. -/
theorem tutte_theorem (G : SimpleGraph V) :
    HasPerfectMatching G ↔ TutteCondition G := by
  classical
  refine ⟨tutte_necessary G, fun hT => ?_⟩
  -- Strong induction on the number of missing ordered edges `|V|² - adjPairCard G`!
  suffices ∀ k : ℕ, ∀ H : SimpleGraph V,
      (Fintype.card V * Fintype.card V - adjPairCard H = k) →
      TutteCondition H → HasPerfectMatching H from
    this (Fintype.card V * Fintype.card V - adjPairCard G) G rfl hT
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro H hgap hTH
    let U : Finset V := universalVerts H
    by_cases hclique : ∀ v ∈ Finset.univ \ U,
        ∀ a ∈ compOf H U v, ∀ b ∈ compOf H U v, a ≠ b → H.Adj a b
    · exact hasPerfectMatching_of_clique_components H hTH hclique
    · push Not at hclique
      obtain ⟨v₀, hv₀, p, hp, q, hq, hpq, hnpq⟩ := hclique
      let R : Finset V := compOf H U v₀
      have hRconn : ∀ x ∈ R, ∀ y ∈ R, ReachOn H R x y := by
        intro x hx y hy
        have hto : ∀ z ∈ R, ReachOn H R v₀ z := by
          intro z hz
          have hr : ReachOn H (Finset.univ \ U) v₀ z := (Finset.mem_filter.mp hz).2
          induction hr with
          | refl => exact .refl
          | @tail s t hrs hst ihR =>
            have hsR : s ∈ R := Finset.mem_filter.mpr ⟨hst.1, hrs⟩
            exact (ihR hsR).tail ⟨hsR,
              Finset.mem_filter.mpr ⟨hst.2.1, hrs.tail hst⟩, hst.2.2⟩
        exact (reachOn_symm (hto x hx)).trans (hto y hy)
      obtain ⟨a, haR, b, hbR, c, hcR, hac_ne, hab, hbc, hnac⟩ :=
        exists_nonclique_triple hRconn hp hq hpq hnpq
      have hbNotU : b ∉ U := (Finset.mem_sdiff.mp (compOf_subset v₀ hbR)).2
      have hex_d : ∃ d : V, d ≠ b ∧ ¬ H.Adj b d := by
        have hb' : ¬ ∀ w, w ≠ b → H.Adj b w := fun h => by
          apply hbNotU
          unfold U universalVerts
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ b, h⟩
        push Not at hb'
        exact hb'
      obtain ⟨d, hdb, hnbd⟩ := hex_d
      have hle_max : ∀ G' : SimpleGraph V, adjPairCard G' ≤ Fintype.card V * Fintype.card V := fun G' => by
        unfold adjPairCard
        calc ((Finset.univ : Finset (V × V)).filter fun p => G'.Adj p.1 p.2).card
            ≤ (Finset.univ : Finset (V × V)).card := Finset.card_filter_le _ _
          _ = Fintype.card V * Fintype.card V := by simp [Fintype.card_prod]
      have hle_H := hle_max H
      have hle_ac := hle_max (addEdge H a c)
      have hle_bd := hle_max (addEdge H b d)
      have hH_le_ac : H ≤ addEdge H a c := fun _ _ h => Or.inl h
      have hH_le_bd : H ≤ addEdge H b d := fun _ _ h => Or.inl h
      have hlt_ac : adjPairCard H < adjPairCard (addEdge H a c) :=
        adjPairCard_lt_addEdge H hac_ne hnac
      have hlt_bd : adjPairCard H < adjPairCard (addEdge H b d) :=
        adjPairCard_lt_addEdge H hdb.symm hnbd
      have hpm_ac : HasPerfectMatching (addEdge H a c) :=
        ih (Fintype.card V * Fintype.card V - adjPairCard (addEdge H a c))
          (by omega) (addEdge H a c) rfl (tutteCondition_mono hH_le_ac hTH)
      have hpm_bd : HasPerfectMatching (addEdge H b d) :=
        ih (Fintype.card V * Fintype.card V - adjPairCard (addEdge H b d))
          (by omega) (addEdge H b d) rfl (tutteCondition_mono hH_le_bd hTH)
      exact lovasz_orbit_surgery H hab hbc hnac hnbd hpm_ac hpm_bd

end TutteTheorem
