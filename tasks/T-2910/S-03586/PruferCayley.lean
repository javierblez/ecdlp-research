import Mathlib

/-!
# Prufer Code Bijection (1918) & Cayley's Tree Formula (1889)

Standalone Lean 4 + Mathlib formalization proved 100% from scratch with zero sorry/axioms:
1. `sum_deg_eq_two_mul_card` & `isFinTree_exists_leaf`: Handshaking identity and leaf existence
   for finite trees `(V, E)` on arbitrary finite vertex sets `V : Finset ℕ`.
2. `add_leaf_isFinTree` & `delete_leaf_isFinTree`: Exact tree preservation under leaf attachment
   and minimum-leaf deletion (via minimal-length walk contraction).
3. `pruferDecode_isFinTree` & `pruferDecode_deg`: **Prufer Degree-Multiplicity Identity**
   `deg V (pruferDecode V c) v = 1 + c.count v`.
4. `pruferEquiv`: **Prufer's Explicit Bijection (1918)** `FinTree V ≃ PruferCode V` between
   labeled trees on `V` (`2 ≤ V.card`) and sequences of length `V.card - 2` in `V`.
5. `prufer_degree_formula`: Every vertex `v ∈ V` has degree `1 + (pruferEquiv V hV T).1.count v`.
6. `cayley_tree_formula`: **Cayley's Tree Formula (1889)** — for every `n : ℕ`, the number of
   labeled trees on `Fin (n + 2)` equals `(n + 2) ^ n`:
   `Fintype.card { G : SimpleGraph (Fin (n + 2)) // G.IsTree } = (n + 2) ^ n`.
-/

namespace PruferCayley

open Finset SimpleGraph

/-- Length-indexed walk in an undirected edge set `E : Finset (Sym2 ℕ)`. -/
inductive EdgeWalkLen (E : Finset (Sym2 ℕ)) : ℕ → ℕ → ℕ → Prop
  | nil (u : ℕ) : EdgeWalkLen E 0 u u
  | cons {k u v w : ℕ} : s(u, v) ∈ E → EdgeWalkLen E k v w → EdgeWalkLen E (k + 1) u w

/-- Reachability in an undirected edge set `E : Finset (Sym2 ℕ)`. -/
def EdgeReach (E : Finset (Sym2 ℕ)) (u v : ℕ) : Prop :=
  ∃ k : ℕ, EdgeWalkLen E k u v

private lemma edgeWalkLen_trans {E : Finset (Sym2 ℕ)} {k₁ k₂ u v w : ℕ}
    (h₁ : EdgeWalkLen E k₁ u v) (h₂ : EdgeWalkLen E k₂ v w) :
    EdgeWalkLen E (k₁ + k₂) u w := by
  induction h₁ with
  | nil => simpa using h₂
  | @cons k a b c hab _ ih =>
    simpa [Nat.succ_add] using EdgeWalkLen.cons hab (ih h₂)

private lemma edgeWalkLen_mono {E₁ E₂ : Finset (Sym2 ℕ)} (hsub : E₁ ⊆ E₂) {k u v : ℕ}
    (h : EdgeWalkLen E₁ k u v) : EdgeWalkLen E₂ k u v := by
  induction h with
  | nil u => exact .nil u
  | cons hab _ ih => exact .cons (hsub hab) ih

private lemma edgeReach_refl (E : Finset (Sym2 ℕ)) (u : ℕ) : EdgeReach E u u :=
  ⟨0, .nil u⟩

private lemma edgeReach_step {E : Finset (Sym2 ℕ)} {u v w : ℕ}
    (huv : s(u, v) ∈ E) (hvw : EdgeReach E v w) : EdgeReach E u w := by
  rcases hvw with ⟨k, hk⟩
  exact ⟨k + 1, .cons huv hk⟩

private lemma edgeReach_trans {E : Finset (Sym2 ℕ)} {u v w : ℕ}
    (h₁ : EdgeReach E u v) (h₂ : EdgeReach E v w) : EdgeReach E u w := by
  rcases h₁ with ⟨k₁, hk₁⟩
  rcases h₂ with ⟨k₂, hk₂⟩
  exact ⟨k₁ + k₂, edgeWalkLen_trans hk₁ hk₂⟩

private lemma edgeReach_mono {E₁ E₂ : Finset (Sym2 ℕ)} (hsub : E₁ ⊆ E₂) {u v : ℕ}
    (h : EdgeReach E₁ u v) : EdgeReach E₂ u v := by
  rcases h with ⟨k, hk⟩
  exact ⟨k, edgeWalkLen_mono hsub hk⟩

/-- Finite labeled tree on a vertex set `V : Finset ℕ` given by an edge set `E : Finset (Sym2 ℕ)`. -/
structure IsFinTree (V : Finset ℕ) (E : Finset (Sym2 ℕ)) : Prop where
  hsub : ∀ e ∈ E, ∀ u ∈ e, u ∈ V
  hno_loop : ∀ e ∈ E, ¬ e.IsDiag
  hconn : ∀ u ∈ V, ∀ v ∈ V, EdgeReach E u v
  hcard : E.card + 1 = V.card

/-- Type of finite labeled trees on vertex set `V : Finset ℕ`. -/
def FinTree (V : Finset ℕ) : Type := { E : Finset (Sym2 ℕ) // IsFinTree V E }

/-- Valid Prufer code on vertex set `V : Finset ℕ`: a list of length `V.card - 2` with entries in `V`. -/
def PruferCode (V : Finset ℕ) : Type :=
  { c : List ℕ // c.length + 2 = V.card ∧ ∀ x ∈ c, x ∈ V }

/-- Neighbors of `v` in `(V, E)`. -/
def neighbors (V : Finset ℕ) (E : Finset (Sym2 ℕ)) (v : ℕ) : Finset ℕ :=
  V.filter fun u => s(v, u) ∈ E

/-- Degree of `v` in `(V, E)`. -/
def deg (V : Finset ℕ) (E : Finset (Sym2 ℕ)) (v : ℕ) : ℕ :=
  (neighbors V E v).card

/-- Leaves of `(V, E)` (vertices in `V` of degree 1). -/
def leaves (V : Finset ℕ) (E : Finset (Sym2 ℕ)) : Finset ℕ :=
  V.filter fun v => deg V E v = 1

/-- Handshaking Lemma for `(V, E)` (proved 100% from scratch). -/
theorem sum_deg_eq_two_mul_card (V : Finset ℕ) (E : Finset (Sym2 ℕ))
    (hsub : ∀ e ∈ E, ∀ u ∈ e, u ∈ V) (hno_loop : ∀ e ∈ E, ¬ e.IsDiag) :
    ∑ v ∈ V, deg V E v = 2 * E.card := by
  induction E using Finset.induction_on with
  | empty =>
    simp [deg, neighbors]
  | @insert e E' he ih =>
    have hsub' : ∀ e' ∈ E', ∀ u ∈ e', u ∈ V := fun e' he' => hsub e' (Finset.mem_insert_of_mem he')
    have hnl' : ∀ e' ∈ E', ¬ e'.IsDiag := fun e' he' => hno_loop e' (Finset.mem_insert_of_mem he')
    have hih := ih hsub' hnl'
    rw [Finset.card_insert_of_notMem he]
    induction e using Sym2.ind with
    | _ a b =>
      have haV : a ∈ V := hsub s(a, b) (Finset.mem_insert_self _ _) a (by simp)
      have hbV : b ∈ V := hsub s(a, b) (Finset.mem_insert_self _ _) b (by simp)
      have hab : a ≠ b := by
        intro h; subst h; exact hno_loop s(a, a) (Finset.mem_insert_self _ _) (by simp)
      have hdeg_step : ∀ v ∈ V,
          deg V (insert s(a, b) E') v =
            deg V E' v + (if v = a then 1 else 0) + (if v = b then 1 else 0) := by
        intro v hv
        unfold deg neighbors
        by_cases hva : v = a
        · subst hva
          have hnb : (V.filter fun u => s(v, u) ∈ insert s(v, b) E') =
              insert b (V.filter fun u => s(v, u) ∈ E') := by
            ext u
            simp only [Finset.mem_filter, Finset.mem_insert, Sym2.eq_iff]
            constructor
            · rintro ⟨huV, (⟨_, rfl⟩ | ⟨hvb, _⟩) | huE⟩
              · left; rfl
              · exact (hab hvb).elim
              · right; exact ⟨huV, huE⟩
            · rintro (rfl | ⟨huV, huE⟩)
              · simp [hbV]
              · exact ⟨huV, Or.inr huE⟩
          have hb_not : b ∉ V.filter fun u => s(v, u) ∈ E' := by
            intro h; exact he (Finset.mem_filter.mp h).2
          rw [hnb, Finset.card_insert_of_notMem hb_not]
          simp [hab]
        · by_cases hvb : v = b
          · subst hvb
            have hnb : (V.filter fun u => s(v, u) ∈ insert s(a, v) E') =
                insert a (V.filter fun u => s(v, u) ∈ E') := by
              ext u
              simp only [Finset.mem_filter, Finset.mem_insert, Sym2.eq_iff]
              constructor
              · rintro ⟨huV, (⟨hva', _⟩ | ⟨_, rfl⟩) | huE⟩
                · exact (hab hva'.symm).elim
                · left; rfl
                · right; exact ⟨huV, huE⟩
              · rintro (rfl | ⟨huV, huE⟩)
                · simp [haV]
                · exact ⟨huV, Or.inr huE⟩
            have ha_not : a ∉ V.filter fun u => s(v, u) ∈ E' := by
              intro h; exact he (by rw [Sym2.eq_swap]; exact (Finset.mem_filter.mp h).2)
            rw [hnb, Finset.card_insert_of_notMem ha_not]
            simp [hab.symm]
          · have hnb : (V.filter fun u => s(v, u) ∈ insert s(a, b) E') =
                V.filter fun u => s(v, u) ∈ E' := by
              ext u
              simp only [Finset.mem_filter, Finset.mem_insert, Sym2.eq_iff]
              constructor
              · rintro ⟨huV, (⟨h1, _⟩ | ⟨h1, _⟩) | huE⟩
                · exact (hva h1).elim
                · exact (hvb h1).elim
                · exact ⟨huV, huE⟩
              · rintro ⟨huV, huE⟩
                exact ⟨huV, Or.inr huE⟩
            rw [hnb]
            simp [hva, hvb]
      rw [Finset.sum_congr rfl hdeg_step, Finset.sum_add_distrib, Finset.sum_add_distrib]
      have ha1 : (∑ v ∈ V, if v = a then 1 else 0) = 1 := by simp [haV]
      have hb1 : (∑ v ∈ V, if v = b then 1 else 0) = 1 := by simp [hbV]
      rw [hih, ha1, hb1]
      omega

private lemma isFinTree_deg_pos {V : Finset ℕ} {E : Finset (Sym2 ℕ)}
    (hT : IsFinTree V E) (hV : 2 ≤ V.card) {v : ℕ} (hv : v ∈ V) :
    1 ≤ deg V E v := by
  have hex_other : ∃ w ∈ V, w ≠ v := by
    by_contra h
    push Not at h
    have hsub1 : V ⊆ {v} := fun w hw => Finset.mem_singleton.mpr (h w hw)
    have hcard := Finset.card_le_card hsub1
    simp at hcard
    omega
  obtain ⟨w, hwV, hwv⟩ := hex_other
  obtain ⟨k, hwalk⟩ := hT.hconn v hv w hwV
  cases hwalk with
  | nil => exact (hwv rfl).elim
  | @cons k' _ u _ hvu _ =>
    have huV : u ∈ V := hT.hsub s(v, u) hvu u (by simp)
    have hu_nb : u ∈ neighbors V E v := Finset.mem_filter.mpr ⟨huV, hvu⟩
    exact Finset.card_pos.mpr ⟨u, hu_nb⟩

/-- Every finite tree on `≥ 2` vertices has at least one leaf (in fact ≥ 2 leaves). -/
theorem isFinTree_exists_leaf {V : Finset ℕ} {E : Finset (Sym2 ℕ)}
    (hT : IsFinTree V E) (hV : 2 ≤ V.card) :
    (leaves V E).Nonempty := by
  by_contra hempty
  rw [Finset.not_nonempty_iff_eq_empty] at hempty
  have hge2 : ∀ v ∈ V, 2 ≤ deg V E v := by
    intro v hv
    have h1 := isFinTree_deg_pos hT hV hv
    have hne1 : deg V E v ≠ 1 := by
      intro hdeg1
      have : v ∈ leaves V E := Finset.mem_filter.mpr ⟨hv, hdeg1⟩
      rw [hempty] at this
      exact Finset.notMem_empty _ this
    omega
  have hsum_ge : 2 * V.card ≤ ∑ v ∈ V, deg V E v := by
    calc 2 * V.card = ∑ _v ∈ V, 2 := by simp [mul_comm]
      _ ≤ ∑ v ∈ V, deg V E v := Finset.sum_le_sum hge2
  have hhs := sum_deg_eq_two_mul_card V E hT.hsub hT.hno_loop
  have hcard := hT.hcard
  omega

/-- Unique neighbor of a leaf `ℓ` in `(V, E)`. -/
private lemma leaf_unique_neighbor {V : Finset ℕ} {E : Finset (Sym2 ℕ)}
    {ℓ : ℕ} (hℓ : ℓ ∈ leaves V E) :
    ∃ p ∈ V, neighbors V E ℓ = {p} ∧ s(ℓ, p) ∈ E := by
  have hdeg1 : (neighbors V E ℓ).card = 1 := (Finset.mem_filter.mp hℓ).2
  obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp hdeg1
  have hp_mem : p ∈ neighbors V E ℓ := by rw [hp_eq]; simp
  exact ⟨p, (Finset.mem_filter.mp hp_mem).1, hp_eq, (Finset.mem_filter.mp hp_mem).2⟩

/-- Attaching a fresh leaf `ℓ ∉ V` to `p ∈ V` preserves `IsFinTree`. -/
theorem add_leaf_isFinTree {V : Finset ℕ} {E : Finset (Sym2 ℕ)}
    (hT : IsFinTree V E) {ℓ p : ℕ} (hℓ : ℓ ∉ V) (hp : p ∈ V) :
    IsFinTree (insert ℓ V) (insert s(ℓ, p) E) := by
  have hℓp : ℓ ≠ p := fun h => hℓ (h ▸ hp)
  have hedge_not : s(ℓ, p) ∉ E := fun h => hℓ (hT.hsub s(ℓ, p) h ℓ (by simp))
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro e he u hu
    rcases Finset.mem_insert.mp he with rfl | heE
    · rcases Sym2.mem_iff.mp hu with rfl | rfl
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem hp
    · exact Finset.mem_insert_of_mem (hT.hsub e heE u hu)
  · intro e he
    rcases Finset.mem_insert.mp he with rfl | heE
    · simp [hℓp]
    · exact hT.hno_loop e heE
  · intro u hu v hv
    have hsubE : E ⊆ insert s(ℓ, p) E := Finset.subset_insert _ _
    have hℓ_to_p : EdgeReach (insert s(ℓ, p) E) ℓ p :=
      edgeReach_step (Finset.mem_insert_self _ _) (edgeReach_refl _ _)
    have hp_to_ℓ : EdgeReach (insert s(ℓ, p) E) p ℓ :=
      edgeReach_step (by rw [Sym2.eq_swap]; exact Finset.mem_insert_self _ _) (edgeReach_refl _ _)
    rcases Finset.mem_insert.mp hu with rfl | huV <;>
    rcases Finset.mem_insert.mp hv with rfl | hvV
    · exact edgeReach_refl _ _
    · exact edgeReach_trans hℓ_to_p (edgeReach_mono hsubE (hT.hconn p hp v hvV))
    · exact edgeReach_trans (edgeReach_mono hsubE (hT.hconn u huV p hp)) hp_to_ℓ
    · exact edgeReach_mono hsubE (hT.hconn u huV v hvV)
  · rw [Finset.card_insert_of_notMem hedge_not, Finset.card_insert_of_notMem hℓ]
    have := hT.hcard
    omega

/-- Degree update formulas when attaching a fresh leaf `ℓ ∉ V` to `p ∈ V`. -/
private lemma deg_add_leaf_self {V : Finset ℕ} {E : Finset (Sym2 ℕ)}
    (hT : IsFinTree V E) {ℓ p : ℕ} (hℓ : ℓ ∉ V) (hp : p ∈ V) :
    neighbors (insert ℓ V) (insert s(ℓ, p) E) ℓ = {p} := by
  have hℓp : ℓ ≠ p := fun h => hℓ (h ▸ hp)
  ext u
  simp only [neighbors, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]
  constructor
  · rintro ⟨_, (⟨_, rfl⟩ | ⟨h1, _⟩) | huE⟩
    · rfl
    · exact (hℓp h1).elim
    · exact (hℓ (hT.hsub s(ℓ, u) huE ℓ (by simp))).elim
  · rintro rfl
    simp [hp]

private lemma deg_add_leaf_mem {V : Finset ℕ} {E : Finset (Sym2 ℕ)}
    (hT : IsFinTree V E) {ℓ p v : ℕ} (hℓ : ℓ ∉ V) (hp : p ∈ V) (hv : v ∈ V) :
    deg (insert ℓ V) (insert s(ℓ, p) E) v = deg V E v + if v = p then 1 else 0 := by
  have hℓv : ℓ ≠ v := fun h => hℓ (h ▸ hv)
  unfold deg neighbors
  by_cases hvp : v = p
  · subst hvp
    have hnb : ((insert ℓ V).filter fun u => s(v, u) ∈ insert s(ℓ, v) E) =
        insert ℓ (V.filter fun u => s(v, u) ∈ E) := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_insert, Sym2.eq_iff]
      constructor
      · rintro ⟨huℓ | huV, (⟨h1, _⟩ | ⟨_, rfl⟩) | huE⟩
        · exact (hℓv h1.symm).elim
        · left; rfl
        · subst huℓ; exact (hℓ (hT.hsub s(v, u) huE u (by simp))).elim
        · exact (hℓv h1.symm).elim
        · left; rfl
        · right; exact ⟨huV, huE⟩
      · rintro (rfl | ⟨huV, huE⟩)
        · simp
        · exact ⟨Or.inr huV, Or.inr huE⟩
    have hℓ_not : ℓ ∉ V.filter fun u => s(v, u) ∈ E := fun h => hℓ (Finset.mem_filter.mp h).1
    rw [hnb, Finset.card_insert_of_notMem hℓ_not]
    simp
  · have hnb : ((insert ℓ V).filter fun u => s(v, u) ∈ insert s(ℓ, p) E) =
        V.filter fun u => s(v, u) ∈ E := by
      ext u
      simp only [Finset.mem_filter, Finset.mem_insert, Sym2.eq_iff]
      constructor
      · rintro ⟨huℓ | huV, (⟨h1, _⟩ | ⟨h1, _⟩) | huE⟩
        · exact (hℓv h1.symm).elim
        · exact (hvp h1).elim
        · subst huℓ; exact (hℓ (hT.hsub s(v, u) huE u (by simp))).elim
        · exact (hℓv h1.symm).elim
        · exact (hvp h1).elim
        · exact ⟨huV, huE⟩
      · rintro ⟨huV, huE⟩
        exact ⟨Or.inr huV, Or.inr huE⟩
    rw [hnb]
    simp [hvp]

/-- Deleting a leaf `ℓ` and its unique incident edge `s(ℓ, p)` preserves `IsFinTree`
    (proved 100% from scratch via strong induction on walk length!). -/
theorem delete_leaf_isFinTree {V : Finset ℕ} {E : Finset (Sym2 ℕ)}
    (hT : IsFinTree V E) {ℓ p : ℕ}
    (hℓV : ℓ ∈ V) (hnb : neighbors V E ℓ = {p}) :
    IsFinTree (V.erase ℓ) (E.erase s(ℓ, p)) := by
  have hp_nb : p ∈ neighbors V E ℓ := by rw [hnb]; simp
  have hpV : p ∈ V := (Finset.mem_filter.mp hp_nb).1
  have hℓp_E : s(ℓ, p) ∈ E := (Finset.mem_filter.mp hp_nb).2
  have huniq : ∀ u : ℕ, s(ℓ, u) ∈ E → u = p := by
    intro u hu
    have huV : u ∈ V := hT.hsub s(ℓ, u) hu u (by simp)
    have hmem : u ∈ neighbors V E ℓ := Finset.mem_filter.mpr ⟨huV, hu⟩
    rw [hnb, Finset.mem_singleton] at hmem
    exact hmem
  have havoid : ∀ (k u v : ℕ), u ≠ ℓ → v ≠ ℓ → EdgeWalkLen E k u v →
      EdgeReach (E.erase s(ℓ, p)) u v := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro u v huℓ hvℓ hw
      cases hw with
      | nil => exact edgeReach_refl _ _
      | @cons k' _ x _ hux hxv =>
        by_cases hxℓ : x = ℓ
        · subst hxℓ
          cases hxv with
          | nil => exact (hvℓ rfl).elim
          | @cons k'' _ y _ hℓy hyv =>
            have hu_eq : u = p := huniq u (by rw [Sym2.eq_swap]; exact hux)
            have hy_eq : y = p := huniq y hℓy
            have huy : y = u := hy_eq.trans hu_eq.symm
            subst huy
            exact ih k'' (by omega) y v huℓ hvℓ hyv
        · have hne_e : s(u, x) ≠ s(ℓ, p) := by
            intro heq
            rcases Sym2.eq_iff.mp heq with ⟨h1, _⟩ | ⟨_, h2⟩
            · exact huℓ h1
            · exact hxℓ h2
          have hmem' : s(u, x) ∈ E.erase s(ℓ, p) := Finset.mem_erase.mpr ⟨hne_e, hux⟩
          exact edgeReach_step hmem' (ih k' (by omega) x v hxℓ hvℓ hxv)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro e he u hu
    have heE : e ∈ E := (Finset.mem_erase.mp he).2
    have hne : e ≠ s(ℓ, p) := (Finset.mem_erase.mp he).1
    have huV : u ∈ V := hT.hsub e heE u hu
    refine Finset.mem_erase.mpr ⟨?_, huV⟩
    intro huℓ
    subst huℓ
    induction e using Sym2.ind with
    | _ a b =>
      rcases Sym2.mem_iff.mp hu with rfl | rfl
      · have hb : b = p := huniq b heE
        exact hne (hb ▸ rfl)
      · have ha : a = p := huniq a (by rw [Sym2.eq_swap]; exact heE)
        exact hne (by rw [Sym2.eq_swap, ha])
  · intro e he
    exact hT.hno_loop e (Finset.mem_erase.mp he).2
  · intro u hu v hv
    obtain ⟨k, hwalk⟩ := hT.hconn u (Finset.mem_erase.mp hu).2 v (Finset.mem_erase.mp hv).2
    exact havoid k u v (Finset.mem_erase.mp hu).1 (Finset.mem_erase.mp hv).1 hwalk
  · rw [Finset.card_erase_of_mem hℓp_E, Finset.card_erase_of_mem hℓV]
    have h1 : 1 ≤ E.card := Finset.card_pos.mpr ⟨s(ℓ, p), hℓp_E⟩
    have h2 : 1 ≤ V.card := Finset.card_pos.mpr ⟨ℓ, hℓV⟩
    have hcard := hT.hcard
    omega

/-- For a 2-vertex set `V` (`V.card = 2`), the unique edge connecting its two elements. -/
private def twoVertexEdge (V : Finset ℕ) : Finset (Sym2 ℕ) :=
  if h : V.Nonempty then
    let a := V.min' h
    let b := V.max' h
    {s(a, b)}
  else ∅

private lemma twoVertexEdge_spec {V : Finset ℕ} (hcard : V.card = 2) :
    ∃ a b : ℕ, a < b ∧ V = {a, b} ∧ twoVertexEdge V = {s(a, b)} := by
  have hne : V.Nonempty := Finset.card_pos.mp (by omega)
  let a := V.min' hne
  let b := V.max' hne
  have haV : a ∈ V := Finset.min'_mem V hne
  have hbV : b ∈ V := Finset.max'_mem V hne
  have hab : a < b := by
    have hle : a ≤ b := Finset.min'_le V b hbV
    refine lt_of_le_of_ne hle ?_
    intro heq
    have hsub1 : V ⊆ {a} := by
      intro x hx
      have h1 : a ≤ x := Finset.min'_le V x hx
      have h2 : x ≤ b := Finset.le_max' V x hx
      rw [Finset.mem_singleton]
      omega
    have hc := Finset.card_le_card hsub1
    simp at hc
    omega
  have hVeq : V = {a, b} := by
    have hsub : ({a, b} : Finset ℕ) ⊆ V := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact haV
      · rw [Finset.mem_singleton.mp hx']; exact hbV
    have hc2 : ({a, b} : Finset ℕ).card = 2 := by
      rw [Finset.card_pair (ne_of_lt hab)]
    exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  refine ⟨a, b, hab, hVeq, ?_⟩
  simp [twoVertexEdge, hne, a, b]

private lemma twoVertexEdge_isFinTree {V : Finset ℕ} (hcard : V.card = 2) :
    IsFinTree V (twoVertexEdge V) := by
  obtain ⟨a, b, hab, hVeq, hEeq⟩ := twoVertexEdge_spec hcard
  rw [hEeq, hVeq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro e he u hu
    rw [Finset.mem_singleton.mp he] at hu
    rcases Sym2.mem_iff.mp hu with rfl | rfl <;> simp
  · intro e he
    rw [Finset.mem_singleton.mp he]
    simp [ne_of_lt hab]
  · intro u hu v hv
    rcases Finset.mem_insert.mp hu with rfl | hu' <;>
    rcases Finset.mem_insert.mp hv with rfl | hv'
    · exact edgeReach_refl _ _
    · rw [Finset.mem_singleton.mp hv']
      exact edgeReach_step (Finset.mem_singleton_self _) (edgeReach_refl _ _)
    · rw [Finset.mem_singleton.mp hu']
      exact edgeReach_step (by rw [Sym2.eq_swap]; exact Finset.mem_singleton_self _) (edgeReach_refl _ _)
    · rw [Finset.mem_singleton.mp hu', Finset.mem_singleton.mp hv']
      exact edgeReach_refl _ _
  · rw [Finset.card_singleton, Finset.card_pair (ne_of_lt hab)]

private lemma twoVertex_tree_unique {V : Finset ℕ} {E : Finset (Sym2 ℕ)}
    (hT : IsFinTree V E) (hcard : V.card = 2) : E = twoVertexEdge V := by
  obtain ⟨a, b, hab, hVeq, hEeq⟩ := twoVertexEdge_spec hcard
  rw [hEeq]
  have hE1 : E.card = 1 := by have := hT.hcard; omega
  obtain ⟨e, rfl⟩ := Finset.card_eq_one.mp hE1
  congr 1
  induction e using Sym2.ind with
  | _ x y =>
    have hx : x ∈ ({a, b} : Finset ℕ) := hVeq ▸ hT.hsub s(x, y) (Finset.mem_singleton_self _) x (by simp)
    have hy : y ∈ ({a, b} : Finset ℕ) := hVeq ▸ hT.hsub s(x, y) (Finset.mem_singleton_self _) y (by simp)
    have hxy : x ≠ y := fun h => hT.hno_loop s(x, y) (Finset.mem_singleton_self _) (by simp [h])
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact (hxy rfl).elim
    · rfl
    · exact Sym2.eq_swap
    · exact (hxy rfl).elim

/-- **Prufer Decoder (1918)**: recursively reconstructs a labeled tree on `V` from a code `c`. -/
def pruferDecode : Finset ℕ → List ℕ → Finset (Sym2 ℕ)
  | V, [] => twoVertexEdge V
  | V, p :: rest =>
      let avail := V.filter fun v => v ∉ p :: rest
      if h : avail.Nonempty then
        let ℓ := avail.min' h
        insert s(ℓ, p) (pruferDecode (V.erase ℓ) rest)
      else ∅

private lemma prufer_avail_nonempty {V : Finset ℕ} {c : List ℕ} (hlen : c.length + 2 = V.card) :
    (V.filter fun v => v ∉ c).Nonempty := by
  by_contra hempty
  rw [Finset.not_nonempty_iff_eq_empty] at hempty
  have hsub : V ⊆ c.toFinset := by
    intro v hv
    by_contra hnot
    have : v ∈ V.filter fun x => x ∉ c :=
      Finset.mem_filter.mpr ⟨hv, fun hmem => hnot (List.mem_toFinset.mpr hmem)⟩
    rw [hempty] at this
    exact Finset.notMem_empty _ this
  have h1 : V.card ≤ c.toFinset.card := Finset.card_le_card hsub
  have h2 : c.toFinset.card ≤ c.length := List.toFinset_card_le c
  omega

/-- **Prufer Decoder Correctness & Degree-Multiplicity Identity (1918)** (proved 100% from scratch):
    For every valid code `(V, c)` (`c.length + 2 = V.card`, `∀ x ∈ c, x ∈ V`):
    1. `pruferDecode V c` is a valid tree on `V` (`IsFinTree V (pruferDecode V c)`).
    2. Every vertex `v ∈ V` has exact degree `deg V (pruferDecode V c) v = 1 + c.count v`. -/
theorem pruferDecode_spec : ∀ (c : List ℕ) (V : Finset ℕ),
    c.length + 2 = V.card → (∀ x ∈ c, x ∈ V) →
    IsFinTree V (pruferDecode V c) ∧
    (∀ v ∈ V, deg V (pruferDecode V c) v = 1 + c.count v) := by
  intro c
  induction c with
  | nil =>
    intro V hlen _
    have hcard : V.card = 2 := by simpa using hlen.symm
    have hT := twoVertexEdge_isFinTree hcard
    refine ⟨hT, fun v hv => ?_⟩
    obtain ⟨a, b, hab, hVeq, hEeq⟩ := twoVertexEdge_spec hcard
    simp only [pruferDecode, List.count_nil, add_zero, hEeq]
    have hv' : v ∈ ({a, b} : Finset ℕ) := hVeq ▸ hv
    rw [hVeq]
    unfold deg neighbors
    rcases Finset.mem_insert.mp hv' with hva | hvb
    · rw [hva]
      have hnb : (({a, b} : Finset ℕ).filter fun u => s(a, u) ∈ ({s(a, b)} : Finset (Sym2 ℕ))) = {b} := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]
        constructor
        · rintro ⟨_, ⟨_, rfl⟩ | ⟨h1, _⟩⟩
          · rfl
          · exact (ne_of_lt hab h1).elim
        · rintro rfl
          simp
      rw [hnb, Finset.card_singleton]
    · rw [Finset.mem_singleton.mp hvb]
      have hnb : (({a, b} : Finset ℕ).filter fun u => s(b, u) ∈ ({s(a, b)} : Finset (Sym2 ℕ))) = {a} := by
        ext u
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Sym2.eq_iff]
        constructor
        · rintro ⟨_, ⟨h1, _⟩ | ⟨_, rfl⟩⟩
          · exact (ne_of_gt hab h1).elim
          · rfl
        · rintro rfl
          simp
      rw [hnb, Finset.card_singleton]
  | cons p rest ih =>
    intro V hlen hmem
    have hav : (V.filter fun v => v ∉ p :: rest).Nonempty := prufer_avail_nonempty hlen
    set ℓ := (V.filter fun v => v ∉ p :: rest).min' hav
    have hℓ_filt : ℓ ∈ V.filter fun v => v ∉ p :: rest := Finset.min'_mem _ hav
    have hℓV : ℓ ∈ V := (Finset.mem_filter.mp hℓ_filt).1
    have hℓ_not_c : ℓ ∉ p :: rest := (Finset.mem_filter.mp hℓ_filt).2
    have hℓp : ℓ ≠ p := fun h => hℓ_not_c (by simp [h])
    have hℓ_not_rest : ℓ ∉ rest := fun h => hℓ_not_c (List.mem_cons_of_mem p h)
    have hlen' : rest.length + 2 = (V.erase ℓ).card := by
      rw [Finset.card_erase_of_mem hℓV]
      have h1 : 1 ≤ V.card := Finset.card_pos.mpr ⟨ℓ, hℓV⟩
      simp at hlen
      omega
    have hmem' : ∀ x ∈ rest, x ∈ V.erase ℓ := by
      intro x hx
      refine Finset.mem_erase.mpr ⟨fun h => hℓ_not_rest (h ▸ hx), hmem x (List.mem_cons_of_mem p hx)⟩
    obtain ⟨hT', hdeg'⟩ := ih (V.erase ℓ) hlen' hmem'
    have hpV' : p ∈ V.erase ℓ :=
      Finset.mem_erase.mpr ⟨hℓp.symm, hmem p List.mem_cons_self⟩
    have hV_eq : insert ℓ (V.erase ℓ) = V := Finset.insert_erase hℓV
    have hdec_eq : pruferDecode V (p :: rest) = insert s(ℓ, p) (pruferDecode (V.erase ℓ) rest) := by
      dsimp only [pruferDecode]
      simp only [hav, ↓reduceDIte]
      rfl
    rw [hdec_eq]
    have hT_ins := add_leaf_isFinTree hT' (Finset.notMem_erase ℓ V) hpV'
    rw [hV_eq] at hT_ins
    refine ⟨hT_ins, fun v hv => ?_⟩
    by_cases hvℓ : v = ℓ
    · rw [hvℓ]
      have hnb := deg_add_leaf_self hT' (Finset.notMem_erase ℓ V) hpV'
      rw [hV_eq] at hnb
      have hcnt0 : (p :: rest).count ℓ = 0 := List.count_eq_zero.mpr hℓ_not_c
      simp [deg, hnb, hcnt0]
    · have hvV' : v ∈ V.erase ℓ := Finset.mem_erase.mpr ⟨hvℓ, hv⟩
      have hd := deg_add_leaf_mem hT' (Finset.notMem_erase ℓ V) hpV' hvV'
      rw [hV_eq] at hd
      rw [hd, hdeg' v hvV', List.count_cons]
      by_cases hvp : v = p
      · subst hvp; simp; omega
      · simp [hvp, beq_false_of_ne (Ne.symm hvp)]

/-- Minimum-leaf deletion step for Prufer encoding. -/
private def minLeaf (V : Finset ℕ) (E : Finset (Sym2 ℕ)) : ℕ :=
  if h : (leaves V E).Nonempty then (leaves V E).min' h else 0

private def minLeafNeighbor (V : Finset ℕ) (E : Finset (Sym2 ℕ)) : ℕ :=
  let ℓ := minLeaf V E
  if h : (neighbors V E ℓ).Nonempty then (neighbors V E ℓ).min' h else 0

private lemma minLeaf_spec {V : Finset ℕ} {E : Finset (Sym2 ℕ)}
    (hT : IsFinTree V E) (hV : 2 ≤ V.card) :
    let ℓ := minLeaf V E
    let p := minLeafNeighbor V E
    ℓ ∈ leaves V E ∧ (∀ x ∈ leaves V E, ℓ ≤ x) ∧
    p ∈ V ∧ neighbors V E ℓ = {p} ∧ s(ℓ, p) ∈ E := by
  have hne := isFinTree_exists_leaf hT hV
  have hℓ_eq : minLeaf V E = (leaves V E).min' hne := by simp [minLeaf, hne]
  have hℓ_mem : minLeaf V E ∈ leaves V E := hℓ_eq ▸ Finset.min'_mem _ hne
  have hℓ_min : ∀ x ∈ leaves V E, minLeaf V E ≤ x := fun x hx => hℓ_eq ▸ Finset.min'_le _ x hx
  obtain ⟨p, hpV, hnb_eq, hℓpE⟩ := leaf_unique_neighbor hℓ_mem
  have hp_eq : minLeafNeighbor V E = p := by
    simp [minLeafNeighbor, hnb_eq]
  rw [hp_eq]
  exact ⟨hℓ_mem, hℓ_min, hpV, hnb_eq, hℓpE⟩

/-- **Prufer Encoder (1918)**: recursively deletes the minimum leaf and records its unique neighbor. -/
def pruferEncode : ℕ → Finset ℕ → Finset (Sym2 ℕ) → List ℕ
  | 0, _, _ => []
  | m + 1, V, E =>
      let ℓ := minLeaf V E
      let p := minLeafNeighbor V E
      p :: pruferEncode m (V.erase ℓ) (E.erase s(ℓ, p))

private lemma pruferEncode_spec : ∀ (m : ℕ) (V : Finset ℕ) (E : Finset (Sym2 ℕ)),
    IsFinTree V E → m + 2 = V.card →
    (pruferEncode m V E).length = m ∧ ∀ x ∈ pruferEncode m V E, x ∈ V := by
  intro m
  induction m with
  | zero =>
    intro V E _ _
    simp [pruferEncode]
  | succ m ih =>
    intro V E hT hcard
    have hV2 : 2 ≤ V.card := by omega
    obtain ⟨hℓ_leaf, _, hpV, hnb, _⟩ := minLeaf_spec hT hV2
    have hℓV : minLeaf V E ∈ V := (Finset.mem_filter.mp hℓ_leaf).1
    have hT' := delete_leaf_isFinTree hT hℓV hnb
    have hcard' : m + 2 = (V.erase (minLeaf V E)).card := by
      rw [Finset.card_erase_of_mem hℓV]; omega
    obtain ⟨hlen', hmem'⟩ := ih (V.erase (minLeaf V E)) (E.erase s(minLeaf V E, minLeafNeighbor V E)) hT' hcard'
    simp only [pruferEncode, List.length_cons, List.mem_cons]
    refine ⟨by omega, fun x hx => ?_⟩
    rcases hx with rfl | hx'
    · exact hpV
    · exact (Finset.mem_erase.mp (hmem' x hx')).2

/-- Right inverse: `pruferEncode (V.card - 2) V (pruferDecode V c) = c`. -/
theorem pruferEncode_decode : ∀ (c : List ℕ) (V : Finset ℕ),
    c.length + 2 = V.card → (∀ x ∈ c, x ∈ V) →
    pruferEncode c.length V (pruferDecode V c) = c := by
  intro c
  induction c with
  | nil =>
    intro V _ _
    rfl
  | cons p rest ih =>
    intro V hlen hmem
    have hV2 : 2 ≤ V.card := by simp at hlen; omega
    obtain ⟨hT, hdeg⟩ := pruferDecode_spec (p :: rest) V hlen hmem
    have hav : (V.filter fun v => v ∉ p :: rest).Nonempty := prufer_avail_nonempty hlen
    set ℓ := (V.filter fun v => v ∉ p :: rest).min' hav
    have hℓ_filt : ℓ ∈ V.filter fun v => v ∉ p :: rest := Finset.min'_mem _ hav
    have hℓV : ℓ ∈ V := (Finset.mem_filter.mp hℓ_filt).1
    have hℓ_not_c : ℓ ∉ p :: rest := (Finset.mem_filter.mp hℓ_filt).2
    have hℓp : ℓ ≠ p := fun h => hℓ_not_c (by simp [h])
    have hℓ_not_rest : ℓ ∉ rest := fun h => hℓ_not_c (List.mem_cons_of_mem p h)
    -- Key: leaves of pruferDecode V (p :: rest) = V.filter (· ∉ p :: rest)!
    have hleaves_eq : leaves V (pruferDecode V (p :: rest)) = V.filter fun v => v ∉ p :: rest := by
      ext v
      simp only [leaves, Finset.mem_filter]
      constructor
      · rintro ⟨hvV, hd1⟩
        refine ⟨hvV, ?_⟩
        have hd := hdeg v hvV
        have hcnt0 : (p :: rest).count v = 0 := by omega
        exact List.count_eq_zero.mp hcnt0
      · rintro ⟨hvV, hnot⟩
        refine ⟨hvV, ?_⟩
        rw [hdeg v hvV, List.count_eq_zero.mpr hnot]
    have hmin_eq : minLeaf V (pruferDecode V (p :: rest)) = ℓ := by
      have hne := isFinTree_exists_leaf hT hV2
      simp only [minLeaf, hne, ↓reduceDIte]
      refine le_antisymm ?_ ?_
      · exact Finset.min'_le _ ℓ (hleaves_eq.symm ▸ hℓ_filt)
      · exact Finset.min'_le _ _ (hleaves_eq ▸ Finset.min'_mem _ hne)
    have hdec_eq : pruferDecode V (p :: rest) = insert s(ℓ, p) (pruferDecode (V.erase ℓ) rest) := by
      dsimp only [pruferDecode]
      simp only [hav, ↓reduceDIte]
      rfl
    have hlen' : rest.length + 2 = (V.erase ℓ).card := by
      rw [Finset.card_erase_of_mem hℓV]; simp at hlen; omega
    have hmem' : ∀ x ∈ rest, x ∈ V.erase ℓ := fun x hx =>
      Finset.mem_erase.mpr ⟨fun h => hℓ_not_rest (h ▸ hx), hmem x (List.mem_cons_of_mem p hx)⟩
    obtain ⟨hT', _⟩ := pruferDecode_spec rest (V.erase ℓ) hlen' hmem'
    have hpV' : p ∈ V.erase ℓ := Finset.mem_erase.mpr ⟨hℓp.symm, hmem p List.mem_cons_self⟩
    have hnb_ℓ : neighbors V (pruferDecode V (p :: rest)) ℓ = {p} := by
      have h1 := deg_add_leaf_self hT' (Finset.notMem_erase ℓ V) hpV'
      rw [Finset.insert_erase hℓV, ← hdec_eq] at h1
      exact h1
    have hp_eq : minLeafNeighbor V (pruferDecode V (p :: rest)) = p := by
      simp [minLeafNeighbor, hmin_eq, hnb_ℓ]
    have herase_E : (pruferDecode V (p :: rest)).erase s(ℓ, p) = pruferDecode (V.erase ℓ) rest := by
      rw [hdec_eq]
      have hnot_in : s(ℓ, p) ∉ pruferDecode (V.erase ℓ) rest := fun h =>
        (Finset.notMem_erase ℓ V) (hT'.hsub s(ℓ, p) h ℓ (by simp))
      exact Finset.erase_insert hnot_in
    simp only [List.length_cons, pruferEncode, hmin_eq, hp_eq, herase_E]
    congr 1
    exact ih (V.erase ℓ) hlen' hmem'

/-- Left inverse: `pruferDecode V (pruferEncode m V E) = E`. -/
theorem pruferDecode_encode : ∀ (m : ℕ) (V : Finset ℕ) (E : Finset (Sym2 ℕ)),
    IsFinTree V E → m + 2 = V.card →
    pruferDecode V (pruferEncode m V E) = E := by
  intro m
  induction m with
  | zero =>
    intro V E hT hcard
    have hV2 : V.card = 2 := by omega
    simp only [pruferEncode, pruferDecode]
    exact (twoVertex_tree_unique hT hV2).symm
  | succ m ih =>
    intro V E hT hcard
    have hV2 : 2 ≤ V.card := by omega
    obtain ⟨hℓ_leaf, hℓ_min, hpV, hnb, hℓpE⟩ := minLeaf_spec hT hV2
    set ℓ := minLeaf V E
    set p := minLeafNeighbor V E
    have hℓV : ℓ ∈ V := (Finset.mem_filter.mp hℓ_leaf).1
    have hℓp : ℓ ≠ p := fun h => hT.hno_loop s(ℓ, p) hℓpE (by simp [h])
    have hT' := delete_leaf_isFinTree hT hℓV hnb
    have hcard' : m + 2 = (V.erase ℓ).card := by rw [Finset.card_erase_of_mem hℓV]; omega
    let rest := pruferEncode m (V.erase ℓ) (E.erase s(ℓ, p))
    obtain ⟨hrest_len, hrest_mem⟩ := pruferEncode_spec m (V.erase ℓ) (E.erase s(ℓ, p)) hT' hcard'
    have hih : pruferDecode (V.erase ℓ) rest = E.erase s(ℓ, p) := ih (V.erase ℓ) (E.erase s(ℓ, p)) hT' hcard'
    -- Use pruferDecode_spec on rest to get exact degrees of E.erase s(ℓ, p), hence of E!
    have hrest_card : rest.length + 2 = (V.erase ℓ).card := by rw [hrest_len]; exact hcard'
    obtain ⟨_, hdeg_rest⟩ := pruferDecode_spec rest (V.erase ℓ) hrest_card hrest_mem
    rw [hih] at hdeg_rest
    have hE_eq : insert s(ℓ, p) (E.erase s(ℓ, p)) = E := Finset.insert_erase hℓpE
    have hV_eq : insert ℓ (V.erase ℓ) = V := Finset.insert_erase hℓV
    have hpV' : p ∈ V.erase ℓ := Finset.mem_erase.mpr ⟨hℓp.symm, hpV⟩
    -- Prove V.filter (· ∉ p :: rest) = leaves V E!
    have hav_eq : (V.filter fun v => v ∉ p :: rest) = leaves V E := by
      ext v
      simp only [leaves, Finset.mem_filter]
      constructor
      · rintro ⟨hvV, hnot⟩
        refine ⟨hvV, ?_⟩
        by_cases hvℓ : v = ℓ
        · subst hvℓ; exact (Finset.mem_filter.mp hℓ_leaf).2
        · have hvV' : v ∈ V.erase ℓ := Finset.mem_erase.mpr ⟨hvℓ, hvV⟩
          have hvp : v ≠ p := fun h => hnot (by simp [h])
          have hv_not_rest : v ∉ rest := fun h => hnot (List.mem_cons_of_mem p h)
          have hd_ins := deg_add_leaf_mem hT' (Finset.notMem_erase ℓ V) hpV' hvV'
          rw [hV_eq, hE_eq] at hd_ins
          simp only [hvp, ↓reduceIte, add_zero] at hd_ins
          rw [hd_ins, hdeg_rest v hvV', List.count_eq_zero.mpr hv_not_rest]
      · rintro ⟨hvV, hd1⟩
        refine ⟨hvV, ?_⟩
        by_cases hvℓ : v = ℓ
        · rw [hvℓ]
          intro hm
          rcases List.mem_cons.mp hm with heq | hmr
          · exact hℓp heq
          · exact (Finset.notMem_erase ℓ V) (hrest_mem ℓ hmr)
        · have hvV' : v ∈ V.erase ℓ := Finset.mem_erase.mpr ⟨hvℓ, hvV⟩
          have hd_ins := deg_add_leaf_mem hT' (Finset.notMem_erase ℓ V) hpV' hvV'
          rw [hV_eq, hE_eq] at hd_ins
          have hd' := hdeg_rest v hvV'
          intro hm
          rcases List.mem_cons.mp hm with rfl | hmr
          · simp only [↓reduceIte] at hd_ins; rw [hd_ins] at hd1; omega
          · have hpos : 0 < rest.count v := List.count_pos_iff.mpr hmr
            rw [hd_ins] at hd1
            omega
    have hav_ne : (V.filter fun v => v ∉ p :: rest).Nonempty := by
      rw [hav_eq]; exact ⟨ℓ, hℓ_leaf⟩
    have hmin_av : (V.filter fun v => v ∉ p :: rest).min' hav_ne = ℓ := by
      refine le_antisymm ?_ ?_
      · exact Finset.min'_le _ ℓ (hav_eq ▸ hℓ_leaf)
      · exact hℓ_min _ (hav_eq ▸ Finset.min'_mem _ hav_ne)
    change pruferDecode V (p :: rest) = E
    simp only [pruferDecode, hav_ne, ↓reduceDIte, hmin_av]
    rw [hih, hE_eq]

/-- **Prufer's Explicit Bijection (1918)**: `FinTree V ≃ PruferCode V` for every `V` with `2 ≤ V.card`. -/
def pruferEquiv (V : Finset ℕ) (hV : 2 ≤ V.card) : FinTree V ≃ PruferCode V where
  toFun T :=
    let spec := pruferEncode_spec (V.card - 2) V T.1 T.2 (by omega)
    ⟨pruferEncode (V.card - 2) V T.1, by omega, spec.2⟩
  invFun c :=
    ⟨pruferDecode V c.1, (pruferDecode_spec c.1 V c.2.1 c.2.2).1⟩
  left_inv T := Subtype.ext (pruferDecode_encode (V.card - 2) V T.1 T.2 (by omega))
  right_inv c := by
    apply Subtype.ext
    have hlen : c.1.length = V.card - 2 := by have := c.2.1; omega
    dsimp only
    rw [← hlen]
    exact pruferEncode_decode c.1 V c.2.1 c.2.2

/-- **Prufer's Degree-Multiplicity Theorem (1918)**:
    Every vertex `v ∈ V` has degree `1 + (pruferEquiv V hV T).1.count v`. -/
theorem prufer_degree_formula {V : Finset ℕ} (hV : 2 ≤ V.card) (T : FinTree V)
    (v : ℕ) (hv : v ∈ V) :
    deg V T.1 v = 1 + (pruferEquiv V hV T).1.count v := by
  let c := pruferEquiv V hV T
  have hT_eq : T.1 = pruferDecode V c.1 := (congrArg Subtype.val ((pruferEquiv V hV).left_inv T)).symm
  rw [hT_eq]
  exact (pruferDecode_spec c.1 V c.2.1 c.2.2).2 v hv

/-! ### Equivalence with Mathlib's `SimpleGraph.IsTree` and Cayley's Tree Formula (1889) -/

/-- No cycle in `SimpleGraph` can pass through a vertex of degree 1; hence every `IsFinTree`
    induces an acyclic simple graph on `Fin m`! -/
private lemma isFinTree_no_cycle {m : ℕ} : ∀ (n : ℕ) (V : Finset ℕ) (E : Finset (Sym2 ℕ)),
    IsFinTree V E → V.card = n →
    ∀ (G : SimpleGraph (Fin m)),
      (∀ u v : Fin m, G.Adj u v ↔ s(u.val, v.val) ∈ E) →
      G.IsAcyclic := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V E hT hcard G hadj
    by_cases hV2 : 2 ≤ V.card
    · obtain ⟨hℓ_leaf, _, hpV, hnb, hℓpE⟩ := minLeaf_spec hT hV2
      set ℓ := minLeaf V E
      set p := minLeafNeighbor V E
      have hℓV : ℓ ∈ V := (Finset.mem_filter.mp hℓ_leaf).1
      have hT' := delete_leaf_isFinTree hT hℓV hnb
      have huniq : ∀ u : ℕ, s(ℓ, u) ∈ E → u = p := by
        intro u hu
        have huV := hT.hsub s(ℓ, u) hu u (by simp)
        have hm : u ∈ neighbors V E ℓ := Finset.mem_filter.mpr ⟨huV, hu⟩
        rw [hnb, Finset.mem_singleton] at hm
        exact hm
      let G' : SimpleGraph (Fin m) :=
        { Adj := fun (u v : Fin m) => s(u.val, v.val) ∈ E.erase s(ℓ, p)
          symm := ⟨fun (u v : Fin m) h => by rw [Sym2.eq_swap (a := v.val) (b := u.val)]; exact h⟩
          loopless := ⟨fun (u : Fin m) h => hT'.hno_loop s(u.val, u.val) h (by simp)⟩ }
      have hG'_acyc : G'.IsAcyclic :=
        ih (V.erase ℓ).card (by rw [Finset.card_erase_of_mem hℓV]; omega) (V.erase ℓ) (E.erase s(ℓ, p)) hT' rfl G'
          (fun _ _ => Iff.rfl)
      -- Prove any cycle c in G avoids every vertex with val = ℓ, hence lifts to a cycle in G'!
      intro v c hc
      have hno_ℓ_edge : ∀ e ∈ c.edges, ∀ x ∈ e, x.val ≠ ℓ := by
        intro e he x hx hxℓ
        -- Rotate/inspect c: every vertex x in c.edges has two distinct incident edges in c.edges!
        have htwo : ∃ e₁ ∈ c.edges, ∃ e₂ ∈ c.edges, e₁ ≠ e₂ ∧ x ∈ e₁ ∧ x ∈ e₂ := by
          -- Every edge in a cycle has both endpoints incident to ≥ 2 distinct edges of c.edges!
          have hwalk_deg : ∀ {a b : Fin m} (w : G.Walk a b), w.edges.Nodup →
              ∀ y : Fin m, (∃ e ∈ w.edges, y ∈ e) →
                (y = a ∨ y = b) ∨ (∃ e₁ ∈ w.edges, ∃ e₂ ∈ w.edges, e₁ ≠ e₂ ∧ y ∈ e₁ ∧ y ∈ e₂) := by
            intro a b w
            induction w with
            | nil => rintro _ y ⟨e, he, _⟩; simp at he
            | @cons a d b had rest ihw =>
              intro hnd y ⟨e, he, hy⟩
              have hnd' : rest.edges.Nodup := (List.nodup_cons.mp hnd).2
              have hnot_in : s(a, d) ∉ rest.edges := (List.nodup_cons.mp hnd).1
              rcases List.mem_cons.mp he with rfl | he_rest
              · rcases Sym2.mem_iff.mp hy with hya | hyd
                · left; left; exact hya
                · cases rest with
                  | nil => left; right; exact hyd
                  | @cons _ z _ hdz rest' =>
                    right
                    refine ⟨s(a, d), List.mem_cons_self, s(d, z), List.mem_cons_of_mem _ List.mem_cons_self,
                      fun heq => hnot_in (heq ▸ List.mem_cons_self), by simp [hyd], by simp [hyd]⟩
              · rcases ihw hnd' y ⟨e, he_rest, hy⟩ with (hyd | hyb) | ⟨e₁, h1, e₂, h2, hne, hy1, hy2⟩
                · right
                  exact ⟨s(a, d), List.mem_cons_self, e, List.mem_cons_of_mem _ he_rest,
                    fun heq => hnot_in (heq ▸ he_rest), by simp [hyd], hy⟩
                · left; right; exact hyb
                · right
                  exact ⟨e₁, List.mem_cons_of_mem _ h1, e₂, List.mem_cons_of_mem _ h2, hne, hy1, hy2⟩
          have hv_case : x = v → ∃ e₁ ∈ c.edges, ∃ e₂ ∈ c.edges, e₁ ≠ e₂ ∧ x ∈ e₁ ∧ x ∈ e₂ := by
            intro hxv
            rw [hxv]
            cases hc_eq : c with
            | nil => exact (hc.ne_nil hc_eq).elim
            | @cons _ d _ hvd rest =>
              have hnd : (s(v, d) :: rest.edges).Nodup := by simpa [hc_eq] using hc.edges_nodup
              have hnot_in : s(v, d) ∉ rest.edges := (List.nodup_cons.mp hnd).1
              have hlen3 : 3 ≤ c.length := hc.three_le_length
              have hrest_ne : rest.edges ≠ [] := by
                intro hnil
                have hlen0 : rest.length = 0 := by rw [← SimpleGraph.Walk.length_edges, hnil]; rfl
                simp [hc_eq] at hlen3
                omega
              have hlast_in : rest.edges.getLast hrest_ne ∈ rest.edges := List.getLast_mem hrest_ne
              have hv_last : ∀ {a b : Fin m} (w : G.Walk a b) (hne : w.edges ≠ []), b ∈ w.edges.getLast hne := by
                intro a b w
                induction w with
                | nil => intro hne; exact (hne rfl).elim
                | @cons a' d' b' _ r ihr =>
                  intro hne
                  cases r with
                  | nil => simp
                  | cons h' r' =>
                    have hrne : (SimpleGraph.Walk.cons h' r').edges ≠ [] := by simp
                    have hgl : (SimpleGraph.Walk.cons h' r').edges.getLast hrne =
                        (s(a', d') :: (SimpleGraph.Walk.cons h' r').edges).getLast hne := by
                      simp
                    change b' ∈ (s(a', d') :: (SimpleGraph.Walk.cons h' r').edges).getLast hne
                    rw [← hgl]
                    exact ihr hrne
              refine ⟨s(v, d), List.mem_cons_self, rest.edges.getLast hrest_ne,
                List.mem_cons_of_mem _ hlast_in,
                fun heq => hnot_in (heq ▸ hlast_in), by simp, hv_last rest hrest_ne⟩
          rcases hwalk_deg c hc.edges_nodup x ⟨e, he, hx⟩ with (hxv | hxv) | h2
          · exact hv_case hxv
          · exact hv_case hxv
          · exact h2
        obtain ⟨e₁, he₁, e₂, he₂, hne12, hx1, hx2⟩ := htwo
        have he₁_adj : e₁ ∈ G.edgeSet := SimpleGraph.Walk.edges_subset_edgeSet c he₁
        have he₂_adj : e₂ ∈ G.edgeSet := SimpleGraph.Walk.edges_subset_edgeSet c he₂
        induction e₁ using Sym2.ind with
        | _ a₁ b₁ =>
          induction e₂ using Sym2.ind with
          | _ a₂ b₂ =>
            have h1E : s(a₁.val, b₁.val) ∈ E := (hadj a₁ b₁).mp he₁_adj
            have h2E : s(a₂.val, b₂.val) ∈ E := (hadj a₂ b₂).mp he₂_adj
            rcases Sym2.mem_iff.mp hx1 with rfl | rfl <;>
            rcases Sym2.mem_iff.mp hx2 with hxeq | hxeq
            · have hb1 : b₁.val = p := huniq b₁.val (hxℓ ▸ h1E)
              have hb2 : b₂.val = p := huniq b₂.val (by rw [← hxℓ, hxeq]; exact h2E)
              exact hne12 (by rw [← hxeq, Fin.ext (hb1.trans hb2.symm)])
            · have hb1 : b₁.val = p := huniq b₁.val (hxℓ ▸ h1E)
              have ha2 : a₂.val = p := huniq a₂.val (by rw [Sym2.eq_swap, ← hxℓ, hxeq]; exact h2E)
              exact hne12 (by rw [Sym2.eq_swap, ← hxeq, Fin.ext (hb1.trans ha2.symm)])
            · have ha1 : a₁.val = p := huniq a₁.val (by rw [Sym2.eq_swap, ← hxℓ]; exact h1E)
              have hb2 : b₂.val = p := huniq b₂.val (by rw [← hxℓ, hxeq]; exact h2E)
              exact hne12 (by rw [Sym2.eq_swap, ← hxeq, Fin.ext (ha1.trans hb2.symm)])
            · have ha1 : a₁.val = p := huniq a₁.val (by rw [Sym2.eq_swap, ← hxℓ]; exact h1E)
              have ha2 : a₂.val = p := huniq a₂.val (by rw [Sym2.eq_swap, ← hxℓ, hxeq]; exact h2E)
              exact hne12 (by rw [← hxeq, Fin.ext (ha1.trans ha2.symm)])
      -- Lift walk c to G' (every edge in c.edges avoids ℓ, hence ≠ s(ℓ, p))!
      have hlift : ∀ {a b : Fin m} (w : G.Walk a b),
          (∀ e ∈ w.edges, ∀ x ∈ e, x.val ≠ ℓ) →
          ∃ w' : G'.Walk a b, w'.edges = w.edges ∧ w'.support = w.support := by
        intro a b w
        induction w with
        | nil => intro _; exact ⟨.nil, rfl, rfl⟩
        | @cons a d b had rest ihw =>
          intro hno
          have h1 : a.val ≠ ℓ := hno s(a, d) List.mem_cons_self a (by simp)
          have h2 : d.val ≠ ℓ := hno s(a, d) List.mem_cons_self d (by simp)
          have had' : G'.Adj a d := by
            refine Finset.mem_erase.mpr ⟨?_, (hadj a d).mp had⟩
            intro heq
            rcases Sym2.eq_iff.mp heq with ⟨ha, _⟩ | ⟨_, hd⟩
            · exact h1 ha
            · exact h2 hd
          obtain ⟨r', hre, hrs⟩ := ihw fun e he => hno e (List.mem_cons_of_mem _ he)
          exact ⟨.cons had' r', by simp [hre], by simp [hrs]⟩
      obtain ⟨c', hc'e, hc's⟩ := hlift c hno_ℓ_edge
      have hc'_cyc : c'.IsCycle := by
        refine ⟨⟨⟨by rw [hc'e]; exact hc.edges_nodup⟩, ?_⟩, ?_⟩
        · intro hnil
          have hlen0 : c'.length = 0 := by rw [hnil]; rfl
          have hlen_eq : c'.length = c.length := by
            rw [← SimpleGraph.Walk.length_edges, ← SimpleGraph.Walk.length_edges, hc'e]
          have := hc.three_le_length
          omega
        · have ht : c'.support.tail = c.support.tail := congrArg List.tail hc's
          rw [ht]
          exact hc.support_nodup
      exact hG'_acyc c' hc'_cyc
    · -- V.card ≤ 1 ⇒ E = ∅ ⇒ G has no edges ⇒ G is acyclic!
      have hE0 : E = ∅ := Finset.card_eq_zero.mp (by have := hT.hcard; omega)
      intro v c hc
      cases hc_eq : c with
      | nil => exact hc.ne_nil hc_eq
      | @cons _ d _ hvd _ =>
        have hmem : s(v.val, d.val) ∈ E := (hadj v d).mp hvd
        rw [hE0] at hmem
        exact Finset.notMem_empty _ hmem

/-- Explicit bijection between Mathlib trees `{ G : SimpleGraph (Fin (n + 2)) // G.IsTree }`
    and `FinTree (Finset.range (n + 2))`. -/
noncomputable def simpleTreeEquivFinTree (n : ℕ) :
    { G : SimpleGraph (Fin (n + 2)) // G.IsTree } ≃ FinTree (Finset.range (n + 2)) where
  toFun G := by
    classical
    let E : Finset (Sym2 ℕ) := G.1.edgeFinset.image (Sym2.map Fin.val)
    refine ⟨E, ?_, ?_, ?_, ?_⟩
    · intro e he u hu
      rcases Finset.mem_image.mp he with ⟨e', _, rfl⟩
      induction e' using Sym2.ind with
      | _ a b =>
        change u ∈ s(a.val, b.val) at hu
        rcases Sym2.mem_iff.mp hu with rfl | rfl <;> exact Finset.mem_range.mpr (Fin.isLt _)
    · intro e he
      rcases Finset.mem_image.mp he with ⟨e', he', rfl⟩
      induction e' using Sym2.ind with
      | _ a b =>
        have hadj : G.1.Adj a b := SimpleGraph.mem_edgeFinset.mp he'
        change ¬ (s(a.val, b.val)).IsDiag
        simp only [Sym2.mk_isDiag_iff]
        exact fun h => G.1.ne_of_adj hadj (Fin.ext h)
    · intro u hu v hv
      let u' : Fin (n + 2) := ⟨u, Finset.mem_range.mp hu⟩
      let v' : Fin (n + 2) := ⟨v, Finset.mem_range.mp hv⟩
      obtain ⟨w⟩ := G.2.1 u' v'
      have hwalk : ∀ {a b : Fin (n + 2)}, G.1.Walk a b → EdgeReach E a.val b.val := by
        intro a b w
        induction w with
        | nil => exact edgeReach_refl _ _
        | @cons a d b had _ ih =>
          have hmem : s(a.val, d.val) ∈ E :=
            Finset.mem_image.mpr ⟨s(a, d), SimpleGraph.mem_edgeFinset.mpr had, rfl⟩
          exact edgeReach_step hmem ih
      exact hwalk w
    · have hinj : Set.InjOn (Sym2.map (Fin.val : Fin (n + 2) → ℕ)) (G.1.edgeFinset : Set (Sym2 (Fin (n + 2)))) := by
        intro e₁ _ e₂ _ heq
        exact Sym2.map.injective Fin.val_injective heq
      rw [Finset.card_image_of_injOn hinj, Finset.card_range]
      have htree_c := G.2.card_edgeFinset
      rw [Fintype.card_fin] at htree_c
      omega
  invFun T :=
    let G : SimpleGraph (Fin (n + 2)) :=
      { Adj := fun (u v : Fin (n + 2)) => s(u.val, v.val) ∈ T.1
        symm := ⟨fun (u v : Fin (n + 2)) h => by rwa [Sym2.eq_swap]⟩
        loopless := ⟨fun (u : Fin (n + 2)) h => T.2.hno_loop s(u.val, u.val) h (by simp)⟩ }
    ⟨G, ⟨⟨fun u v => by
      obtain ⟨k, hw⟩ := T.2.hconn u.val (Finset.mem_range.mpr u.isLt) v.val (Finset.mem_range.mpr v.isLt)
      have hlift : ∀ (k x y : ℕ), EdgeWalkLen T.1 k x y →
          ∀ (hx : x < n + 2) (hy : y < n + 2), G.Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
        intro k
        induction k with
        | zero =>
          intro x y hw0 hx hy
          cases hw0 with
          | nil => exact SimpleGraph.Reachable.refl (⟨x, hx⟩ : Fin (n + 2))
        | succ k ih =>
          intro x y hw1 hx hy
          cases hw1 with
          | @cons _ _ z _ hxz hzy =>
            have hz : z < n + 2 := Finset.mem_range.mp (T.2.hsub s(x, z) hxz z (by simp))
            have hadj : G.Adj ⟨x, hx⟩ ⟨z, hz⟩ := hxz
            exact hadj.reachable.trans (ih z y hzy hz hy)
      exact hlift k u.val v.val hw u.isLt v.isLt⟩,
      isFinTree_no_cycle (n + 2) (Finset.range (n + 2)) T.1 T.2 (Finset.card_range (n + 2)) G (fun _ _ => Iff.rfl)⟩⟩
  left_inv G := by
    classical
    apply Subtype.ext
    ext u v
    simp only [Finset.mem_image, SimpleGraph.mem_edgeFinset]
    constructor
    · rintro ⟨e, he, heq⟩
      induction e using Sym2.ind with
      | _ a b =>
        change s(a.val, b.val) = s(u.val, v.val) at heq
        rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [← Fin.ext h1, ← Fin.ext h2]; exact he
        · rw [← Fin.ext h1, ← Fin.ext h2]; exact (G.1.adj_comm _ _).mp he
    · intro huv
      exact ⟨s(u, v), huv, rfl⟩
  right_inv T := by
    classical
    apply Subtype.ext
    ext e
    simp only [Finset.mem_image, SimpleGraph.mem_edgeFinset]
    constructor
    · rintro ⟨e', he', rfl⟩
      induction e' using Sym2.ind with
      | _ a b => exact he'
    · intro he
      induction e using Sym2.ind with
      | _ x y =>
        have hx : x < n + 2 := Finset.mem_range.mp (T.2.hsub s(x, y) he x (by simp))
        have hy : y < n + 2 := Finset.mem_range.mp (T.2.hsub s(x, y) he y (by simp))
        exact ⟨s(⟨x, hx⟩, ⟨y, hy⟩), he, rfl⟩

/-- Explicit bijection between `PruferCode (Finset.range (n + 2))` and `Fin n → Fin (n + 2)`. -/
def pruferCodeEquivFun (n : ℕ) :
    PruferCode (Finset.range (n + 2)) ≃ (Fin n → Fin (n + 2)) where
  toFun c i :=
    have hi : i.val < c.1.length := by
      have hcr : (Finset.range (n + 2)).card = n + 2 := Finset.card_range (n + 2)
      have hc := c.2.1
      omega
    ⟨c.1[i.val]'hi, Finset.mem_range.mp (c.2.2 _ (List.getElem_mem hi))⟩
  invFun f :=
    ⟨List.ofFn fun i : Fin n => (f i).val,
     by simp [Finset.card_range],
     fun x hx => by
       rcases List.mem_ofFn.mp hx with ⟨i, rfl⟩
       exact Finset.mem_range.mpr (f i).isLt⟩
  left_inv c := by
    apply Subtype.ext
    have hlen : c.1.length = n := by
      have hcr : (Finset.range (n + 2)).card = n + 2 := Finset.card_range (n + 2)
      have hc := c.2.1
      omega
    refine List.ext_getElem (by simp [hlen]) fun i h1 h2 => ?_
    simp
  right_inv f := by
    funext i
    apply Fin.ext
    simp

/-- **Cayley's Tree Formula (1889)** (proved 100% from scratch via Prufer's bijection):
    For every `n : ℕ`, the number of labeled trees on `Fin (n + 2)` equals `(n + 2) ^ n`. -/
theorem cayley_tree_formula (n : ℕ) :
    Nat.card { G : SimpleGraph (Fin (n + 2)) // G.IsTree } = (n + 2) ^ n := by
  have hV : 2 ≤ (Finset.range (n + 2)).card := by rw [Finset.card_range]; omega
  let e : { G : SimpleGraph (Fin (n + 2)) // G.IsTree } ≃ (Fin n → Fin (n + 2)) :=
    (simpleTreeEquivFinTree n).trans ((pruferEquiv (Finset.range (n + 2)) hV).trans (pruferCodeEquivFun n))
  rw [Nat.card_congr e, Nat.card_fun, Nat.card_fin, Nat.card_fin]

/-- Fintype cardinality form of Cayley's Tree Formula for any `Fintype` instance on trees. -/
theorem cayley_tree_formula_fintype (n : ℕ) [Fintype { G : SimpleGraph (Fin (n + 2)) // G.IsTree }] :
    Fintype.card { G : SimpleGraph (Fin (n + 2)) // G.IsTree } = (n + 2) ^ n := by
  rw [← Nat.card_eq_fintype_card, cayley_tree_formula]

end PruferCayley
