import Mathlib

/-!
# The Lasker–Noether Primary Decomposition Theorem (1905 / 1921) & Prime Avoidance

A 100%-from-scratch Lean 4 + Mathlib formalization of the complete Noetherian primary decomposition
theory for arbitrary commutative rings (without using Mathlib's primary decomposition API):

1. **Noetherian Equivalence** (`acc_iff_maxCondition`): Equivalence between the ascending chain
   condition (ACC) and the maximal-element condition on nonempty families of ideals.
2. **Radical & Colon Ideal Calculus** (`radIdeal`, `colonIdeal`, `radIdeal_inf`,
   `isPrime_radIdeal_of_isPrimary`, `isPrimary_of_radIdeal_maximal`,
   `isPrimary_inf_of_same_radIdeal`, `radIdeal_colonIdeal_of_isPrimary`): Complete algebraic
   infrastructure built from first principles.
3. **Prime Avoidance Lemma** (`prime_avoidance`): If an ideal `I` is contained in a finite union of
   prime ideals `⋃_{i ∈ s} P_i`, then `I ≤ P_i` for some `i ∈ s`.
4. **Noetherian Irreducible Decomposition & Irreducible-Implies-Primary**
   (`exists_irreducible_decomp_noetherian`, `isPrimary_of_isIrreducible_noetherian`): Every ideal
   in a Noetherian commutative ring is a finite intersection of irreducible ideals, and every
   irreducible ideal is primary via ACC stabilization of `(I : b^n)`.
5. **Lasker–Noether Existence Theorem (1905/1921)** (`exists_minimal_primary_decomp`): Every ideal
   in a commutative Noetherian ring admits a minimal (irredundant, distinct-radical) primary
   decomposition `I = Qs.inf id`.
6. **First Uniqueness Theorem (Noether 1921)** (`first_uniqueness_associated_primes`,
   `associated_primes_unique`): The set of associated primes `{√Q | Q ∈ Qs}` equals
   `{P prime | ∃ x, P = √(I : x)}` and is independent of the chosen minimal primary decomposition.
7. **Second Uniqueness Theorem (Noether 1921)** (`second_uniqueness_isolated_component`,
   `isolated_primary_component_unique`): Every isolated primary component `Q` (whose radical `P` is
   a minimal prime over `I`) equals the saturation `satIdeal I P = {a | ∃ s ∉ P, s * a ∈ I}` and is
   uniquely determined by `I` and `P`.
-/

namespace LaskerNoetherPrimary

variable {R : Type*} [CommRing R]

/-! ## Section 1: Noetherian Conditions, Prime, Primary, & Irreducible Ideals -/

/-- Maximal-element condition on nonempty sets of ideals (from scratch). -/
def HasMaxCondition (R : Type*) [CommRing R] : Prop :=
  ∀ S : Set (Ideal R), S.Nonempty → ∃ M ∈ S, ∀ J ∈ S, M ≤ J → J = M

/-- Ascending chain condition (ACC) on ideals (from scratch). -/
def HasACC (R : Type*) [CommRing R] : Prop :=
  ∀ f : ℕ → Ideal R, Monotone f → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → f n = f N

/-- Equivalence between ACC and the maximal-element condition on ideals (proved from scratch). -/
theorem acc_iff_maxCondition : HasACC R ↔ HasMaxCondition R := by
  constructor
  · intro hacc S hSne
    by_contra hno
    push Not at hno
    have hstep : ∀ I : Ideal R, I ∈ S → ∃ J ∈ S, I ≤ J ∧ J ≠ I := fun I hI => hno I hI
    let build : ℕ → {I : Ideal R // I ∈ S} :=
      Nat.rec ⟨hSne.some, hSne.some_mem⟩ fun _ cur =>
        ⟨(hstep cur.1 cur.2).choose, (hstep cur.1 cur.2).choose_spec.1⟩
    let f : ℕ → Ideal R := fun n => (build n).1
    have hstep_le : ∀ n, f n ≤ f (n + 1) := fun n => (hstep (build n).1 (build n).2).choose_spec.2.1
    have hstep_ne : ∀ n, f (n + 1) ≠ f n := fun n => (hstep (build n).1 (build n).2).choose_spec.2.2
    have hmono : Monotone f := monotone_nat_of_le_succ hstep_le
    obtain ⟨N, hN⟩ := hacc f hmono
    exact hstep_ne N (hN (N + 1) (Nat.le_succ N))
  · intro hmax f hmono
    obtain ⟨M, ⟨N, rfl⟩, hM⟩ := hmax (Set.range f) ⟨f 0, 0, rfl⟩
    exact ⟨N, fun n hn => hM (f n) ⟨n, rfl⟩ (hmono hn)⟩

/-- Prime ideal predicate from scratch. -/
def IsPrimeIdeal' (P : Ideal R) : Prop :=
  P ≠ ⊤ ∧ ∀ a b : R, a * b ∈ P → a ∈ P ∨ b ∈ P

/-- Maximal ideal predicate from scratch. -/
def IsMaximalIdeal' (M : Ideal R) : Prop :=
  M ≠ ⊤ ∧ ∀ J : Ideal R, M ≤ J → J = M ∨ J = ⊤

/-- Primary ideal predicate from scratch: proper and `a * b ∈ Q → a ∈ Q ∨ ∃ n, b^n ∈ Q`. -/
def IsPrimaryIdeal (Q : Ideal R) : Prop :=
  Q ≠ ⊤ ∧ ∀ a b : R, a * b ∈ Q → a ∈ Q ∨ ∃ n : ℕ, b ^ n ∈ Q

/-- Irreducible ideal predicate from scratch: proper and `I = A ⊓ B → I = A ∨ I = B`. -/
def IsIrreducibleIdeal (I : Ideal R) : Prop :=
  I ≠ ⊤ ∧ ∀ A B : Ideal R, I = A ⊓ B → I = A ∨ I = B

/-- Prime ideal contains a product in a finite set only if it contains one factor. -/
lemma isPrime_finset_prod_mem {ι : Type*} {P : Ideal R} (hP : IsPrimeIdeal' P)
    (s : Finset ι) (f : ι → R) (h : (∏ i ∈ s, f i) ∈ P) :
    ∃ i ∈ s, f i ∈ P := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty] at h
    exact (hP.1 (Ideal.eq_top_of_isUnit_mem P h isUnit_one)).elim
  | insert a t hat ih =>
    rw [Finset.prod_insert hat] at h
    rcases hP.2 _ _ h with ha | ht
    · exact ⟨a, Finset.mem_insert_self a t, ha⟩
    · obtain ⟨i, hi, hfi⟩ := ih ht
      exact ⟨i, Finset.mem_insert_of_mem hi, hfi⟩

/-- Prime ideal contains a power `x ^ n` only if it contains `x`. -/
lemma isPrime_pow_mem {P : Ideal R} (hP : IsPrimeIdeal' P) {x : R} {n : ℕ}
    (h : x ^ n ∈ P) : x ∈ P := by
  induction n with
  | zero =>
    rw [pow_zero] at h
    exact (hP.1 (Ideal.eq_top_of_isUnit_mem P h isUnit_one)).elim
  | succ k ih =>
    rw [pow_succ] at h
    rcases hP.2 _ _ h with hk | hx
    · exact ih hk
    · exact hx

/-- Prime ideal contains a finite infimum of ideals only if it contains one of them. -/
lemma isPrime_finset_inf_le {ι : Type*} {P : Ideal R} (hP : IsPrimeIdeal' P)
    (s : Finset ι) (f : ι → Ideal R) (h : s.inf f ≤ P) :
    ∃ i ∈ s, f i ≤ P := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.inf_empty] at h
    exact (hP.1 (top_unique h)).elim
  | insert a t hat ih =>
    rw [Finset.inf_insert] at h
    by_cases ha : f a ≤ P
    · exact ⟨a, Finset.mem_insert_self a t, ha⟩
    · by_cases ht : t.inf f ≤ P
      · obtain ⟨i, hi, hfi⟩ := ih ht
        exact ⟨i, Finset.mem_insert_of_mem hi, hfi⟩
      · have hna : ∃ x ∈ f a, x ∉ P := by
          by_contra h1; push Not at h1; exact ha h1
        have hnt : ∃ y ∈ t.inf f, y ∉ P := by
          by_contra h1; push Not at h1; exact ht h1
        obtain ⟨x, hx, hxP⟩ := hna
        obtain ⟨y, hy, hyP⟩ := hnt
        have hxy : x * y ∈ f a ⊓ t.inf f :=
          ⟨(f a).mul_mem_right y hx, (t.inf f).mul_mem_left x hy⟩
        rcases hP.2 x y (h hxy) with hx' | hy'
        · exact (hxP hx').elim
        · exact (hyP hy').elim

/-! ## Section 2: Radical & Colon Ideal Calculus (100% From Scratch) -/

/-- Radical `√I = {x ∈ R | ∃ n, x^n ∈ I}` constructed from scratch as an `Ideal R`. -/
def radIdeal (I : Ideal R) : Ideal R where
  carrier := {x : R | ∃ n : ℕ, x ^ n ∈ I}
  zero_mem' := ⟨1, by simp⟩
  add_mem' := by
    rintro a b ⟨m, hm⟩ ⟨n, hn⟩
    refine ⟨m + n, ?_⟩
    rw [add_pow]
    refine I.sum_mem fun k hk => ?_
    have hk_le : k ≤ m + n := Finset.mem_range_succ_iff.mp hk
    by_cases hkm : m ≤ k
    · have hpow : a ^ k = a ^ m * a ^ (k - m) := by rw [← pow_add, Nat.add_sub_cancel' hkm]
      rw [hpow]
      have h1 : a ^ m * a ^ (k - m) * b ^ (m + n - k) * ↑((m + n).choose k) =
          (a ^ (k - m) * b ^ (m + n - k) * ↑((m + n).choose k)) * a ^ m := by ring
      rw [h1]
      exact I.mul_mem_left _ hm
    · have hkn : n ≤ m + n - k := by omega
      have hpow : b ^ (m + n - k) = b ^ n * b ^ (m + n - k - n) := by
        rw [← pow_add, Nat.add_sub_cancel' hkn]
      rw [hpow]
      have h1 : a ^ k * (b ^ n * b ^ (m + n - k - n)) * ↑((m + n).choose k) =
          (a ^ k * b ^ (m + n - k - n) * ↑((m + n).choose k)) * b ^ n := by ring
      rw [h1]
      exact I.mul_mem_left _ hn
  smul_mem' := by
    rintro c x ⟨n, hn⟩
    refine ⟨n, ?_⟩
    rw [smul_eq_mul, mul_pow]
    exact I.mul_mem_left (c ^ n) hn

lemma mem_radIdeal_iff {I : Ideal R} {x : R} : x ∈ radIdeal I ↔ ∃ n : ℕ, x ^ n ∈ I := Iff.rfl

lemma le_radIdeal (I : Ideal R) : I ≤ radIdeal I := fun x hx => ⟨1, by simpa using hx⟩

lemma radIdeal_mono {I J : Ideal R} (h : I ≤ J) : radIdeal I ≤ radIdeal J :=
  fun _ ⟨n, hn⟩ => ⟨n, h hn⟩

lemma radIdeal_top : radIdeal (⊤ : Ideal R) = ⊤ := top_unique (le_radIdeal ⊤)

lemma radIdeal_inf (I J : Ideal R) : radIdeal (I ⊓ J) = radIdeal I ⊓ radIdeal J := by
  apply le_antisymm
  · exact le_inf (radIdeal_mono inf_le_left) (radIdeal_mono inf_le_right)
  · rintro x ⟨⟨m, hm⟩, ⟨n, hn⟩⟩
    refine ⟨m + n, ?_, ?_⟩
    · rw [pow_add]; exact I.mul_mem_right _ hm
    · rw [pow_add]; exact J.mul_mem_left _ hn

lemma radIdeal_finset_inf {ι : Type*} (s : Finset ι) (f : ι → Ideal R) :
    radIdeal (s.inf f) = s.inf (fun i => radIdeal (f i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [radIdeal_top]
  | insert a t hat ih => rw [Finset.inf_insert, Finset.inf_insert, radIdeal_inf, ih]

lemma radIdeal_ne_top_of_ne_top {I : Ideal R} (h : I ≠ ⊤) : radIdeal I ≠ ⊤ := by
  intro htop
  have h1 : (1 : R) ∈ radIdeal I := by rw [htop]; trivial
  obtain ⟨n, hn⟩ := h1
  rw [one_pow] at hn
  exact h (Ideal.eq_top_of_isUnit_mem I hn isUnit_one)

/-- The radical of any primary ideal is a prime ideal. -/
theorem isPrime_radIdeal_of_isPrimary {Q : Ideal R} (hQ : IsPrimaryIdeal Q) :
    IsPrimeIdeal' (radIdeal Q) := by
  refine ⟨radIdeal_ne_top_of_ne_top hQ.1, fun a b ⟨n, hn⟩ => ?_⟩
  rw [mul_pow] at hn
  rcases hQ.2 (a ^ n) (b ^ n) hn with ha | ⟨m, hm⟩
  · exact Or.inl ⟨n, ha⟩
  · exact Or.inr ⟨n * m, by rwa [pow_mul]⟩

/-- Any ideal whose radical is maximal is primary (Atiyah–MacDonald Prop. 4.2). -/
theorem isPrimary_of_radIdeal_maximal {Q : Ideal R} (hM : IsMaximalIdeal' (radIdeal Q)) :
    IsPrimaryIdeal Q := by
  refine ⟨fun htop => hM.1 (by rw [htop]; exact radIdeal_top), fun a b hab => ?_⟩
  by_cases hb : b ∈ radIdeal Q
  · exact Or.inr hb
  · have hsup : radIdeal Q ⊔ Ideal.span {b} = ⊤ := by
      rcases hM.2 (radIdeal Q ⊔ Ideal.span {b}) le_sup_left with heq | htop
      · exfalso
        have hle : Ideal.span {b} ≤ radIdeal Q ⊔ Ideal.span {b} := le_sup_right
        have : b ∈ radIdeal Q := heq ▸ hle (Ideal.subset_span (Set.mem_singleton b))
        exact hb this
      · exact htop
    have h1 : (1 : R) ∈ radIdeal Q ⊔ Ideal.span {b} := by rw [hsup]; trivial
    rw [Submodule.mem_sup] at h1
    obtain ⟨r, hr, y, hy, hry⟩ := h1
    rw [Ideal.mem_span_singleton] at hy
    obtain ⟨c, rfl⟩ := hy
    obtain ⟨k, hk⟩ := hr
    have hpow1 : (r + b * c) ^ k = 1 := by rw [hry, one_pow]
    -- Expand `(r + b * c) ^ k = r ^ k + b * d`!
    have hexp : ∀ n : ℕ, ∃ d : R, (r + b * c) ^ n = r ^ n + b * d := by
      intro n
      induction n with
      | zero => exact ⟨0, by simp⟩
      | succ m ihm =>
        obtain ⟨d, hd⟩ := ihm
        refine ⟨d * r + c * r ^ m + b * c * d, ?_⟩
        rw [pow_succ, hd]; ring
    obtain ⟨d, hd⟩ := hexp k
    have ha_eq : a = a * r ^ k + d * (a * b) := by
      have h1' : r ^ k + b * d = 1 := hd.symm.trans hpow1
      calc a = a * 1 := (mul_one a).symm
        _ = a * (r ^ k + b * d) := by rw [h1']
        _ = a * r ^ k + d * (a * b) := by ring
    left
    rw [ha_eq]
    exact Q.add_mem (Q.mul_mem_left a hk) (Q.mul_mem_left d hab)

/-- Finite intersection of primary ideals sharing the same radical is primary with the same radical. -/
theorem isPrimary_inf_of_same_radIdeal {Q₁ Q₂ : Ideal R}
    (h1 : IsPrimaryIdeal Q₁) (h2 : IsPrimaryIdeal Q₂) (hrad : radIdeal Q₁ = radIdeal Q₂) :
    IsPrimaryIdeal (Q₁ ⊓ Q₂) ∧ radIdeal (Q₁ ⊓ Q₂) = radIdeal Q₁ := by
  have hrad_inf : radIdeal (Q₁ ⊓ Q₂) = radIdeal Q₁ := by rw [radIdeal_inf, hrad, inf_idem]
  refine ⟨⟨fun htop => h1.1 (top_unique (htop ▸ inf_le_left)), fun a b hab => ?_⟩, hrad_inf⟩
  by_cases hb : b ∈ radIdeal Q₁
  · exact Or.inr (by rw [← hrad_inf] at hb; exact hb)
  · left
    have hb1 : ∀ n, b ^ n ∉ Q₁ := fun n hn => hb ⟨n, hn⟩
    have hb2 : ∀ n, b ^ n ∉ Q₂ := fun n hn => hb (hrad.symm ▸ ⟨n, hn⟩)
    have ha1 : a ∈ Q₁ := (h1.2 a b hab.1).resolve_right (fun ⟨n, hn⟩ => hb1 n hn)
    have ha2 : a ∈ Q₂ := (h2.2 a b hab.2).resolve_right (fun ⟨n, hn⟩ => hb2 n hn)
    exact ⟨ha1, ha2⟩

lemma isPrimary_finset_inf_of_same_radIdeal {ι : Type*} (s : Finset ι) (hs : s.Nonempty)
    (f : ι → Ideal R) (P : Ideal R)
    (hprim : ∀ i ∈ s, IsPrimaryIdeal (f i)) (hrad : ∀ i ∈ s, radIdeal (f i) = P) :
    IsPrimaryIdeal (s.inf f) ∧ radIdeal (s.inf f) = P := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | insert a t hat ih =>
    by_cases ht : t.Nonempty
    · obtain ⟨hpt, hrt⟩ := ih ht
        (fun i hi => hprim i (Finset.mem_insert_of_mem hi))
        (fun i hi => hrad i (Finset.mem_insert_of_mem hi))
      have hpa := hprim a (Finset.mem_insert_self a t)
      have hra := hrad a (Finset.mem_insert_self a t)
      rw [Finset.inf_insert]
      obtain ⟨hp, hr⟩ := isPrimary_inf_of_same_radIdeal hpa hpt (hra.trans hrt.symm)
      exact ⟨hp, hr.trans hra⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at ht
      subst ht
      simp only [Finset.inf_insert, Finset.inf_empty, inf_top_eq]
      exact ⟨hprim a (Finset.mem_singleton_self a), hrad a (Finset.mem_singleton_self a)⟩

/-- Colon ideal `(I : x) = {r ∈ R | r * x ∈ I}` constructed from scratch. -/
def colonIdeal (I : Ideal R) (x : R) : Ideal R where
  carrier := {r : R | r * x ∈ I}
  zero_mem' := by simp
  add_mem' := fun ha hb => by change (_ + _) * x ∈ I; rw [add_mul]; exact I.add_mem ha hb
  smul_mem' := fun c _ ha => by
    change (c * _) * x ∈ I; rw [mul_assoc]; exact I.mul_mem_left c ha

lemma mem_colonIdeal_iff {I : Ideal R} {x r : R} : r ∈ colonIdeal I x ↔ r * x ∈ I := Iff.rfl

lemma colonIdeal_top (x : R) : colonIdeal (⊤ : Ideal R) x = ⊤ :=
  top_unique fun _ _ => trivial

lemma colonIdeal_inf (I J : Ideal R) (x : R) :
    colonIdeal (I ⊓ J) x = colonIdeal I x ⊓ colonIdeal J x := by
  ext r; simp [mem_colonIdeal_iff]

lemma colonIdeal_finset_inf {ι : Type*} (s : Finset ι) (f : ι → Ideal R) (x : R) :
    colonIdeal (s.inf f) x = s.inf (fun i => colonIdeal (f i) x) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [colonIdeal_top]
  | insert a t hat ih => rw [Finset.inf_insert, Finset.inf_insert, colonIdeal_inf, ih]

lemma colonIdeal_eq_top_of_mem {I : Ideal R} {x : R} (hx : x ∈ I) : colonIdeal I x = ⊤ :=
  top_unique fun r _ => I.mul_mem_left r hx

lemma colonIdeal_eq_self_of_not_mem_radIdeal {Q : Ideal R} (hQ : IsPrimaryIdeal Q) {x : R}
    (hx : x ∉ radIdeal Q) : colonIdeal Q x = Q := by
  apply le_antisymm
  · intro r hr
    exact (hQ.2 r x hr).resolve_right (fun h => hx h)
  · intro r hr
    exact Q.mul_mem_right x hr

/-- For any primary ideal `Q` and any `x ∉ Q`, `√(Q : x) = √Q`. -/
theorem radIdeal_colonIdeal_of_isPrimary {Q : Ideal R} (hQ : IsPrimaryIdeal Q) {x : R}
    (hx : x ∉ Q) : radIdeal (colonIdeal Q x) = radIdeal Q := by
  apply le_antisymm
  · rintro r ⟨n, hn⟩
    have hmul : x * r ^ n ∈ Q := by rw [mul_comm]; exact hn
    rcases hQ.2 x (r ^ n) hmul with hxQ | ⟨m, hm⟩
    · exact (hx hxQ).elim
    · exact ⟨n * m, by rwa [pow_mul]⟩
  · exact radIdeal_mono fun r hr => Q.mul_mem_right x hr

/-! ## Section 3: Prime Avoidance Lemma (100% From Scratch) -/

/-- **Prime Avoidance Lemma**: If an ideal `I` is covered by a finite union of prime ideals
    `P_i` (`i ∈ s`), then `I ≤ P_i` for some `i ∈ s`. -/
theorem prime_avoidance {ι : Type*} (s : Finset ι) (P : ι → Ideal R)
    (hP : ∀ i ∈ s, IsPrimeIdeal' (P i)) (I : Ideal R)
    (hcov : ∀ x ∈ I, ∃ i ∈ s, x ∈ P i) :
    ∃ i ∈ s, I ≤ P i := by
  classical
  suffices hgen : ∀ n : ℕ, ∀ s : Finset ι, s.card = n →
      (∀ i ∈ s, IsPrimeIdeal' (P i)) → (∀ x ∈ I, ∃ i ∈ s, x ∈ P i) →
      ∃ i ∈ s, I ≤ P i from hgen s.card s rfl hP hcov
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro s hcard hPs hcov_s
    by_cases h0 : n = 0
    · subst h0
      rw [Finset.card_eq_zero] at hcard
      subst hcard
      obtain ⟨i, hi, _⟩ := hcov_s 0 I.zero_mem
      exact (Finset.notMem_empty i hi).elim
    · -- If some proper subset `s.erase i` still covers `I`, apply strong induction.
      by_cases hred : ∃ i ∈ s, ∀ x ∈ I, ∃ j ∈ s.erase i, x ∈ P j
      · obtain ⟨i, hi, hcov'⟩ := hred
        have hcard' : (s.erase i).card < n := by rw [Finset.card_erase_of_mem hi, hcard]; omega
        obtain ⟨j, hj, hle⟩ := ih (s.erase i).card hcard' (s.erase i) rfl
          (fun k hk => hPs k (Finset.mem_of_mem_erase hk)) hcov'
        exact ⟨j, Finset.mem_of_mem_erase hj, hle⟩
      · -- No prime in `s` is redundant!
        by_cases h1 : n = 1
        · rw [h1, Finset.card_eq_one] at hcard
          obtain ⟨i₀, rfl⟩ := hcard
          refine ⟨i₀, Finset.mem_singleton_self i₀, fun x hx => ?_⟩
          obtain ⟨j, hj, hxj⟩ := hcov_s x hx
          rwa [Finset.mem_singleton.mp hj] at hxj
        · -- `n ≥ 2`: for each `i ∈ s`, pick `x i ∈ I` lying outside all `P j` (`j ∈ s.erase i`).
          push Not at hred
          have hex : ∀ i ∈ s, ∃ x ∈ I, ∀ j ∈ s.erase i, x ∉ P j := fun i hi => hred i hi
          have hs_ne : s.Nonempty := Finset.card_pos.mp (by omega)
          obtain ⟨i₀, hi₀⟩ := hs_ne
          let pick : ι → R := fun i => if h : i ∈ s then (hex i h).choose else 0
          have hpick_I : ∀ i ∈ s, pick i ∈ I := fun i hi => by
            dsimp only [pick]; rw [dite_eq_left hi]; exact (hex i hi).choose_spec.1
          have hpick_not : ∀ i ∈ s, ∀ j ∈ s.erase i, pick i ∉ P j := fun i hi => by
            dsimp only [pick]; rw [dite_eq_left hi]; exact (hex i hi).choose_spec.2
          have hpick_in : ∀ i ∈ s, pick i ∈ P i := fun i hi => by
            obtain ⟨j, hj, hmem⟩ := hcov_s (pick i) (hpick_I i hi)
            by_cases hji : j = i
            · rw [hji] at hmem; exact hmem
            · exact (hpick_not i hi j (Finset.mem_erase.mpr ⟨hji, hj⟩) hmem).elim
          have herase_ne : (s.erase i₀).Nonempty := by
            rw [← Finset.card_pos, Finset.card_erase_of_mem hi₀, hcard]; omega
          let prodTail : R := ∏ j ∈ s.erase i₀, pick j
          have hprod_I : prodTail ∈ I := by
            obtain ⟨j₀, hj₀⟩ := herase_ne
            have hmul := Finset.mul_prod_erase (s.erase i₀) pick hj₀
            dsimp only [prodTail]
            rw [← hmul]
            exact I.mul_mem_right _ (hpick_I j₀ (Finset.mem_of_mem_erase hj₀))
          let y : R := pick i₀ + prodTail
          have hy_I : y ∈ I := I.add_mem (hpick_I i₀ hi₀) hprod_I
          obtain ⟨k, hk, hyk⟩ := hcov_s y hy_I
          by_cases hki : k = i₀
          · subst hki
            have hprod_in : prodTail ∈ P k := by
              have hsub : prodTail = y - pick k := by ring
              rw [hsub]; exact (P k).sub_mem hyk (hpick_in k hk)
            obtain ⟨j, hj, hjp⟩ := isPrime_finset_prod_mem (hPs k hk) (s.erase k) pick hprod_in
            exact (hpick_not j (Finset.mem_of_mem_erase hj) k
              (Finset.mem_erase.mpr ⟨(Finset.ne_of_mem_erase hj).symm, hk⟩) hjp).elim
          · have hk_er : k ∈ s.erase i₀ := Finset.mem_erase.mpr ⟨hki, hk⟩
            have hprod_in : prodTail ∈ P k := by
              have hmul := Finset.mul_prod_erase (s.erase i₀) pick hk_er
              dsimp only [prodTail]
              rw [← hmul]
              exact (P k).mul_mem_right _ (hpick_in k hk)
            have hi0_in : pick i₀ ∈ P k := by
              have hsub : pick i₀ = y - prodTail := by ring
              rw [hsub]; exact (P k).sub_mem hyk hprod_in
            exact (hpick_not i₀ hi₀ k hk_er hi0_in).elim

/-! ## Section 4: Noetherian Irreducible Decomposition & Irreducible ⇒ Primary -/

/-- Every ideal in a commutative Noetherian ring is a finite intersection of irreducible ideals. -/
theorem exists_irreducible_decomp_noetherian (hNoeth : HasMaxCondition R) (I : Ideal R) :
    ∃ L : List (Ideal R), (∀ Q ∈ L, IsIrreducibleIdeal Q) ∧ I = L.foldr (· ⊓ ·) ⊤ := by
  let Bad : Set (Ideal R) :=
    {J : Ideal R | ¬ ∃ L : List (Ideal R), (∀ Q ∈ L, IsIrreducibleIdeal Q) ∧ J = L.foldr (· ⊓ ·) ⊤}
  by_contra hI
  have hBad_ne : Bad.Nonempty := ⟨I, hI⟩
  obtain ⟨M, hM_bad, hM_max⟩ := hNoeth Bad hBad_ne
  have hM_ne_top : M ≠ ⊤ := by
    intro htop
    exact hM_bad ⟨[], fun _ h => (List.not_mem_nil h).elim, htop⟩
  have hM_not_irr : ¬ IsIrreducibleIdeal M := fun hirr =>
    hM_bad ⟨[M], fun Q hQ => by rw [List.mem_singleton.mp hQ]; exact hirr, by simp⟩
  have hsplit : ∃ A B : Ideal R, M = A ⊓ B ∧ M ≠ A ∧ M ≠ B := by
    unfold IsIrreducibleIdeal at hM_not_irr
    push Not at hM_not_irr
    obtain ⟨A, B, hAB, hneA, hneB⟩ := hM_not_irr hM_ne_top
    exact ⟨A, B, hAB, hneA, hneB⟩
  obtain ⟨A, B, hAB, hneA, hneB⟩ := hsplit
  have hA_good : ∃ L : List (Ideal R), (∀ Q ∈ L, IsIrreducibleIdeal Q) ∧ A = L.foldr (· ⊓ ·) ⊤ := by
    by_contra hA; exact hneA (hM_max A hA (hAB ▸ inf_le_left)).symm
  have hB_good : ∃ L : List (Ideal R), (∀ Q ∈ L, IsIrreducibleIdeal Q) ∧ B = L.foldr (· ⊓ ·) ⊤ := by
    by_contra hB; exact hneB (hM_max B hB (hAB ▸ inf_le_right)).symm
  obtain ⟨LA, hLA_irr, hLA_eq⟩ := hA_good
  obtain ⟨LB, hLB_irr, hLB_eq⟩ := hB_good
  have hfold_append : ∀ (L₁ L₂ : List (Ideal R)),
      (L₁ ++ L₂).foldr (· ⊓ ·) ⊤ = L₁.foldr (· ⊓ ·) ⊤ ⊓ L₂.foldr (· ⊓ ·) ⊤ := by
    intro L₁ L₂
    induction L₁ with
    | nil => simp
    | cons X Xs ih => simp [ih, inf_assoc]
  exact hM_bad ⟨LA ++ LB,
    fun Q hQ => by
      rcases List.mem_append.mp hQ with h1 | h2
      · exact hLA_irr Q h1
      · exact hLB_irr Q h2,
    by rw [hfold_append, ← hLA_eq, ← hLB_eq, hAB]⟩

/-- Every irreducible ideal in a commutative Noetherian ring is primary (Noether 1921). -/
theorem isPrimary_of_isIrreducible_noetherian (hACC : HasACC R) {I : Ideal R}
    (hIrr : IsIrreducibleIdeal I) : IsPrimaryIdeal I := by
  refine ⟨hIrr.1, fun a b hab => ?_⟩
  by_contra hboth
  push Not at hboth
  obtain ⟨ha, hb⟩ := hboth
  let f : ℕ → Ideal R := fun n => colonIdeal I (b ^ n)
  have hmono : Monotone f := monotone_nat_of_le_succ fun n r hr => by
    change r * b ^ (n + 1) ∈ I
    rw [pow_succ, ← mul_assoc]
    exact I.mul_mem_right b hr
  obtain ⟨N, hN⟩ := hACC f hmono
  have hstab : colonIdeal I (b ^ (N + 1)) = colonIdeal I (b ^ N) := hN (N + 1) (Nat.le_succ N)
  have hinf : I = (I ⊔ Ideal.span {a}) ⊓ (I ⊔ Ideal.span {b ^ N}) := by
    apply le_antisymm
    · exact le_inf le_sup_left le_sup_left
    · rintro x ⟨hxA, hxB⟩
      change x ∈ I ⊔ Ideal.span {a} at hxA
      change x ∈ I ⊔ Ideal.span {b ^ N} at hxB
      rw [Submodule.mem_sup] at hxA hxB
      obtain ⟨i₁, hi₁, y₁, hy₁, h1⟩ := hxA
      obtain ⟨i₂, hi₂, y₂, hy₂, h2⟩ := hxB
      rw [Ideal.mem_span_singleton] at hy₁ hy₂
      obtain ⟨r₁, rfl⟩ := hy₁
      obtain ⟨r₂, rfl⟩ := hy₂
      have hxb : x * b ∈ I := by
        rw [← h1, add_mul]
        have hterm : a * r₁ * b = r₁ * (a * b) := by ring
        rw [hterm]
        exact I.add_mem (I.mul_mem_right b hi₁) (I.mul_mem_left r₁ hab)
      have hr2_succ : r₂ * b ^ (N + 1) ∈ I := by
        have heq : r₂ * b ^ (N + 1) = x * b - i₂ * b := by
          rw [← h2, pow_succ]; ring
        rw [heq]
        exact I.sub_mem hxb (I.mul_mem_right b hi₂)
      have hr2_N : r₂ * b ^ N ∈ I := by
        have : r₂ ∈ colonIdeal I (b ^ (N + 1)) := hr2_succ
        rw [hstab] at this
        exact this
      rw [← h2, mul_comm (b ^ N) r₂]
      exact I.add_mem hi₂ hr2_N
  rcases hIrr.2 _ _ hinf with hA | hB
  · have hle : Ideal.span {a} ≤ I ⊔ Ideal.span {a} := le_sup_right
    exact ha (hA ▸ hle (Ideal.subset_span (Set.mem_singleton a)))
  · have hle : Ideal.span {b ^ N} ≤ I ⊔ Ideal.span {b ^ N} := le_sup_right
    exact hb N (hB ▸ hle (Ideal.subset_span (Set.mem_singleton (b ^ N))))

/-! ## Section 5: Lasker–Noether Minimal Primary Decomposition Existence (1905 / 1921) -/

/-- A finite set `Qs` of ideals is a **minimal primary decomposition** of `I` if every `Q ∈ Qs` is
    primary, `I = Qs.inf id`, distinct components have distinct radicals, and no component is
    redundant. -/
def IsMinimalPrimaryDecomp (I : Ideal R) (Qs : Finset (Ideal R)) : Prop :=
  (∀ Q ∈ Qs, IsPrimaryIdeal Q) ∧
  I = Qs.inf id ∧
  (∀ Q₁ ∈ Qs, ∀ Q₂ ∈ Qs, radIdeal Q₁ = radIdeal Q₂ → Q₁ = Q₂) ∧
  (∀ Q ∈ Qs, I ≠ (Qs.erase Q).inf id)

/-- **Lasker–Noether Primary Decomposition Existence Theorem (1905 / 1921)**:
    Every ideal `I` in a commutative Noetherian ring admits a minimal primary decomposition. -/
theorem exists_minimal_primary_decomp (hNoeth : HasMaxCondition R) (I : Ideal R) :
    ∃ Qs : Finset (Ideal R), IsMinimalPrimaryDecomp I Qs := by
  classical
  have hACC : HasACC R := acc_iff_maxCondition.mpr hNoeth
  obtain ⟨L, hL_irr, hL_eq⟩ := exists_irreducible_decomp_noetherian hNoeth I
  have hL_prim : ∀ Q ∈ L, IsPrimaryIdeal Q := fun Q hQ =>
    isPrimary_of_isIrreducible_noetherian hACC (hL_irr Q hQ)
  -- Convert list intersection to `Finset.inf`.
  have hlist_inf : ∀ (M : List (Ideal R)), M.foldr (· ⊓ ·) ⊤ = M.toFinset.inf id := by
    intro M
    induction M with
    | nil => simp
    | cons X Xs ih =>
      simp only [List.foldr_cons, List.toFinset_cons, Finset.inf_insert, id_eq, ih]
  let S₀ : Finset (Ideal R) := L.toFinset
  have hS₀_prim : ∀ Q ∈ S₀, IsPrimaryIdeal Q := fun Q hQ => hL_prim Q (List.mem_toFinset.mp hQ)
  have hS₀_eq : I = S₀.inf id := hL_eq.trans (hlist_inf L)
  -- Step 1: Merge primary ideals with the same radical!
  let Pset : Finset (Ideal R) := S₀.image radIdeal
  let groupOf : Ideal R → Ideal R := fun P => (S₀.filter (fun Q => radIdeal Q = P)).inf id
  have hgroup_props : ∀ P ∈ Pset, IsPrimaryIdeal (groupOf P) ∧ radIdeal (groupOf P) = P := by
    intro P hP
    obtain ⟨Q₀, hQ₀, hradQ₀⟩ := Finset.mem_image.mp hP
    have hne : (S₀.filter (fun Q => radIdeal Q = P)).Nonempty :=
      ⟨Q₀, Finset.mem_filter.mpr ⟨hQ₀, hradQ₀⟩⟩
    exact isPrimary_finset_inf_of_same_radIdeal _ hne id P
      (fun Q hQ => hS₀_prim Q (Finset.mem_filter.mp hQ).1)
      (fun Q hQ => (Finset.mem_filter.mp hQ).2)
  let S₁ : Finset (Ideal R) := Pset.image groupOf
  have hS₁_prim : ∀ Q ∈ S₁, IsPrimaryIdeal Q := by
    intro Q hQ
    obtain ⟨P, hP, rfl⟩ := Finset.mem_image.mp hQ
    exact (hgroup_props P hP).1
  have hS₁_eq : I = S₁.inf id := by
    rw [hS₀_eq]
    apply le_antisymm
    · refine Finset.le_inf fun Q hQ => ?_
      obtain ⟨P, _, rfl⟩ := Finset.mem_image.mp hQ
      refine Finset.le_inf fun Q' hQ' => ?_
      exact Finset.inf_le (f := id) (Finset.mem_filter.mp hQ').1
    · refine Finset.le_inf fun Q hQ => ?_
      have hP : radIdeal Q ∈ Pset := Finset.mem_image_of_mem radIdeal hQ
      have hgrp : groupOf (radIdeal Q) ∈ S₁ := Finset.mem_image_of_mem groupOf hP
      have h1 : S₁.inf id ≤ groupOf (radIdeal Q) := Finset.inf_le (f := id) hgrp
      have h2 : groupOf (radIdeal Q) ≤ Q :=
        Finset.inf_le (f := id) (Finset.mem_filter.mpr ⟨hQ, rfl⟩)
      exact h1.trans h2
  have hS₁_dist : ∀ Q₁ ∈ S₁, ∀ Q₂ ∈ S₁, radIdeal Q₁ = radIdeal Q₂ → Q₁ = Q₂ := by
    intro Q₁ h1 Q₂ h2 hrad
    obtain ⟨P₁, hP₁, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨P₂, hP₂, rfl⟩ := Finset.mem_image.mp h2
    rw [(hgroup_props P₁ hP₁).2, (hgroup_props P₂ hP₂).2] at hrad
    rw [hrad]
  -- Step 2: Prune redundant primary components by strong induction on cardinality!
  suffices hprune : ∀ n : ℕ, ∀ S : Finset (Ideal R), S.card = n →
      (∀ Q ∈ S, IsPrimaryIdeal Q) → I = S.inf id →
      (∀ Q₁ ∈ S, ∀ Q₂ ∈ S, radIdeal Q₁ = radIdeal Q₂ → Q₁ = Q₂) →
      ∃ Qs : Finset (Ideal R), IsMinimalPrimaryDecomp I Qs from
    hprune S₁.card S₁ rfl hS₁_prim hS₁_eq hS₁_dist
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro S hcard hSp hSeq hSdist
    by_cases hirr : ∀ Q ∈ S, I ≠ (S.erase Q).inf id
    · exact ⟨S, hSp, hSeq, hSdist, hirr⟩
    · push Not at hirr
      obtain ⟨Q, hQ, hred⟩ := hirr
      have hpos : 0 < S.card := Finset.card_pos.mpr ⟨Q, hQ⟩
      have hcard' : (S.erase Q).card < n := by rw [Finset.card_erase_of_mem hQ]; omega
      exact ih (S.erase Q).card hcard' (S.erase Q) rfl
        (fun X hX => hSp X (Finset.mem_of_mem_erase hX)) hred
        (fun X hX Y hY => hSdist X (Finset.mem_of_mem_erase hX) Y (Finset.mem_of_mem_erase hY))

/-! ## Section 6: First & Second Uniqueness Theorems (Noether 1921) -/

/-- **First Uniqueness Theorem (Noether 1921)** (valid in ANY commutative ring):
    For any minimal primary decomposition `Qs` of `I`, the associated primes `{√Q | Q ∈ Qs}` are
    precisely the prime ideals of the form `√(I : x)` (`x ∈ R`). -/
theorem first_uniqueness_associated_primes {I : Ideal R} {Qs : Finset (Ideal R)}
    (hDec : IsMinimalPrimaryDecomp I Qs) (P : Ideal R) :
    P ∈ Qs.image radIdeal ↔ (IsPrimeIdeal' P ∧ ∃ x : R, P = radIdeal (colonIdeal I x)) := by
  classical
  obtain ⟨hprim, hinf, _, hirr⟩ := hDec
  constructor
  · intro hP
    obtain ⟨Q, hQ, rfl⟩ := Finset.mem_image.mp hP
    refine ⟨isPrime_radIdeal_of_isPrimary (hprim Q hQ), ?_⟩
    have hne : I ≠ (Qs.erase Q).inf id := hirr Q hQ
    have hle : I ≤ (Qs.erase Q).inf id := by
      rw [hinf]
      exact Finset.le_inf fun Q' hQ' => Finset.inf_le (f := id) (Finset.mem_of_mem_erase hQ')
    have hex : ∃ x ∈ (Qs.erase Q).inf id, x ∉ I := by
      by_contra h1; push Not at h1; exact hne (le_antisymm hle h1)
    obtain ⟨x, hx_er, hx_notI⟩ := hex
    have hx_notQ : x ∉ Q := by
      intro hxQ
      apply hx_notI
      rw [hinf]
      have hmem : ∀ Q' ∈ Qs, x ∈ Q' := fun Q' hQ' => by
        by_cases hqq : Q' = Q
        · rwa [hqq]
        · exact (Finset.inf_le (f := id) (Finset.mem_erase.mpr ⟨hqq, hQ'⟩)) hx_er
      -- Use `Submodule.mem_inf` via Finset induction:
      have hinf_mem : ∀ (T : Finset (Ideal R)), (∀ Q' ∈ T, x ∈ Q') → x ∈ T.inf id := by
        intro T
        induction T using Finset.induction_on with
        | empty => intro _; trivial
        | insert A B hAB ih =>
          intro hT
          rw [Finset.inf_insert]
          exact ⟨hT A (Finset.mem_insert_self A B),
            ih fun Q' hQ' => hT Q' (Finset.mem_insert_of_mem hQ')⟩
      exact hinf_mem Qs hmem
    refine ⟨x, ?_⟩
    have hcol_eq : colonIdeal I x = colonIdeal Q x := by
      rw [hinf, ← Finset.insert_erase hQ, Finset.inf_insert, colonIdeal_inf]
      have her_top : colonIdeal ((Qs.erase Q).inf id) x = ⊤ := colonIdeal_eq_top_of_mem hx_er
      rw [her_top, inf_top_eq]
      rfl
    rw [hcol_eq, radIdeal_colonIdeal_of_isPrimary (hprim Q hQ) hx_notQ]
  · rintro ⟨hP_prime, x, hP_eq⟩
    have hcol : radIdeal (colonIdeal I x) = Qs.inf (fun Q => radIdeal (colonIdeal Q x)) := by
      rw [hinf, colonIdeal_finset_inf, radIdeal_finset_inf]
      rfl
    rw [hcol] at hP_eq
    obtain ⟨Q, hQ, hQ_le⟩ := isPrime_finset_inf_le hP_prime Qs (fun Q => radIdeal (colonIdeal Q x)) (le_of_eq hP_eq.symm)
    have hx_notQ : x ∉ Q := by
      intro hxQ
      have htop : radIdeal (colonIdeal Q x) = ⊤ := by rw [colonIdeal_eq_top_of_mem hxQ, radIdeal_top]
      rw [htop] at hQ_le
      exact hP_prime.1 (top_unique hQ_le)
    have hradQ_le : radIdeal Q ≤ P := by
      rwa [radIdeal_colonIdeal_of_isPrimary (hprim Q hQ) hx_notQ] at hQ_le
    have hP_le : P ≤ radIdeal Q := by
      rw [hP_eq]
      have h1 : Qs.inf (fun Q' => radIdeal (colonIdeal Q' x)) ≤ radIdeal (colonIdeal Q x) :=
        Finset.inf_le hQ
      rwa [radIdeal_colonIdeal_of_isPrimary (hprim Q hQ) hx_notQ] at h1
    have hPQ : P = radIdeal Q := le_antisymm hP_le hradQ_le
    rw [hPQ]
    exact Finset.mem_image_of_mem radIdeal hQ

/-- Corollary: Any two minimal primary decompositions of `I` have the exact same set of associated primes. -/
theorem associated_primes_unique {I : Ideal R} {Qs₁ Qs₂ : Finset (Ideal R)}
    (h1 : IsMinimalPrimaryDecomp I Qs₁) (h2 : IsMinimalPrimaryDecomp I Qs₂) :
    Qs₁.image radIdeal = Qs₂.image radIdeal := by
  ext P
  rw [first_uniqueness_associated_primes h1, first_uniqueness_associated_primes h2]

/-- Minimal prime ideal over `I` (isolated prime). -/
def IsMinimalPrimeOver (I P : Ideal R) : Prop :=
  IsPrimeIdeal' P ∧ I ≤ P ∧ ∀ P' : Ideal R, IsPrimeIdeal' P' → I ≤ P' → P' ≤ P → P' = P

/-- Saturation / localization contraction `satIdeal I P = {a ∈ R | ∃ s ∉ P, s * a ∈ I}`
    for a prime ideal `P` (constructed from scratch). -/
def satIdeal (I P : Ideal R) (hP : IsPrimeIdeal' P) : Ideal R where
  carrier := {a : R | ∃ s : R, s ∉ P ∧ s * a ∈ I}
  zero_mem' := ⟨1, fun h1 => hP.1 (Ideal.eq_top_of_isUnit_mem P h1 isUnit_one), by simp⟩
  add_mem' := by
    rintro a b ⟨s₁, hs₁, h1⟩ ⟨s₂, hs₂, h2⟩
    refine ⟨s₁ * s₂, fun hmul => (hP.2 s₁ s₂ hmul).elim hs₁ hs₂, ?_⟩
    have heq : s₁ * s₂ * (a + b) = s₂ * (s₁ * a) + s₁ * (s₂ * b) := by ring
    rw [heq]
    exact I.add_mem (I.mul_mem_left s₂ h1) (I.mul_mem_left s₁ h2)
  smul_mem' := by
    rintro c a ⟨s, hs, h⟩
    refine ⟨s, hs, ?_⟩
    change s * (c * a) ∈ I
    rw [show s * (c * a) = c * (s * a) by ring]
    exact I.mul_mem_left c h

/-- **Second Uniqueness Theorem (Noether 1921)** (valid in ANY commutative ring):
    Every isolated primary component `Q ∈ Qs` (whose radical `P = √Q` is minimal prime over `I`)
    equals the intrinsic saturation `satIdeal I P = {a | ∃ s ∉ P, s * a ∈ I}`. -/
theorem second_uniqueness_isolated_component {I : Ideal R} {Qs : Finset (Ideal R)}
    (hDec : IsMinimalPrimaryDecomp I Qs) {Q : Ideal R} (hQ : Q ∈ Qs)
    (hmin : IsMinimalPrimeOver I (radIdeal Q)) :
    Q = satIdeal I (radIdeal Q) hmin.1 := by
  classical
  obtain ⟨hprim, hinf, hdist, _⟩ := hDec
  let P := radIdeal Q
  have hP : IsPrimeIdeal' P := hmin.1
  apply le_antisymm
  · -- Show `Q ≤ satIdeal I P`: build a multiplier `s ∉ P` landing inside every `Q' ∈ Qs.erase Q`.
    have hex_each : ∀ Q' ∈ Qs.erase Q, ∃ s : R, s ∉ P ∧ s ∈ Q' := by
      intro Q' hQ'
      have hQ'_mem : Q' ∈ Qs := Finset.mem_of_mem_erase hQ'
      have hQ'_ne : Q' ≠ Q := Finset.ne_of_mem_erase hQ'
      have hrad_ne : radIdeal Q' ≠ P := fun h => hQ'_ne (hdist Q' hQ'_mem Q hQ h)
      have hnot_le : ¬ radIdeal Q' ≤ P := fun hle => by
        have hI_le : I ≤ radIdeal Q' :=
          (hinf ▸ Finset.inf_le (f := id) hQ'_mem).trans (le_radIdeal Q')
        exact hrad_ne (hmin.2.2 (radIdeal Q') (isPrime_radIdeal_of_isPrimary (hprim Q' hQ'_mem)) hI_le hle)
      have hex_t : ∃ t ∈ radIdeal Q', t ∉ P := by
        by_contra h1; push Not at h1; exact hnot_le h1
      obtain ⟨t, ⟨n, hn⟩, htP⟩ := hex_t
      exact ⟨t ^ n, fun hpow => htP (isPrime_pow_mem hP hpow), hn⟩
    let mult : Ideal R → R := fun Q' => if h : Q' ∈ Qs.erase Q then (hex_each Q' h).choose else 1
    let s : R := ∏ Q' ∈ Qs.erase Q, mult Q'
    have hs_notP : s ∉ P := by
      intro hsP
      obtain ⟨Q', hQ', hmem⟩ := isPrime_finset_prod_mem hP (Qs.erase Q) mult hsP
      dsimp only [mult] at hmem
      rw [dite_eq_left hQ'] at hmem
      exact (hex_each Q' hQ').choose_spec.1 hmem
    have hs_in_other : ∀ Q' ∈ Qs.erase Q, s ∈ Q' := fun Q' hQ' => by
      have hmul := Finset.mul_prod_erase (Qs.erase Q) mult hQ'
      dsimp only [s]
      rw [← hmul]
      have hm_in : mult Q' ∈ Q' := by
        dsimp only [mult]; rw [dite_eq_left hQ']; exact (hex_each Q' hQ').choose_spec.2
      exact Q'.mul_mem_right _ hm_in
    intro a ha
    refine ⟨s, hs_notP, ?_⟩
    rw [hinf]
    have hinf_mem : ∀ (T : Finset (Ideal R)), (∀ X ∈ T, s * a ∈ X) → s * a ∈ T.inf id := by
      intro T
      induction T using Finset.induction_on with
      | empty => intro _; trivial
      | insert A B hAB ih =>
        intro hT
        rw [Finset.inf_insert]
        exact ⟨hT A (Finset.mem_insert_self A B),
          ih fun X hX => hT X (Finset.mem_insert_of_mem hX)⟩
    refine hinf_mem Qs fun X hX => ?_
    by_cases hXQ : X = Q
    · rw [hXQ]; exact Q.mul_mem_left s ha
    · exact X.mul_mem_right a (hs_in_other X (Finset.mem_erase.mpr ⟨hXQ, hX⟩))
  · -- Show `satIdeal I P ≤ Q`: if `s ∉ P = √Q` and `s * a ∈ I ≤ Q`, primarity forces `a ∈ Q`!
    rintro a ⟨s, hsP, hsa⟩
    have hsaQ : a * s ∈ Q := by
      rw [mul_comm]
      exact (hinf ▸ Finset.inf_le (f := id) hQ) hsa
    exact ((hprim Q hQ).2 a s hsaQ).resolve_right (fun h => hsP h)

/-- Corollary: Every isolated primary component is identical across any two minimal primary
    decompositions of `I`. -/
theorem isolated_primary_component_unique {I : Ideal R} {Qs₁ Qs₂ : Finset (Ideal R)}
    (h1 : IsMinimalPrimaryDecomp I Qs₁) (h2 : IsMinimalPrimaryDecomp I Qs₂)
    {Q₁ Q₂ : Ideal R} (hQ₁ : Q₁ ∈ Qs₁) (hQ₂ : Q₂ ∈ Qs₂)
    (hrad : radIdeal Q₁ = radIdeal Q₂) (hmin : IsMinimalPrimeOver I (radIdeal Q₁)) :
    Q₁ = Q₂ := by
  have hmin2 : IsMinimalPrimeOver I (radIdeal Q₂) := hrad ▸ hmin
  have e1 := second_uniqueness_isolated_component h1 hQ₁ hmin
  have e2 := second_uniqueness_isolated_component h2 hQ₂ hmin2
  ext x
  rw [e1, e2]
  change (∃ s, s ∉ radIdeal Q₁ ∧ s * x ∈ I) ↔ (∃ s, s ∉ radIdeal Q₂ ∧ s * x ∈ I)
  rw [hrad]

end LaskerNoetherPrimary
