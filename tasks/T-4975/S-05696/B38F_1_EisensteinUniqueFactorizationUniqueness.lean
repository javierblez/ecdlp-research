import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace B38F_1

def eisAdd (x y : ℤ × ℤ) : ℤ × ℤ := (x.1 + y.1, x.2 + y.2)
def eisSub (x y : ℤ × ℤ) : ℤ × ℤ := (x.1 - y.1, x.2 - y.2)
def eisMul (x y : ℤ × ℤ) : ℤ × ℤ := (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1 - x.2 * y.2)
def eisConj (x : ℤ × ℤ) : ℤ × ℤ := (x.1 - x.2, -x.2)
def eisNorm (x : ℤ × ℤ) : ℤ := x.1 ^ 2 - x.1 * x.2 + x.2 ^ 2
def eisDvd (x y : ℤ × ℤ) : Prop := ∃ q : ℤ × ℤ, y = eisMul x q
def eisAssoc (x y : ℤ × ℤ) : Prop := ∃ u : ℤ × ℤ, eisNorm u = 1 ∧ y = eisMul u x
def eisIrred (π : ℤ × ℤ) : Prop :=
  1 < eisNorm π ∧ ∀ x y : ℤ × ℤ, π = eisMul x y → eisNorm x = 1 ∨ eisNorm y = 1

def eisProd : List (ℤ × ℤ) → ℤ × ℤ
  | [] => (1, 0)
  | x :: xs => eisMul x (eisProd xs)

/-- Inductive equivalence of two Eisenstein factor lists up to permutation and unit-associates. -/
inductive EisPermAssoc : List (ℤ × ℤ) → List (ℤ × ℤ) → Prop
  | nil : EisPermAssoc [] []
  | cons {x y l1 l2} : eisAssoc x y → EisPermAssoc l1 l2 → EisPermAssoc (x :: l1) (y :: l2)
  | swap (x y l) : EisPermAssoc (x :: y :: l) (y :: x :: l)
  | trans {l1 l2 l3} : EisPermAssoc l1 l2 → EisPermAssoc l2 l3 → EisPermAssoc l1 l3

private lemma eisNorm_nonneg (x : ℤ × ℤ) : 0 ≤ eisNorm x := by
  unfold eisNorm; nlinarith [sq_nonneg (2 * x.1 - x.2), sq_nonneg x.2]

private lemma eisNorm_eq_zero (x : ℤ × ℤ) : eisNorm x = 0 ↔ x = (0, 0) := by
  constructor
  · intro h; unfold eisNorm at h
    have h4 : (2 * x.1 - x.2) ^ 2 + 3 * x.2 ^ 2 = 0 := by linarith
    have hx2 : x.2 = 0 := by nlinarith [sq_nonneg (2 * x.1 - x.2), sq_nonneg x.2]
    have hx1 : x.1 = 0 := by nlinarith [sq_nonneg (2 * x.1 - x.2)]
    exact Prod.ext hx1 hx2
  · rintro rfl; unfold eisNorm; ring

private lemma eisNorm_mul (x y : ℤ × ℤ) : eisNorm (eisMul x y) = eisNorm x * eisNorm y := by
  unfold eisNorm eisMul; dsimp only; ring

private lemma eisMul_comm (x y : ℤ × ℤ) : eisMul x y = eisMul y x := by
  unfold eisMul; apply Prod.ext <;> ring

private lemma eisMul_assoc (x y z : ℤ × ℤ) : eisMul (eisMul x y) z = eisMul x (eisMul y z) := by
  unfold eisMul; dsimp only; apply Prod.ext <;> ring

private lemma eisMul_one (x : ℤ × ℤ) : eisMul x (1, 0) = x := by
  unfold eisMul; apply Prod.ext <;> ring

private lemma eisOne_mul (x : ℤ × ℤ) : eisMul (1, 0) x = x := by
  unfold eisMul; apply Prod.ext <;> ring

private lemma eisMul_add (x y z : ℤ × ℤ) : eisMul x (eisAdd y z) = eisAdd (eisMul x y) (eisMul x z) := by
  unfold eisMul eisAdd; dsimp only; apply Prod.ext <;> ring

private lemma eisMul_sub (x y z : ℤ × ℤ) : eisMul x (eisSub y z) = eisSub (eisMul x y) (eisMul x z) := by
  unfold eisMul eisSub; dsimp only; apply Prod.ext <;> ring

private lemma eisMul_cancel_left (a x y : ℤ × ℤ) (ha : a ≠ (0, 0))
    (h : eisMul a x = eisMul a y) : x = y := by
  have hsub : eisMul a (eisSub x y) = (0, 0) := by
    rw [eisMul_sub, h]; unfold eisSub; apply Prod.ext <;> ring
  have hn : eisNorm a * eisNorm (eisSub x y) = 0 := by
    rw [← eisNorm_mul, hsub]; unfold eisNorm; ring
  have hna : eisNorm a ≠ 0 := fun h0 => ha ((eisNorm_eq_zero a).mp h0)
  have hns : eisNorm (eisSub x y) = 0 := (mul_eq_zero.mp hn).resolve_left hna
  have hxy : eisSub x y = (0, 0) := (eisNorm_eq_zero _).mp hns
  unfold eisSub at hxy
  apply Prod.ext
  · have := congrArg Prod.fst hxy; dsimp only at this; omega
  · have := congrArg Prod.snd hxy; dsimp only at this; omega

private lemma eisUnit_inv (u : ℤ × ℤ) (hu : eisNorm u = 1) :
    eisNorm (eisConj u) = 1 ∧ eisMul u (eisConj u) = (1, 0) := by
  unfold eisNorm eisConj eisMul at *; dsimp only at *
  refine ⟨by linarith, ?_⟩
  apply Prod.ext
  · linarith
  · ring

private lemma eisAssoc_refl (x : ℤ × ℤ) : eisAssoc x x :=
  ⟨(1, 0), by unfold eisNorm; ring, (eisOne_mul x).symm⟩

private lemma eisAssoc_symm {x y : ℤ × ℤ} (h : eisAssoc x y) : eisAssoc y x := by
  rcases h with ⟨u, hu, rfl⟩
  rcases eisUnit_inv u hu with ⟨hcu, hinv⟩
  refine ⟨eisConj u, hcu, ?_⟩
  rw [← eisMul_assoc, eisMul_comm (eisConj u) u, hinv, eisOne_mul]

private lemma eisAssoc_trans {x y z : ℤ × ℤ} (h1 : eisAssoc x y) (h2 : eisAssoc y z) :
    eisAssoc x z := by
  rcases h1 with ⟨u, hu, rfl⟩
  rcases h2 with ⟨v, hv, rfl⟩
  refine ⟨eisMul v u, by rw [eisNorm_mul, hv, hu]; ring, (eisMul_assoc v u x).symm⟩

private lemma eisEuclidDiv (x y : ℤ × ℤ) (hy : y ≠ (0, 0)) :
    ∃ q r : ℤ × ℤ, x = eisAdd (eisMul y q) r ∧ eisNorm r < eisNorm y := by
  set n := eisNorm y
  have hn_pos : 0 < n := by
    have h0 := eisNorm_nonneg y
    have hne : n ≠ 0 := fun h => hy ((eisNorm_eq_zero y).mp h)
    omega
  set p := eisMul x (eisConj y)
  have round_int : ∀ a : ℤ, ∃ k : ℤ, 2 * |a - n * k| ≤ n := fun a => by
    set q0 := a / n
    set r0 := a % n
    have hdiv : a = n * q0 + r0 := (Int.mul_ediv_add_emod a n).symm
    have hr0 : 0 ≤ r0 ∧ r0 < n := ⟨Int.emod_nonneg a (by omega), Int.emod_lt_of_pos a hn_pos⟩
    by_cases hhalf : 2 * r0 ≤ n
    · refine ⟨q0, ?_⟩
      have : a - n * q0 = r0 := by omega
      rw [this, abs_of_nonneg hr0.1]; omega
    · refine ⟨q0 + 1, ?_⟩
      have : a - n * (q0 + 1) = r0 - n := by ring_nf at hdiv ⊢; omega
      rw [this, abs_of_neg (by omega)]; omega
  rcases round_int p.1 with ⟨q1, hq1⟩
  rcases round_int p.2 with ⟨q2, hq2⟩
  set q : ℤ × ℤ := (q1, q2)
  set r := eisSub x (eisMul y q)
  refine ⟨q, r, ?_, ?_⟩
  · dsimp only [r]; unfold eisAdd eisSub; apply Prod.ext <;> ring
  · have hmul : eisMul r (eisConj y) = (p.1 - n * q1, p.2 - n * q2) := by
      unfold r p q n eisMul eisSub eisConj eisNorm; dsimp only; apply Prod.ext <;> ring
    have hnorm_rc : eisNorm (eisMul r (eisConj y)) = eisNorm r * n := by
      rw [eisNorm_mul]
      have : eisNorm (eisConj y) = n := by unfold n eisNorm eisConj; dsimp only; ring
      rw [this]
    set e1 := p.1 - n * q1
    set e2 := p.2 - n * q2
    have he1 : 4 * e1 ^ 2 ≤ n ^ 2 := by
      have h1 : (2 * |e1|) ^ 2 ≤ n ^ 2 := by nlinarith [abs_nonneg e1]
      have hsq : |e1| ^ 2 = e1 ^ 2 := by
        by_cases h0 : 0 ≤ e1
        · rw [abs_of_nonneg h0]
        · rw [abs_of_neg (by omega)]; ring
      nlinarith
    have he2 : 4 * e2 ^ 2 ≤ n ^ 2 := by
      have h1 : (2 * |e2|) ^ 2 ≤ n ^ 2 := by nlinarith [abs_nonneg e2]
      have hsq : |e2| ^ 2 = e2 ^ 2 := by
        by_cases h0 : 0 ≤ e2
        · rw [abs_of_nonneg h0]
        · rw [abs_of_neg (by omega)]; ring
      nlinarith
    have hne : 4 * eisNorm (e1, e2) ≤ 3 * n ^ 2 := by
      unfold eisNorm; dsimp only
      have h2 : (e1 + e2) ^ 2 ≥ 0 := sq_nonneg (e1 + e2)
      have h3 : (e1 - e2) ^ 2 ≥ 0 := sq_nonneg (e1 - e2)
      nlinarith
    have hrn : eisNorm r * n = eisNorm (e1, e2) := by rw [← hnorm_rc, hmul]
    nlinarith

private lemma eisBezout_of_irred (π x : ℤ × ℤ) (hπ : eisIrred π) (hndvd : ¬ eisDvd π x) :
    ∃ s t : ℤ × ℤ, eisAdd (eisMul s π) (eisMul t x) = (1, 0) := by
  have hmin : ∀ m : ℕ, (∃ s t : ℤ × ℤ, eisNorm (eisAdd (eisMul s π) (eisMul t x)) = (m : ℤ) ∧ 0 < m) →
      ∃ s t : ℤ × ℤ, eisNorm (eisAdd (eisMul s π) (eisMul t x)) = 1 := by
    intro m
    refine Nat.strongRecOn m (fun m ih h => ?_)
    rcases h with ⟨s, t, hnorm, hm_pos⟩
    set d := eisAdd (eisMul s π) (eisMul t x)
    have hd_norm : eisNorm d = (m : ℤ) := hnorm
    have hd_ne : d ≠ (0, 0) := fun h0 => by
      have : eisNorm d = 0 := (eisNorm_eq_zero d).mpr h0
      omega
    by_cases h1 : m = 1
    · exact ⟨s, t, by rw [hnorm, h1]; rfl⟩
    · by_cases hdvd_π : eisDvd d π
      · rcases hdvd_π with ⟨q, hq⟩
        rcases hπ.2 d q hq with hd1 | hq1
        · exact ⟨s, t, hd1⟩
        · rcases eisUnit_inv q hq1 with ⟨_, hqinv⟩
          have hd_eq : d = eisMul π (eisConj q) := by
            calc d = eisMul d (1, 0) := (eisMul_one d).symm
              _ = eisMul d (eisMul q (eisConj q)) := by rw [hqinv]
              _ = eisMul (eisMul d q) (eisConj q) := (eisMul_assoc d q (eisConj q)).symm
              _ = eisMul π (eisConj q) := by rw [← hq]
          by_cases hdvd_x : eisDvd d x
          · rcases hdvd_x with ⟨qx, hqx⟩
            exfalso; apply hndvd
            refine ⟨eisMul (eisConj q) qx, ?_⟩
            rw [hqx, hd_eq, eisMul_assoc]
          · rcases eisEuclidDiv x d hd_ne with ⟨q', r', hxr, hr_lt⟩
            have hr_ne : r' ≠ (0, 0) := fun h0 => hdvd_x ⟨q', by
              rw [hxr, h0]; unfold eisAdd; apply Prod.ext <;> ring⟩
            have hr_pos : 0 < eisNorm r' := by
              have := eisNorm_nonneg r'
              have hne : eisNorm r' ≠ 0 := fun h0 => hr_ne ((eisNorm_eq_zero r').mp h0)
              omega
            have hr_comb : r' = eisAdd (eisMul (eisSub (0, 0) (eisMul q' s)) π)
                (eisMul (eisSub (1, 0) (eisMul q' t)) x) := by
              have h1' : r' = eisSub x (eisMul d q') := by
                rw [hxr]; unfold eisAdd eisSub; apply Prod.ext <;> ring
              rw [h1']; dsimp only [d]; unfold eisAdd eisSub eisMul; dsimp only; apply Prod.ext <;> ring
            exact ih (eisNorm r').toNat (by omega)
              ⟨eisSub (0, 0) (eisMul q' s), eisSub (1, 0) (eisMul q' t),
               by rw [← hr_comb]; omega, by omega⟩
      · rcases eisEuclidDiv π d hd_ne with ⟨q', r', hπr, hr_lt⟩
        have hr_ne : r' ≠ (0, 0) := fun h0 => hdvd_π ⟨q', by
          rw [hπr, h0]; unfold eisAdd; apply Prod.ext <;> ring⟩
        have hr_pos : 0 < eisNorm r' := by
          have := eisNorm_nonneg r'
          have hne : eisNorm r' ≠ 0 := fun h0 => hr_ne ((eisNorm_eq_zero r').mp h0)
          omega
        have hr_comb : r' = eisAdd (eisMul (eisSub (1, 0) (eisMul q' s)) π)
            (eisMul (eisSub (0, 0) (eisMul q' t)) x) := by
          have h1' : r' = eisSub π (eisMul d q') := by
            rw [hπr]; unfold eisAdd eisSub; apply Prod.ext <;> ring
          rw [h1']; dsimp only [d]; unfold eisAdd eisSub eisMul; dsimp only; apply Prod.ext <;> ring
        exact ih (eisNorm r').toNat (by omega)
          ⟨eisSub (1, 0) (eisMul q' s), eisSub (0, 0) (eisMul q' t),
           by rw [← hr_comb]; omega, by omega⟩
  have hπ_pos : 0 < eisNorm π := by have := hπ.1; omega
  rcases hmin (eisNorm π).toNat ⟨(1, 0), (0, 0), by
    have : eisAdd (eisMul (1, 0) π) (eisMul (0, 0) x) = π := by
      unfold eisAdd eisMul; apply Prod.ext <;> ring
    rw [this]; omega, by omega⟩ with ⟨s, t, hu⟩
  set u := eisAdd (eisMul s π) (eisMul t x)
  rcases eisUnit_inv u hu with ⟨_, hinv⟩
  refine ⟨eisMul (eisConj u) s, eisMul (eisConj u) t, ?_⟩
  calc eisAdd (eisMul (eisMul (eisConj u) s) π) (eisMul (eisMul (eisConj u) t) x)
      = eisMul (eisConj u) u := by dsimp only [u]; unfold eisAdd eisMul; dsimp only; apply Prod.ext <;> ring
    _ = (1, 0) := by rw [eisMul_comm, hinv]

theorem eisEuclid_lemma (π x y : ℤ × ℤ) (hπ : eisIrred π) (h : eisDvd π (eisMul x y)) :
    eisDvd π x ∨ eisDvd π y := by
  by_cases hx : eisDvd π x
  · exact Or.inl hx
  · right
    rcases eisBezout_of_irred π x hπ hx with ⟨s, t, hst⟩
    rcases h with ⟨q, hq⟩
    refine ⟨eisAdd (eisMul s y) (eisMul t q), ?_⟩
    calc y = eisMul (1, 0) y := (eisOne_mul y).symm
      _ = eisMul (eisAdd (eisMul s π) (eisMul t x)) y := by rw [← hst]
      _ = eisAdd (eisMul (eisMul s π) y) (eisMul t (eisMul x y)) := by
            unfold eisAdd eisMul; dsimp only; apply Prod.ext <;> ring
      _ = eisAdd (eisMul (eisMul s π) y) (eisMul t (eisMul π q)) := by rw [hq]
      _ = eisMul π (eisAdd (eisMul s y) (eisMul t q)) := by
            unfold eisAdd eisMul; dsimp only; apply Prod.ext <;> ring

private lemma eisPermAssoc_length {l1 l2 : List (ℤ × ℤ)} (h : EisPermAssoc l1 l2) :
    l1.length = l2.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap _ _ _ => rfl
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

private lemma eisPermAssoc_refl (l : List (ℤ × ℤ)) : EisPermAssoc l l := by
  induction l with
  | nil => exact EisPermAssoc.nil
  | cons x xs ih => exact EisPermAssoc.cons (eisAssoc_refl x) ih

private lemma eisPermAssoc_move_head (π : ℤ × ℤ) (l : List (ℤ × ℤ)) (hπ : eisIrred π)
    (hl : ∀ q ∈ l, eisIrred q) (hdvd : eisDvd π (eisProd l)) :
    ∃ q l', eisAssoc π q ∧ EisPermAssoc l (q :: l') ∧
      (∀ r ∈ l', eisIrred r) ∧ eisAssoc (eisProd l) (eisMul q (eisProd l')) := by
  induction l with
  | nil =>
    rcases hdvd with ⟨k, hk⟩
    have hn : 1 = eisNorm π * eisNorm k := by
      unfold eisProd at hk
      have := congrArg eisNorm hk
      rw [eisNorm_mul] at this
      have h1 : eisNorm (1, 0) = 1 := by unfold eisNorm; ring
      linarith
    have hπ1 := hπ.1
    have hk0 := eisNorm_nonneg k
    have hcases : eisNorm k = 0 ∨ 1 ≤ eisNorm k := by omega
    rcases hcases with h0 | h1 <;> nlinarith
  | cons a as ih =>
    have ha_ir : eisIrred a := hl a (by simp)
    have has_ir : ∀ q ∈ as, eisIrred q := fun q hq => hl q (by simp [hq])
    rcases eisEuclid_lemma π a (eisProd as) hπ hdvd with hda | hdas
    · rcases hda with ⟨q, hq⟩
      rcases ha_ir.2 π q hq with hπu | hqu
      · exfalso; have := hπ.1; omega
      · refine ⟨a, as, ⟨q, hqu, by rw [hq, eisMul_comm]⟩, eisPermAssoc_refl _, has_ir,
                eisAssoc_refl _⟩
    · rcases ih has_ir hdas with ⟨q, l', hassoc, hperm, hl'_ir, hprod_as⟩
      refine ⟨q, a :: l', hassoc, ?_, ?_, ?_⟩
      · exact EisPermAssoc.trans (EisPermAssoc.cons (eisAssoc_refl a) hperm) (EisPermAssoc.swap a q l')
      · intro r hr
        rcases List.mem_cons.mp hr with rfl | hr'
        · exact ha_ir
        · exact hl'_ir r hr'
      · rcases hprod_as with ⟨u, hu, heq⟩
        refine ⟨u, hu, ?_⟩
        change eisMul q (eisMul a (eisProd l')) = eisMul u (eisMul a (eisProd as))
        calc eisMul q (eisMul a (eisProd l'))
            = eisMul a (eisMul q (eisProd l')) := by unfold eisMul; dsimp only; apply Prod.ext <;> ring
          _ = eisMul a (eisMul u (eisProd as)) := by rw [heq]
          _ = eisMul u (eisMul a (eisProd as)) := by unfold eisMul; dsimp only; apply Prod.ext <;> ring

/-- Full Eisenstein `ℤ[ω]` Unique Prime Factorization Uniqueness Theorem (Completing the UFD
    Characterization of `End(E_b) ≅ ℤ[ω]` for `j = 0` CM Curves). -/
theorem eisenstein_unique_factorization_uniqueness (l1 l2 : List (ℤ × ℤ))
    (h1 : ∀ p ∈ l1, eisIrred p) (h2 : ∀ q ∈ l2, eisIrred q)
    (hprod : eisAssoc (eisProd l1) (eisProd l2)) :
    EisPermAssoc l1 l2 ∧ l1.length = l2.length := by
  have hmain : ∀ l1 l2 : List (ℤ × ℤ),
      (∀ p ∈ l1, eisIrred p) → (∀ q ∈ l2, eisIrred q) →
      eisAssoc (eisProd l1) (eisProd l2) → EisPermAssoc l1 l2 := by
    intro l1
    induction l1 with
    | nil =>
      intro l2 _ h2 hprod
      cases l2 with
      | nil => exact EisPermAssoc.nil
      | cons b bs =>
        exfalso
        rcases hprod with ⟨u, hu, heq⟩
        change eisMul b (eisProd bs) = eisMul u (1, 0) at heq
        have hn := congrArg eisNorm heq
        rw [eisNorm_mul, eisNorm_mul, hu] at hn
        have hb := (h2 b (by simp)).1
        have h1' : eisNorm (1, 0) = 1 := by unfold eisNorm; ring
        have hbs := eisNorm_nonneg (eisProd bs)
        have hcases : eisNorm (eisProd bs) = 0 ∨ 1 ≤ eisNorm (eisProd bs) := by omega
        rcases hcases with h0 | h1 <;> nlinarith
    | cons a as ih =>
      intro l2 h1 h2 hprod
      have ha_ir : eisIrred a := h1 a (by simp)
      have has_ir : ∀ p ∈ as, eisIrred p := fun p hp => h1 p (by simp [hp])
      have hdvd : eisDvd a (eisProd l2) := by
        rcases hprod with ⟨u, _, heq⟩
        refine ⟨eisMul u (eisProd as), ?_⟩
        rw [heq]
        change eisMul u (eisMul a (eisProd as)) = eisMul a (eisMul u (eisProd as))
        unfold eisMul; dsimp only; apply Prod.ext <;> ring
      rcases eisPermAssoc_move_head a l2 ha_ir h2 hdvd with ⟨q, l', haq, hperm2, hl'_ir, hprod2⟩
      have hprod_eq : eisAssoc (eisProd as) (eisProd l') := by
        have h12 : eisAssoc (eisMul a (eisProd as)) (eisMul q (eisProd l')) :=
          eisAssoc_trans hprod hprod2
        rcases h12 with ⟨u, hu, heq⟩
        rcases haq with ⟨v, hv, hqv⟩
        rcases eisUnit_inv v hv with ⟨hcv, hvinv⟩
        have ha_ne : a ≠ (0, 0) := fun h0 => by
          have := (eisNorm_eq_zero a).mpr h0; have := ha_ir.1; omega
        have hcancel : eisMul a (eisMul (eisMul (eisConj v) u) (eisProd as)) =
            eisMul a (eisProd l') := by
          calc eisMul a (eisMul (eisMul (eisConj v) u) (eisProd as))
              = eisMul (eisConj v) (eisMul u (eisMul a (eisProd as))) := by
                  unfold eisMul; dsimp only; apply Prod.ext <;> ring
            _ = eisMul (eisConj v) (eisMul q (eisProd l')) := by rw [← heq]
            _ = eisMul (eisMul (eisConj v) v) (eisMul a (eisProd l')) := by
                  rw [hqv]; unfold eisMul; dsimp only; apply Prod.ext <;> ring
            _ = eisMul a (eisProd l') := by
                  rw [eisMul_comm (eisConj v) v, hvinv, eisOne_mul]
        refine ⟨eisMul (eisConj v) u, by rw [eisNorm_mul, hcv, hu]; ring, ?_⟩
        exact (eisMul_cancel_left a _ _ ha_ne hcancel).symm
      have htail : EisPermAssoc as l' := ih l' has_ir hl'_ir hprod_eq
      have hsymm : ∀ {xs ys : List (ℤ × ℤ)}, EisPermAssoc xs ys → EisPermAssoc ys xs := by
        intro xs ys h
        induction h with
        | nil => exact EisPermAssoc.nil
        | cons hxy _ ih' => exact EisPermAssoc.cons (eisAssoc_symm hxy) ih'
        | swap x y l => exact EisPermAssoc.swap y x l
        | trans _ _ ih1 ih2 => exact EisPermAssoc.trans ih2 ih1
      exact EisPermAssoc.trans (EisPermAssoc.cons haq htail) (hsymm hperm2)
  have hp := hmain l1 l2 h1 h2 hprod
  exact ⟨hp, eisPermAssoc_length hp⟩

end B38F_1
