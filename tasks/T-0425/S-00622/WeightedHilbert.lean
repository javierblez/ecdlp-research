import Mathlib.Algebra.Exact.Basic
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Ideal.Colon
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Tactic.Ring

/-! # Weighted Hilbert series and Gaussian polynomials -/

namespace WeightedHilbert

open Polynomial

noncomputable def gaussian (m c : ℕ) : ℤ[X] :=
  match m, c with
  | 0, _ => 1
  | _ + 1, 0 => 1
  | m + 1, c + 1 => gaussian m (c + 1) + X ^ (m + 1) * gaussian (m + 1) c
termination_by m + c

@[simp] theorem gaussian_zero_left (c : ℕ) : gaussian 0 c = 1 := by rw [gaussian]
@[simp] theorem gaussian_zero_right (m : ℕ) : gaussian m 0 = 1 := by cases m <;> rw [gaussian]

theorem gaussian_step (m c : ℕ) :
    gaussian (m + 1) (c + 1) = gaussian m (c + 1) + X ^ (m + 1) * gaussian (m + 1) c := by
  rw [gaussian]

noncomputable def factors (start : ℕ) : ℕ → ℤ[X]
  | 0 => 1
  | n + 1 => factors start n * (1 - X ^ (start + n))

@[simp] theorem factors_zero (s : ℕ) : factors s 0 = 1 := rfl

theorem factors_push (s n : ℕ) :
    factors s (n + 1) = (1 - X ^ s) * factors (s + 1) n := by
  induction n with
  | zero => simp [factors]
  | succ n ih =>
      change factors s (n + 1) * (1 - X ^ (s + (n + 1))) =
        (1 - X ^ s) * (factors (s + 1) n * (1 - X ^ (s + 1 + n)))
      rw [ih]
      have he : s + (n + 1) = s + 1 + n := by omega
      rw [he]
      ring

theorem gaussian_product (m c : ℕ) :
    factors 1 m * gaussian m c = factors (c + 1) m := by
  induction m generalizing c with
  | zero => simp
  | succ m ihm =>
      induction c with
      | zero => simp
      | succ c ihc =>
          rw [gaussian_step]
          calc
            _ = (1 - X ^ (m + 1)) * (factors 1 m * gaussian m (c + 1)) +
                X ^ (m + 1) * (factors 1 (m + 1) * gaussian (m + 1) c) := by
              simp only [factors, Nat.add_comm 1 m]
              ring
            _ = (1 - X ^ (m + 1)) * factors (c + 1 + 1) m +
                X ^ (m + 1) * ((1 - X ^ (c + 1)) * factors (c + 1 + 1) m) := by
              rw [ihm (c + 1), ihc, factors_push (c + 1) m]
            _ = _ := by
              rw [factors, show c + 1 + 1 + m = (m + 1) + (c + 1) by omega, pow_add]
              ring

theorem gaussian_eval_one (m c : ℕ) :
    (gaussian m c).eval 1 = ((m + c).choose m : ℤ) := by
  induction m generalizing c with
  | zero => simp
  | succ m ihm =>
      induction c with
      | zero => simp
      | succ c ihc =>
          rw [gaussian_step, eval_add, eval_mul, eval_pow, eval_X, one_pow, one_mul, ihm, ihc]
          rw [show m + 1 + (c + 1) = (m + c + 1) + 1 by omega, Nat.choose_succ_succ]
          push_cast
          rw [show m + (c + 1) = m + c + 1 by omega,
            show m + 1 + c = m + c + 1 by omega]

theorem gaussian_coeff_nonneg (m c n : ℕ) : 0 ≤ (gaussian m c).coeff n := by
  induction m generalizing c n with
  | zero => rw [gaussian_zero_left, coeff_one]; split <;> omega
  | succ m ihm =>
      induction c generalizing n with
      | zero => rw [gaussian_zero_right, coeff_one]; split <;> omega
      | succ c ihc =>
          rw [gaussian_step, coeff_add, coeff_X_pow_mul']
          have hm := ihm (c + 1) n
          have hc := ihc (n - (m + 1))
          split <;> omega

theorem gaussian_coeff_high (m c n : ℕ) (hn : m * c < n) :
    (gaussian m c).coeff n = 0 := by
  induction m generalizing c n with
  | zero => simp [coeff_one, show n ≠ 0 by simpa using hn.ne']
  | succ m ihm =>
      induction c generalizing n with
      | zero => simp [coeff_one, show n ≠ 0 by simpa using hn.ne']
      | succ c ihc =>
          rw [gaussian_step, coeff_add, coeff_X_pow_mul']
          have hleft : m * (c + 1) < n := by rw [Nat.succ_mul] at hn; omega
          rw [ihm _ _ hleft, zero_add]
          split
          · apply ihc
            rw [Nat.mul_succ] at hn
            omega
          · rfl

theorem gaussian_coeff_top (m c : ℕ) : (gaussian m c).coeff (m * c) = 1 := by
  induction m generalizing c with
  | zero => simp
  | succ m ihm =>
      induction c with
      | zero => simp
      | succ c ihc =>
          rw [gaussian_step, coeff_add]
          have hleft : m * (c + 1) < (m + 1) * (c + 1) := by
            rw [Nat.succ_mul]
            omega
          rw [gaussian_coeff_high _ _ _ hleft, zero_add, Nat.mul_succ, coeff_X_pow_mul, ihc]

theorem gaussian_coeff_pos (m c n : ℕ) (hn : n ≤ m * c) :
    0 < (gaussian m c).coeff n := by
  induction m generalizing c n with
  | zero =>
      have hn0 : n = 0 := by simpa using hn
      simp [hn0]
  | succ m ihm =>
      induction c generalizing n with
      | zero =>
          have hn0 : n = 0 := by simpa using hn
          simp [hn0]
      | succ c ihc =>
          rw [gaussian_step, coeff_add, coeff_X_pow_mul']
          have hnon := gaussian_coeff_nonneg m (c + 1) n
          by_cases h : n ≤ m * (c + 1)
          · have hp := ihm _ _ h
            split
            · have hp' := gaussian_coeff_nonneg (m + 1) c (n - (m + 1))
              omega
            · omega
          · have hw : m + 1 ≤ n := by
              rw [Nat.mul_succ] at h
              omega
            simp only [hw, ↓reduceIte]
            have hr : n - (m + 1) ≤ (m + 1) * c := by
              rw [Nat.mul_succ] at hn
              omega
            have hp := ihc _ hr
            omega

theorem gaussian_first_zero (m c : ℕ) :
    (gaussian m c).coeff (m * c + 1) = 0 ∧
      ∀ n ≤ m * c, 0 < (gaussian m c).coeff n :=
  ⟨gaussian_coeff_high m c _ (Nat.lt_succ_self _), gaussian_coeff_pos m c⟩

theorem gaussian_coeff_sum (m c : ℕ) :
    (∑ n ∈ Finset.range (m * c + 1), (gaussian m c).coeff n) =
      ((m + c).choose m : ℤ) := by
  have hd : (gaussian m c).natDegree < m * c + 1 :=
    Nat.lt_succ_of_le (natDegree_le_iff_coeff_eq_zero.mpr (gaussian_coeff_high m c))
  rw [← gaussian_eval_one, eval_eq_sum_range' hd]
  simp

theorem exact_finrank {K A B C : Type*} [Field K]
    [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B]
    [AddCommGroup C] [Module K C] [Module.Finite K B]
    (f : A →ₗ[K] B) (g : B →ₗ[K] C)
    (hf : Function.Injective f) (hg : Function.Surjective g) (hex : Function.Exact f g) :
    Module.finrank K B = Module.finrank K A + Module.finrank K C := by
  have hr := g.finrank_range_add_finrank_ker
  have hfRank := (LinearEquiv.ofInjective f hf).finrank_eq
  rw [LinearMap.range_eq_top.mpr hg, finrank_top, hex.linearMap_ker_eq, ← hfRank] at hr
  omega

theorem quotient_by_linear_image_finrank {K U V : Type*} [Field K]
    [AddCommGroup U] [Module K U] [AddCommGroup V] [Module K V] [Module.Finite K V]
    (u : U →ₗ[K] V) (I : Submodule K V) :
    Module.finrank K (V ⧸ I) =
      Module.finrank K (U ⧸ I.comap u) +
        Module.finrank K ((V ⧸ I) ⧸ LinearMap.range (I.mkQ.comp u)) := by
  let p := I.mkQ.comp u
  have hk : LinearMap.ker p = I.comap u := by
    rw [show p = I.mkQ.comp u from rfl, LinearMap.ker_comp, Submodule.ker_mkQ]
  let f := (I.comap u).liftQ p hk.ge
  let g := (LinearMap.range p).mkQ
  have hf : Function.Injective f :=
    LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot' _ _ hk.symm)
  have hg : Function.Surjective g := Submodule.mkQ_surjective _
  have hex : Function.Exact f g := by
    rw [LinearMap.exact_iff]
    change LinearMap.ker (LinearMap.range p).mkQ = LinearMap.range ((I.comap u).liftQ p hk.ge)
    rw [Submodule.ker_mkQ, Submodule.range_liftQ]
  exact exact_finrank f g hf hg hex

noncomputable def hilbertSeries (K : Type*) [Field K] (V : ℕ → Type*)
    [∀ n, AddCommGroup (V n)] [∀ n, Module K (V n)] : PowerSeries ℤ :=
  PowerSeries.mk (fun n => (Module.finrank K (V n) : ℤ))

theorem hilbertSeries_congr {K : Type*} [Field K] {A B : ℕ → Type*}
    [∀ n, AddCommGroup (A n)] [∀ n, Module K (A n)]
    [∀ n, AddCommGroup (B n)] [∀ n, Module K (B n)]
    (e : ∀ n, A n ≃ₗ[K] B n) : hilbertSeries K A = hilbertSeries K B := by
  apply PowerSeries.ext
  intro n
  simp only [hilbertSeries, PowerSeries.coeff_mk, (e n).finrank_eq]

theorem shifted_hilbert_exact {K : Type*} [Field K] {A B C : ℕ → Type*}
    [∀ n, AddCommGroup (A n)] [∀ n, Module K (A n)]
    [∀ n, AddCommGroup (B n)] [∀ n, Module K (B n)]
    [∀ n, AddCommGroup (C n)] [∀ n, Module K (C n)]
    [∀ n, Module.Finite K (B n)] (w : ℕ)
    (f : ∀ n, A n →ₗ[K] B (n + w)) (g : ∀ n, B n →ₗ[K] C n)
    (hf : ∀ n, Function.Injective (f n)) (hg : ∀ n, Function.Surjective (g n))
    (hex : ∀ n, Function.Exact (f n) (g (n + w)))
    (hlow : ∀ n, n < w → Function.Injective (g n)) :
    hilbertSeries K C = hilbertSeries K B - PowerSeries.X ^ w * hilbertSeries K A := by
  apply PowerSeries.ext
  intro n
  rw [map_sub, PowerSeries.coeff_X_pow_mul']
  by_cases hn : w ≤ n
  · simp only [hn, ↓reduceIte, hilbertSeries, PowerSeries.coeff_mk]
    have he := Nat.sub_add_cancel hn
    have hr := exact_finrank (f (n - w)) (g (n - w + w)) (hf _) (hg _) (hex _)
    rw [he] at hr
    omega
  · simp only [hn, ↓reduceIte, sub_zero, hilbertSeries, PowerSeries.coeff_mk]
    have hbij := LinearEquiv.ofBijective (g n) ⟨hlow n (Nat.lt_of_not_ge hn), hg n⟩
    rw [hbij.finrank_eq]

theorem homogeneous_nonzero_divisor_series {K : Type*} [Field K] {A C : ℕ → Type*}
    [∀ n, AddCommGroup (A n)] [∀ n, Module K (A n)]
    [∀ n, AddCommGroup (C n)] [∀ n, Module K (C n)]
    [∀ n, Module.Finite K (A n)] (w : ℕ)
    (multiply : ∀ n, A n →ₗ[K] A (n + w)) (project : ∀ n, A n →ₗ[K] C n)
    (hi : ∀ n, Function.Injective (multiply n)) (hs : ∀ n, Function.Surjective (project n))
    (hex : ∀ n, Function.Exact (multiply n) (project (n + w)))
    (hlow : ∀ n, n < w → Function.Injective (project n)) :
    hilbertSeries K C = (1 - PowerSeries.X ^ w) * hilbertSeries K A := by
  rw [shifted_hilbert_exact w multiply project hi hs hex hlow]
  ring

noncomputable def geometricWeight (w : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk (fun n => if w ∣ n then 1 else 0)

theorem geometricWeight_inverse (w : ℕ) (hw : 0 < w) :
    (1 - PowerSeries.X ^ w) * geometricWeight w = 1 := by
  apply PowerSeries.ext
  intro n
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_X_pow_mul',
    PowerSeries.coeff_one]
  simp only [geometricWeight, PowerSeries.coeff_mk]
  by_cases hn : w ≤ n
  · have hn0 : n ≠ 0 := by omega
    have hid : w ∣ n ↔ w ∣ n - w := by
      constructor
      · intro hh
        exact Nat.dvd_sub hh (dvd_refl w)
      · intro hh
        simpa only [Nat.sub_add_cancel hn] using Nat.dvd_add hh (dvd_refl w)
    by_cases hd : w ∣ n
    · have hsmall := hid.mp hd
      simp [hn, hn0, hd, hsmall]
    · have hsmall : ¬ w ∣ n - w := fun ha => hd (hid.mpr ha)
      simp [hn, hn0, hd, hsmall]
  · by_cases hz : n = 0
    · subst n
      simp [hn]
    · have hnot : ¬ w ∣ n := fun h => hn (Nat.le_of_dvd (Nat.pos_of_ne_zero hz) h)
      simp [hn, hz, hnot]

noncomputable def ambientSeries : ℕ → PowerSeries ℤ
  | 0 => 1
  | n + 1 => ambientSeries n * geometricWeight (n + 1)

def vectorWeight {m : ℕ} (a : Fin m → ℕ) : ℕ := ∑ i, (i.val + 1) * a i

abbrev WeightVector (m n : ℕ) := {a : Fin m → ℕ // vectorWeight a = n}
abbrev WeightExponent (w n : ℕ) := {e : ℕ // w * e = n}

theorem vectorWeight_snoc {m : ℕ} (a : Fin m → ℕ) (e : ℕ) :
    vectorWeight (Fin.snoc a e) = vectorWeight a + (m + 1) * e := by
  unfold vectorWeight
  rw [Fin.sum_univ_castSucc]
  simp

instance finite_weightVector (m n : ℕ) : Finite (WeightVector m n) := by
  have hbound (a : WeightVector m n) (i : Fin m) : a.val i < n + 1 := by
    have hle : (i.val + 1) * a.val i ≤ vectorWeight a.val :=
      Finset.single_le_sum (f := fun j : Fin m => (j.val + 1) * a.val j)
        (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
    have hmul : a.val i ≤ (i.val + 1) * a.val i :=
      Nat.le_mul_of_pos_left _ (show 0 < i.val + 1 by omega)
    rw [a.property] at hle
    omega
  let f (a : WeightVector m n) (i : Fin m) : Fin (n + 1) := ⟨a.val i, hbound a i⟩
  apply Finite.of_injective f
  intro a b hab
  apply Subtype.ext
  funext i
  exact congrArg (fun z : Fin m → Fin (n + 1) => (z i).val) hab

instance finite_weightExponent (w n : ℕ) [NeZero w] : Finite (WeightExponent w n) := by
  have hw : 0 < w := Nat.pos_of_ne_zero (NeZero.ne w)
  let f (e : WeightExponent w n) : Fin (n + 1) :=
    ⟨e, by
      have h := Nat.le_mul_of_pos_left e.val hw
      rw [e.property] at h
      omega⟩
  apply Finite.of_injective f
  intro a b hab
  exact Subtype.ext (congrArg Fin.val hab)

theorem card_weightExponent (w n : ℕ) [NeZero w] :
    (Nat.card (WeightExponent w n) : ℤ) = if w ∣ n then 1 else 0 := by
  classical
  have hw : 0 < w := Nat.pos_of_ne_zero (NeZero.ne w)
  by_cases hd : w ∣ n
  · obtain ⟨e, he⟩ := hd
    let e₀ : WeightExponent w n := ⟨e, he.symm⟩
    let _ : Unique (WeightExponent w n) := {
      default := e₀
      uniq := fun a => Subtype.ext (Nat.eq_of_mul_eq_mul_left hw (a.property.trans he))
    }
    simp [show w ∣ n from ⟨e, he⟩]
  · let _ : IsEmpty (WeightExponent w n) := ⟨fun a => hd ⟨a, a.property.symm⟩⟩
    simp [hd]

private theorem split_pair_heq {m w l r l' r' : ℕ}
    (hl : l = l') (hr : r = r') (a : WeightVector m l) (b : WeightExponent w r)
    (a' : WeightVector m l') (b' : WeightExponent w r')
    (ha : a.val = a'.val) (hb : b.val = b'.val) : HEq (a, b) (a', b') := by
  subst l'
  subst r'
  exact heq_of_eq (Prod.ext (Subtype.ext ha) (Subtype.ext hb))

noncomputable def weightVectorSplit (m n : ℕ) :
    WeightVector (m + 1) n ≃
      Σ p : ↑(Finset.antidiagonal n),
        WeightVector m p.val.1 × WeightExponent (m + 1) p.val.2 where
  toFun a := by
    let v (i : Fin m) := a.val i.castSucc
    let e := a.val (Fin.last m)
    have hsnoc : Fin.snoc v e = a.val := by
      funext i
      refine Fin.lastCases ?_ ?_ i
      · simp [e]
      · intro j
        simp [v]
    have hdegree : vectorWeight v + (m + 1) * e = n := by
      rw [← vectorWeight_snoc, hsnoc, a.property]
    exact ⟨⟨(vectorWeight v, (m + 1) * e), Finset.mem_antidiagonal.mpr hdegree⟩,
      ⟨v, rfl⟩, ⟨e, rfl⟩⟩
  invFun a := by
    refine ⟨Fin.snoc a.2.1.val a.2.2.val, ?_⟩
    rw [vectorWeight_snoc, a.2.1.property, a.2.2.property]
    exact Finset.mem_antidiagonal.mp a.1.property
  left_inv a := by
    apply Subtype.ext
    funext i
    refine Fin.lastCases ?_ ?_ i
    · simp
    · intro j; simp
  right_inv a := by
    obtain ⟨⟨⟨l, r⟩, hp⟩, ⟨v, hv⟩, ⟨e, he⟩⟩ := a
    dsimp at hv he
    subst l
    subst r
    have hsplit : (fun i : Fin m => (Fin.snoc (α := fun _ => ℕ) v e) i.castSucc) = v := by
      funext i; simp
    have hlast : (Fin.snoc (α := fun _ => ℕ) v e) (Fin.last m) = e := by simp
    have hleft := congrArg vectorWeight hsplit
    have hright := congrArg ((m + 1) * ·) hlast
    refine Sigma.ext ?_ ?_
    · exact Subtype.ext (Prod.ext hleft hright)
    · exact split_pair_heq hleft hright _ _ _ _ hsplit hlast

theorem ambient_coeff_weightVector (m n : ℕ) :
    PowerSeries.coeff n (ambientSeries m) = (Nat.card (WeightVector m n) : ℤ) := by
  classical
  induction m generalizing n with
  | zero =>
      rw [ambientSeries, PowerSeries.coeff_one]
      by_cases hn : n = 0
      · subst n
        let _ : Unique (WeightVector 0 0) := {
          default := ⟨fun i => Fin.elim0 i, by simp [vectorWeight]⟩
          uniq := fun a => Subtype.ext (funext fun i => Fin.elim0 i)
        }
        simp
      · let _ : IsEmpty (WeightVector 0 n) := ⟨fun a => hn (by simpa [vectorWeight] using a.property.symm)⟩
        simp [hn]
  | succ m ih =>
      rw [ambientSeries, PowerSeries.coeff_mul, Nat.card_congr (weightVectorSplit m n), Nat.card_sigma]
      rw [← Finset.sum_attach]
      push_cast
      apply Finset.sum_congr rfl
      intro a _
      rw [ih, geometricWeight, PowerSeries.coeff_mk, Nat.card_prod, Nat.cast_mul, card_weightExponent]

theorem mvPolynomial_hilbert_ambient (K : Type*) [Field K] (m : ℕ) :
    hilbertSeries K (fun n =>
      MvPolynomial.weightedHomogeneousSubmodule K (fun i : Fin m => i.val + 1) n) =
        ambientSeries m := by
  apply PowerSeries.ext
  intro n
  rw [hilbertSeries, PowerSeries.coeff_mk, ambient_coeff_weightVector]
  congr 1
  let w (i : Fin m) : ℕ := i.val + 1
  change Module.finrank K (MvPolynomial.weightedHomogeneousSubmodule K w n) =
    Nat.card (WeightVector m n)
  rw [MvPolynomial.weightedHomogeneousSubmodule_eq_finsupp_supported]
  change Module.finrank K (MvPolynomial.restrictSupport K {a | Finsupp.weight w a = n}) =
    Nat.card (WeightVector m n)
  rw [Module.finrank_eq_nat_card_basis (MvPolynomial.basisRestrictSupport K _)]
  apply Nat.card_congr
  apply Finsupp.equivFunOnFinite.subtypeEquiv
  intro a
  have he : Finsupp.weight w a = vectorWeight (Finsupp.equivFunOnFinite a) := by
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)]
    simp [vectorWeight, w, mul_comm]
  exact iff_of_eq (congrArg (· = n) he)


theorem ambientSeries_inverse (m : ℕ) :
    (factors 1 m : PowerSeries ℤ) * ambientSeries m = 1 := by
  induction m with
  | zero => simp [ambientSeries]
  | succ m ih =>
      simp only [factors, Polynomial.coe_mul, Polynomial.coe_sub, Polynomial.coe_one,
        Polynomial.coe_pow, Polynomial.coe_X, Nat.add_comm 1 m, ambientSeries]
      calc
        _ = ((factors 1 m : PowerSeries ℤ) * ambientSeries m) *
            ((1 - PowerSeries.X ^ (m + 1)) * geometricWeight (m + 1)) := by ring
        _ = 1 := by rw [ih, geometricWeight_inverse _ (Nat.zero_lt_succ _), one_mul]

theorem weighted_quotient_product (first m : ℕ) (H : ℕ → PowerSeries ℤ)
    (hstep : ∀ j < m, H (j + 1) = (1 - PowerSeries.X ^ (first + j)) * H j) :
    H m = (factors first m : PowerSeries ℤ) * H 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
      rw [hstep m (Nat.lt_succ_self m),
        ih (fun j hj => hstep j (Nat.lt_succ_of_lt hj))]
      simp only [factors, Polynomial.coe_mul, Polynomial.coe_sub, Polynomial.coe_one,
        Polynomial.coe_pow, Polynomial.coe_X]
      ring

theorem weighted_quotient_gaussian (m c : ℕ) (H : ℕ → PowerSeries ℤ)
    (hbase : H 0 = ambientSeries m)
    (hstep : ∀ j < m, H (j + 1) = (1 - PowerSeries.X ^ (c + 1 + j)) * H j) :
    H m = (gaussian m c : PowerSeries ℤ) := by
  have hp := congrArg (fun p : ℤ[X] => (p : PowerSeries ℤ)) (gaussian_product m c)
  simp only [Polynomial.coe_mul] at hp
  rw [weighted_quotient_product (c + 1) m H hstep, hbase, ← hp]
  calc
    _ = (gaussian m c : PowerSeries ℤ) * ((factors 1 m : PowerSeries ℤ) * ambientSeries m) := by ring
    _ = _ := by rw [ambientSeries_inverse, mul_one]

theorem graded_regular_quotient_gaussian {K : Type*} [Field K] (m c : ℕ)
    (V : ℕ → ℕ → Type*)
    [∀ j n, AddCommGroup (V j n)] [∀ j n, Module K (V j n)]
    [∀ j n, Module.Finite K (V j n)]
    (e : ∀ n, V 0 n ≃ₗ[K]
      MvPolynomial.weightedHomogeneousSubmodule K (fun i : Fin m => i.val + 1) n)
    (u : ∀ j n, V j n →ₗ[K] V j (n + (c + 1 + j)))
    (p : ∀ j n, V j n →ₗ[K] V (j + 1) n)
    (hinj : ∀ j < m, ∀ n, Function.Injective (u j n))
    (hsurj : ∀ j < m, ∀ n, Function.Surjective (p j n))
    (hex : ∀ j < m, ∀ n, Function.Exact (u j n) (p j (n + (c + 1 + j))))
    (hlow : ∀ j < m, ∀ n < c + 1 + j, Function.Injective (p j n)) :
    hilbertSeries K (V m) = (gaussian m c : PowerSeries ℤ) := by
  apply weighted_quotient_gaussian m c (fun j => hilbertSeries K (V j))
  · exact (hilbertSeries_congr e).trans (mvPolynomial_hilbert_ambient K m)
  · intro j hj
    exact homogeneous_nonzero_divisor_series (c + 1 + j) (u j) (p j)
      (hinj j hj) (hsurj j hj) (hex j hj) (hlow j hj)

noncomputable def colonSeries (m c q : ℕ) : PowerSeries ℤ :=
  if q ≤ c then (gaussian m (c - q) : PowerSeries ℤ) else 0

noncomputable def powerQuotientSeries (m c q : ℕ) : PowerSeries ℤ :=
  (gaussian m c : PowerSeries ℤ) - PowerSeries.X ^ (m * q) * colonSeries m c q

theorem power_quotient_unsaturated (m c q : ℕ) (hq : q ≤ c) :
    powerQuotientSeries m c q =
      (gaussian m c : PowerSeries ℤ) - PowerSeries.X ^ (m * q) * (gaussian m (c - q) : PowerSeries ℤ) := by
  simp [powerQuotientSeries, colonSeries, hq]

theorem power_quotient_zero (m c : ℕ) : powerQuotientSeries m c 0 = 0 := by
  simp [powerQuotientSeries, colonSeries]

theorem power_quotient_saturated (m c q : ℕ) (hq : c < q) :
    powerQuotientSeries m c q = (gaussian m c : PowerSeries ℤ) := by
  simp [powerQuotientSeries, colonSeries, Nat.not_le.mpr hq]

theorem first_power_quotient (m c : ℕ) :
    powerQuotientSeries (m + 1) c 1 = (gaussian m c : PowerSeries ℤ) := by
  cases c with
  | zero => rw [power_quotient_saturated _ _ _ Nat.zero_lt_one]; simp
  | succ c =>
      have h : 1 ≤ c + 1 := Nat.succ_pos _
      rw [power_quotient_unsaturated _ _ _ h, Nat.mul_one, Nat.add_sub_cancel,
        gaussian_step]
      simp only [Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X]
      ring

theorem power_quotient_from_graded_exact {K : Type*} [Field K] {A B C : ℕ → Type*}
    [∀ n, AddCommGroup (A n)] [∀ n, Module K (A n)]
    [∀ n, AddCommGroup (B n)] [∀ n, Module K (B n)]
    [∀ n, AddCommGroup (C n)] [∀ n, Module K (C n)]
    [∀ n, Module.Finite K (B n)] (m c q : ℕ)
    (f : ∀ n, A n →ₗ[K] B (n + m * q)) (g : ∀ n, B n →ₗ[K] C n)
    (hf : ∀ n, Function.Injective (f n)) (hg : ∀ n, Function.Surjective (g n))
    (hex : ∀ n, Function.Exact (f n) (g (n + m * q)))
    (hlow : ∀ n, n < m * q → Function.Injective (g n))
    (hB : hilbertSeries K B = (gaussian m c : PowerSeries ℤ))
    (hA : hilbertSeries K A = colonSeries m c q) :
    hilbertSeries K C = powerQuotientSeries m c q := by
  rw [shifted_hilbert_exact (m * q) f g hf hg hex hlow, hB, hA, powerQuotientSeries]

theorem hilbertSeries_zero_of_subsingleton {K : Type*} [Field K] {A : ℕ → Type*}
    [∀ n, AddCommGroup (A n)] [∀ n, Module K (A n)]
    (h : ∀ n, Subsingleton (A n)) : hilbertSeries K A = 0 := by
  apply PowerSeries.ext
  intro n
  let _ := h n
  have hrank : Module.finrank K (A n) = 0 := Module.finrank_zero_of_subsingleton
  simp [hilbertSeries, hrank]

theorem power_quotient_from_colon_components {K : Type*} [Field K] {R : Type*}
    [CommRing R] (Q : Ideal R → ℕ → Type*)
    [∀ I n, AddCommGroup (Q I n)] [∀ I n, Module K (Q I n)]
    [∀ I n, Module.Finite K (Q I n)] (I : ℕ → Ideal R) (u : R) (m c q : ℕ) :
    let J := (I c).colon ({u ^ q} : Set R)
    let T := I c ⊔ Ideal.span {u ^ q}
    ∀ (f : ∀ n, Q J n →ₗ[K] Q (I c) (n + m * q))
      (g : ∀ n, Q (I c) n →ₗ[K] Q T n),
      (∀ n, Function.Injective (f n)) →
      (∀ n, Function.Surjective (g n)) →
      (∀ n, Function.Exact (f n) (g (n + m * q))) →
      (∀ n, n < m * q → Function.Injective (g n)) →
      (∀ b ≤ c, hilbertSeries K (Q (I b)) = (gaussian m b : PowerSeries ℤ)) →
      (J = if q ≤ c then I (c - q) else ⊤) →
      (∀ n, Subsingleton (Q ⊤ n)) →
      hilbertSeries K (Q T) = powerQuotientSeries m c q := by
  dsimp only
  intro f g hf hg hex hlow hH hcolon hunit
  have hA : hilbertSeries K (Q ((I c).colon ({u ^ q} : Set R))) = colonSeries m c q := by
    by_cases hq : q ≤ c
    · have hJ : (I c).colon ({u ^ q} : Set R) = I (c - q) :=
        hcolon.trans (by simp [hq])
      have he := (congrArg (fun J : Ideal R => hilbertSeries K (Q J)) hJ).trans
        (hH (c - q) (Nat.sub_le c q))
      simpa only [colonSeries, hq, ↓reduceIte] using he
    · have hJ : (I c).colon ({u ^ q} : Set R) = ⊤ := hcolon.trans (by simp [hq])
      have he := (congrArg (fun J : Ideal R => hilbertSeries K (Q J)) hJ).trans
        (hilbertSeries_zero_of_subsingleton hunit)
      simpa only [colonSeries, hq, ↓reduceIte] using he
  exact power_quotient_from_graded_exact m c q f g hf hg hex hlow (hH c le_rfl) hA

end WeightedHilbert
