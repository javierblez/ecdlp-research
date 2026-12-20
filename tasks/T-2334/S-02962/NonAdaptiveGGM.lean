import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic
namespace NonAdaptiveGGM
open scoped BigOperators
open Equiv Finset Real

/-! Part 1 -/
lemma ml {a b c : ℝ} (h : a <= b) (hc : 0 <= c) : c * a <= c * b := mul_le_mul_of_nonneg_left h hc
lemma mr {a b c : ℝ} (h : a <= b) (hc : 0 <= c) : a * c <= b * c := mul_le_mul_of_nonneg_right h hc
lemma dr {a b c : ℝ} (h : a <= b) (hc : 0 <= c) : a / c <= b / c := div_le_div_of_nonneg_right h hc
lemma nm {X : Type*} {s : Finset X} {a b : X} (ha : a ∈ s) (hb : b ∉ s) : a ≠ b := fun h => hb (h ▸ ha)
lemma sc {I : Type*} {s : Finset I} {c : ℝ} : ∑ _ ∈ s, c = (s.card : ℝ) * c := by rw [sum_const, nsmul_eq_mul]
lemma ssub {I : Type*} {s : Finset I} {f g : I -> ℝ} : ∑ i ∈ s, (f i - g i) = (∑ i ∈ s, f i) - ∑ i ∈ s, g i := by rw [sum_sub_distrib]
lemma scon {I : Type*} {s : Finset I} {f g : I -> ℝ} (h : ∀ i ∈ s, f i = g i) : ∑ i ∈ s, f i = ∑ i ∈ s, g i := sum_congr rfl h
lemma mf {I : Type*} {s : Finset I} {p : I -> Prop} [DecidablePred p] {x : I} : x ∈ s.filter p ↔ x ∈ s /\ p x := mem_filter
lemma sle {I : Type*} {s : Finset I} {f g : I -> ℝ} (h : ∀ i ∈ s, f i <= g i) : ∑ i ∈ s, f i <= ∑ i ∈ s, g i := sum_le_sum h
lemma mul_log_sub_ge {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : (1 + log x) * (y - x) <= y * log y - x * log x := by
 have h1 := ml (log_le_sub_one_of_pos (div_pos hx hy)) hy.le
 rw [log_div hx.ne' hy.ne'] at h1; linarith [show y * (x / y - 1) = x - y by field_simp [hy.ne']]
lemma mul_log_div_ge_sub {u v : ℝ} (hu : 0 <= u) (hv : 0 < v) : u - v <= u * log (u / v) := by
 rcases eq_or_lt_of_le hu with rfl | hp; · simp; linarith
 · have h1 := ml (log_le_sub_one_of_pos (div_pos hv hp)) hu
   rw [log_div hv.ne' hp.ne'] at h1; rw [log_div hp.ne' hv.ne']
   linarith [show u * (v / u - 1) = v - u by field_simp [hp.ne']]
lemma psi_nonpos {x : ℝ} (h0 : 0 <= x) (h1 : x <= 1) : x * log x - x <= 0 := by
 rcases eq_or_lt_of_le h0 with rfl | hp; · simp
 · have : log x <= 0 := by simpa [log_one] using log_le_log hp h1
   nlinarith
lemma phi_nonneg {u v : ℝ} (hu : 0 < u) (hv : 0 < v) : 0 <= (u - v) * (log u - log v) := by
 rcases le_total u v with h | h
 · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 h) (sub_nonpos.2 (log_le_log hu h))
 · exact mul_nonneg (sub_nonneg.2 h) (sub_nonneg.2 (log_le_log hv h))
lemma phi_lipschitz {m u v : ℝ} (hm : 0 < m) (hu : m <= u) (hv : m <= v) : (u - v) * (log u - log v) <= (u - v) ^ 2 / m := by
 have hs : ∀ a b, m <= b -> b <= a -> (a - b) * (log a - log b) <= (a - b) ^ 2 / m := fun a b hb hba => by
  have hbp := hm.trans_le hb; have hap := hbp.trans_le hba; have h1 := log_le_sub_one_of_pos (div_pos hap hbp)
  rw [log_div hap.ne' hbp.ne', show a / b - 1 = (a - b) / b by field_simp [hbp.ne']] at h1
  linarith [ml (h1.trans (div_le_div_of_nonneg_left (sub_nonneg.2 hba) hm hb)) (sub_nonneg.2 hba), show (a - b) * ((a - b) / m) = (a - b) ^ 2 / m by ring]
 rcases le_total v u with h | h; · exact hs u v hv h
 · linarith [hs v u hu h, show (v - u) ^ 2 / m = (u - v) ^ 2 / m by ring, show (v - u) * (log v - log u) = (u - v) * (log u - log v) by ring]
lemma log_sum_ineq {I : Type*} (s : Finset I) (u v : I -> ℝ) (hu : ∀ i ∈ s, 0 <= u i) (hv : ∀ i ∈ s, 0 < v i) :
    (∑ i ∈ s, u i) * log ((∑ i ∈ s, u i) / ∑ i ∈ s, v i) <= ∑ i ∈ s, u i * log (u i / v i) := by
 set U := ∑ i ∈ s, u i; set V := ∑ i ∈ s, v i
 rcases eq_or_lt_of_le (sum_nonneg hu) with h0 | hU
 · have hz := (sum_eq_zero_iff_of_nonneg hu).1 h0.symm; rw [show U = 0 from h0.symm, sum_eq_zero fun i hi => by rw [hz i hi]; simp]; simp
 · have hV := sum_pos hv (by by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h; simp [h] at hU)
   have hsum := sle fun i hi => show u i * (log (U / V) - log (u i / v i)) <= (U / V) * v i - u i by
    have hvi := hv i hi; rcases eq_or_lt_of_le (hu i hi) with hz | hui; · rw [<- hz]; simp; positivity
    · have h1 := log_le_sub_one_of_pos (div_pos (mul_pos hvi hU) (mul_pos hui hV))
      rw [show log ((v i * U) / (u i * V)) = log (U / V) - log (u i / v i) by rw [log_div (mul_pos hvi hU).ne' (mul_pos hui hV).ne', log_mul hvi.ne' hU.ne', log_mul hui.ne' hV.ne', log_div hU.ne' hV.ne', log_div hui.ne' hvi.ne']; ring] at h1
      have h3 := ml h1 hui.le; rwa [show u i * ((v i * U) / (u i * V) - 1) = (U / V) * v i - u i by field_simp [hui.ne', hV.ne']] at h3
   simp_rw [mul_sub] at hsum; rw [ssub, ssub, <- sum_mul, <- mul_sum, div_mul_cancel₀ U hV.ne', sub_self] at hsum; linarith
lemma phi_sum_le {I : Type*} (s : Finset I) (u v : I -> ℝ) (hs : s.Nonempty) (hu : ∀ i ∈ s, 0 < u i) (hv : ∀ i ∈ s, 0 < v i) :
    ((∑ i ∈ s, u i) - ∑ i ∈ s, v i) * (log (∑ i ∈ s, u i) - log (∑ i ∈ s, v i)) <= ∑ i ∈ s, (u i - v i) * (log (u i) - log (v i)) := by
 have hr : ∀ a b, 0 < a -> 0 < b -> (a - b) * (log a - log b) = a * log (a / b) + b * log (b / a) := fun a b ha hb => by rw [log_div ha.ne' hb.ne', log_div hb.ne' ha.ne']; ring
 rw [hr _ _ (sum_pos hu hs) (sum_pos hv hs)]
 exact (add_le_add (log_sum_ineq s u v (fun i hi => (hu i hi).le) hv) (log_sum_ineq s v u (fun i hi => (hv i hi).le) hu)).trans_eq (by rw [<- sum_add_distrib]; exact scon fun i hi => (hr _ _ (hu i hi) (hv i hi)).symm)
lemma psi_linear_lower (w L : ℝ) (hw : 0 <= w) : L * w <= (w * log w - w) + exp L := by
 rcases eq_or_lt_of_le hw with rfl | hp; · simp; exact (exp_pos L).le
 · have h1 := log_le_sub_one_of_pos (div_pos (exp_pos L) hp); rw [log_div (exp_pos L).ne' hp.ne', log_exp] at h1
   linarith [ml h1 hw, show w * (exp L / w - 1) = exp L - w by field_simp [hp.ne']]
lemma psi_jensen {I : Type*} (s : Finset I) (a w : I -> ℝ) (ha : ∀ i ∈ s, 0 <= a i) (hw : ∀ i ∈ s, 0 <= w i) (hsum : ∑ i ∈ s, a i = 1) :
    (∑ i ∈ s, a i * w i) * log (∑ i ∈ s, a i * w i) - ∑ i ∈ s, a i * w i <= ∑ i ∈ s, a i * (w i * log (w i) - w i) := by
 set W := ∑ i ∈ s, a i * w i
 rcases eq_or_lt_of_le (sum_nonneg fun i hi => mul_nonneg (ha i hi) (hw i hi)) with h0 | hWp
 · have hz := (sum_eq_zero_iff_of_nonneg fun i hi => mul_nonneg (ha i hi) (hw i hi)).1 h0.symm
   rw [show W = 0 from h0.symm, sum_eq_zero fun i hi => by rcases mul_eq_zero.1 (hz i hi) with h | h <;> simp [h]]; simp
 · have hs := sle fun i hi => ml (show (w i - W) * log W + (W * log W - W) <= w i * log (w i) - w i by
     rcases eq_or_lt_of_le (hw i hi) with hz | hp; · rw [<- hz]; simp; linarith
     · linarith [mul_log_sub_ge hWp hp]) (ha i hi)
   rw [scon fun i _ => show a i * ((w i - W) * log W + (W * log W - W)) = (a i * w i) * log W - a i * W by ring, ssub, <- sum_mul, <- sum_mul, hsum] at hs; linarith
lemma mul_log_mix_le {x d : ℝ} (hx : 0 <= x) (hd0 : 0 < d) (hd1 : d < 1) : ((1 - d) * x + d) * log ((1 - d) * x + d) <= (1 - d) * (x * log x) := by
 set y := (1 - d) * x + d; have hy : 0 < y := by nlinarith
 rcases eq_or_lt_of_le hx with rfl | hxp
 · have : log d <= 0 := by simpa [log_one] using log_le_log hd0 hd1.le
   simp only [y, mul_zero, zero_add]; nlinarith
 · have h1 := ml (mul_log_sub_ge hy hxp) (by linarith : 0 <= 1 - d)
   have h2 := ml (mul_log_sub_ge hy one_pos) hd0.le; simp only [log_one, mul_zero, zero_sub] at h2
   linarith [show (1 - d) * ((1 + log y) * (x - y)) + d * ((1 + log y) * (1 - y)) = 0 by dsimp [y]; ring]
lemma kl_event_avg {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I] (E : Finset I) (u v : I -> ℝ)
    (hu : ∀ i, 0 <= u i) (hv : ∀ i, 0 < v i) (hsu : ∑ i, u i = (Fintype.card I : ℝ)) (hsv : ∑ i, v i = (Fintype.card I : ℝ)) :
    let N : ℝ := Fintype.card I; let p := (∑ i ∈ E, u i) / N; let q := (∑ i ∈ E, v i) / N
    p * log (p / q) - p + q <= (∑ i, u i * log (u i / v i)) / N := by
 intro N p q; set U := ∑ i ∈ E, u i; set V := ∑ i ∈ E, v i; have hN : 0 < N := Nat.cast_pos.2 Fintype.card_pos
 have := sum_add_sum_compl E fun i => u i * log (u i / v i); have := log_sum_ineq E u v (fun i _ => hu i) (fun i _ => hv i)
 have h2 := sle fun i (_ : i ∈ Eᶜ) => mul_log_div_ge_sub (hu i) (hv i); rw [ssub] at h2
 have := (sum_add_sum_compl E u).trans hsu; have := (sum_add_sum_compl E v).trans hsv
 rw [show p / q = U / V by
      change (U / N) / (V / N) = U / V; by_cases h : V = 0
      · simp [h]
      · field_simp [hN.ne', h],
     show p * log (U / V) - p + q = (U * log (U / V) - U + V) / N by dsimp [p, q]; ring]
 exact dr (by linarith) hN.le
lemma cont_sum {I X : Type*} [TopologicalSpace X] (s : Finset I) (f : I -> X -> ℝ) (hf : ∀ i ∈ s, Continuous (f i)) : Continuous fun x => ∑ i ∈ s, f i x := by
 classical
 induction s using Finset.induction_on with
 | empty => simp [continuous_const]
 | insert a s ha ih => simp_rw [sum_insert ha]; exact (hf a (mem_insert_self a s)).add (ih fun i hi => hf i (mem_insert_of_mem hi))
lemma exp_one_le_three : exp 1 <= 3 := by
 have h1 := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 5 / 6); have h2 : log ((6 / 5 : ℝ) ^ (6 : ℕ)) <= log 3 := log_le_log (by positivity) (by norm_num)
 rw [log_pow, log_div (by norm_num) (by norm_num)] at h2; rw [log_div (by norm_num) (by norm_num)] at h1
 exact (exp_le_exp.2 (by norm_num at h2; linarith)).trans_eq (exp_log (by norm_num))
lemma sum_avg_part {X : Type*} [DecidableEq X] (U : Finset X) (cl : X -> Finset X)
    (hsub : ∀ p ∈ U, cl p ⊆ U) (hrefl : ∀ p ∈ U, p ∈ cl p)
    (hsym : ∀ p ∈ U, ∀ q ∈ U, p ∈ cl q ↔ q ∈ cl p) (heq : ∀ p ∈ U, ∀ q ∈ cl p, cl q = cl p) (G : X -> ℝ) :
    ∑ q ∈ U, (∑ p ∈ cl q, G p) / ((cl q).card : ℝ) = ∑ q ∈ U, G q := by
 rw [show ∑ q ∈ U, (∑ p ∈ cl q, G p) / ((cl q).card : ℝ) = ∑ q ∈ U, ∑ p ∈ U, if p ∈ cl q then G p / ((cl q).card : ℝ) else 0 from
   scon fun q hq => by rw [sum_div, <- sum_filter]; congr 1; ext p; simp; exact fun h => hsub q hq h, sum_comm]
 refine scon fun p hp => ?_
 rw [<- sum_filter, show U.filter (fun q => p ∈ cl q) = cl p by ext q; simp only [mf]; exact ⟨fun h => (hsym p hp q h.1).1 h.2, fun h => ⟨hsub p hp h, (hsym p hp q (hsub p hp h)).2 h⟩⟩, scon fun q hq => by rw [heq p hp q hq], sc]
 field_simp [(Nat.cast_pos.2 (card_pos.2 ⟨p, hrefl p hp⟩) : (0 : ℝ) < _).ne']

/-! Part 2 -/
section PermShearer
variable {A : Type*} [Fintype A] [DecidableEq A]
abbrev P (A : Type*) := Perm A
noncomputable def avg (g : P A -> ℝ) : ℝ := (∑ s : P A, g s) / (Fintype.card (P A) : ℝ)
noncomputable def sumEnt (f : P A -> ℝ) : ℝ := ∑ s : P A, f s * log (f s)
noncomputable def ent (f : P A -> ℝ) : ℝ := sumEnt f / (Fintype.card (P A) : ℝ)
def fiber (B : Finset A) (s : P A) : Finset (P A) := univ.filter fun t : P A => ∀ a ∈ B, t a = s a
noncomputable def condExp (B : Finset A) (f : P A -> ℝ) (s : P A) : ℝ := (∑ t ∈ fiber B s, f t) / ((fiber B s).card : ℝ)
noncomputable abbrev ce := @condExp
noncomputable def DF (Q : Finset A) (f g : P A -> ℝ) : ℝ := ∑ p ∈ Qᶜ.offDiag, ∑ s : P A, (f s - f (s * swap p.1 p.2)) * g s
noncomputable def lapSum (Q : Finset A) (f : P A -> ℝ) (s : P A) : ℝ := ∑ p ∈ Qᶜ.offDiag, (f s - f (s * swap p.1 p.2))
noncomputable def stepQ (Q : Finset A) (e : ℝ) (f : P A -> ℝ) (s : P A) : ℝ := f s - e * lapSum Q f s
lemma pcard_pos : (0 : ℝ) < (Fintype.card (P A) : ℝ) := Nat.cast_pos.2 Fintype.card_pos
lemma avg_add (f g : P A -> ℝ) : avg (fun s => f s + g s) = avg f + avg g := by simp [avg, sum_add_distrib, add_div]
lemma avg_sub (f g : P A -> ℝ) : avg (fun s => f s - g s) = avg f - avg g := by simp [avg, sub_div]
lemma avg_cmul (c : ℝ) (f : P A -> ℝ) : avg (fun s => c * f s) = c * avg f := by simp [avg, <- mul_sum, mul_div_assoc]
lemma avg_const (c : ℝ) : avg (fun _ : P A => c) = c := by simp [avg, mul_div_cancel_left₀ c pcard_pos.ne']
lemma avg_nonneg {f : P A -> ℝ} (hf : ∀ s, 0 <= f s) : 0 <= avg f := div_nonneg (sum_nonneg fun s _ => hf s) pcard_pos.le
lemma avg_mono {f g : P A -> ℝ} (h : ∀ s, f s <= g s) : avg f <= avg g := dr (sle fun s _ => h s) pcard_pos.le
lemma sw_symm (a b : A) (F : P A -> P A -> ℝ) : ∑ s : P A, F s (s * swap a b) = ∑ s : P A, F (s * swap a b) s :=
 Fintype.sum_equiv ⟨(· * swap a b), (· * swap a b), fun _ => by simp [mul_assoc], fun _ => by simp [mul_assoc]⟩ _ _ fun _ => by simp [mul_assoc]
lemma sw_half (a b : A) (f g : P A -> ℝ) : ∑ s : P A, (f s - f (s * swap a b)) * g s = (1 / 2 : ℝ) * ∑ s : P A, (f s - f (s * swap a b)) * (g s - g (s * swap a b)) := by
 have h2 : 2 * (∑ s : P A, (f s - f (s * swap a b)) * g s) = ∑ s : P A, (f s - f (s * swap a b)) * (g s - g (s * swap a b)) := by
  calc _ = (∑ s, (f s - f (s * swap a b)) * g s) + ∑ s, (f (s * swap a b) - f s) * g (s * swap a b) := by rw [two_mul, <- sw_symm a b fun s t => (f s - f t) * g s]
   _ = _ := by rw [<- sum_add_distrib]; exact scon fun _ _ => by ring
 linarith
lemma DF_symm (Q : Finset A) (f g : P A -> ℝ) : DF Q f g = (1 / 2 : ℝ) * ∑ p ∈ Qᶜ.offDiag, ∑ s : P A, (f s - f (s * swap p.1 p.2)) * (g s - g (s * swap p.1 p.2)) := by
 unfold DF; rw [scon fun p _ => sw_half p.1 p.2 f g, <- mul_sum]
lemma DF_one (Q : Finset A) (f : P A -> ℝ) : DF Q f (fun _ => 1) = 0 := by rw [DF_symm]; simp
lemma sum_lapSum_mul (Q : Finset A) (f g : P A -> ℝ) : ∑ s : P A, lapSum Q f s * g s = DF Q f g := by unfold lapSum DF; simp_rw [sum_mul]; exact sum_comm
lemma mem_fib {B : Finset A} {s t : P A} : t ∈ fiber B s ↔ ∀ a ∈ B, t a = s a := by simp [fiber]
lemma fib_ne (B : Finset A) (s : P A) : (fiber B s).Nonempty := ⟨s, mem_fib.2 fun _ _ => rfl⟩
lemma fib_pos (B : Finset A) (s : P A) : (0 : ℝ) < ((fiber B s).card : ℝ) := Nat.cast_pos.2 (card_pos.2 (fib_ne B s))
lemma fib_eq {B : Finset A} {s t : P A} (h : t ∈ fiber B s) : fiber B t = fiber B s := by
 ext r; simp only [mem_fib]; exact ⟨fun hr a ha => (hr a ha).trans (mem_fib.1 h a ha), fun hr a ha => (hr a ha).trans (mem_fib.1 h a ha).symm⟩
lemma ce_eq {B : Finset A} (f : P A -> ℝ) {s t : P A} (h : t ∈ fiber B s) : ce B f t = ce B f s := by unfold ce condExp; rw [fib_eq h]
lemma ce_ge (B : Finset A) {f : P A -> ℝ} {m : ℝ} (hf : ∀ s, m <= f s) (s : P A) : m <= ce B f s := by
 unfold ce condExp; rw [le_div_iff₀ (fib_pos B s), mul_comm, <- nsmul_eq_mul, <- sum_const]; exact sle fun t _ => hf t
lemma sum_mul_fc (B : Finset A) (f h : P A -> ℝ) (hh : ∀ s t, t ∈ fiber B s -> h t = h s) : ∑ s : P A, f s * h s = ∑ s : P A, ce B f s * h s := by
 symm; rw [show ∑ s : P A, ce B f s * h s = ∑ s ∈ (univ : Finset (P A)), (∑ t ∈ fiber B s, f t * h t) / ((fiber B s).card : ℝ) from
   scon fun s _ => by unfold ce condExp; rw [div_mul_eq_mul_div, sum_mul]; exact congrArg (· / _) (scon fun t ht => by rw [hh s t ht])]
 exact sum_avg_part univ (fiber B) (fun _ _ => subset_univ _) (fun _ _ => mem_fib.2 fun _ _ => rfl)
  (fun _ _ _ _ => by simp only [mem_fib]; exact ⟨fun h a ha => (h a ha).symm, fun h a ha => (h a ha).symm⟩) (fun _ _ _ hq => fib_eq hq) fun t => f t * h t
lemma sum_condExp (B : Finset A) (f : P A -> ℝ) : ∑ s : P A, ce B f s = ∑ s : P A, f s := by simpa using (sum_mul_fc B f (fun _ => 1) fun _ _ _ => rfl).symm
lemma ent_nonneg {f : P A -> ℝ} (hf : ∀ s, 0 <= f s) (hm : avg f = 1) : 0 <= ent f := by
 have h := avg_mono fun s => show f s - 1 <= f s * log (f s) by simpa using mul_log_div_ge_sub (hf s) one_pos
 rw [avg_sub, hm, avg_const, sub_self] at h; exact h
lemma sumEnt_ce_le (B : Finset A) {f : P A -> ℝ} (hf : ∀ s, 0 < f s) : sumEnt (ce B f) <= sumEnt f := by
 have h := sle fun s (_ : s ∈ univ) => show (1 + log (ce B f s)) * (f s - ce B f s) <= f s * log (f s) - ce B f s * log (ce B f s) from mul_log_sub_ge (div_pos (sum_pos (fun t _ => hf t) (fib_ne B s)) (fib_pos B s)) (hf s)
 have hz : ∑ s : P A, (1 + log (ce B f s)) * (f s - ce B f s) = 0 := by
  rw [show ∑ s, (1 + log (ce B f s)) * (f s - ce B f s) = (∑ s, f s * (1 + log (ce B f s))) - ∑ s, ce B f s * (1 + log (ce B f s)) by rw [<- ssub]; exact scon fun _ _ => by ring, sum_mul_fc B f _ fun _ _ ht => by rw [ce_eq f ht], sub_self]
 rw [hz, ssub] at h; unfold sumEnt; linarith
lemma dc1 (B : Finset A) (f : P A -> ℝ) {a b : A} (ha : a ∉ B) (hb : b ∉ B) : ∑ s : P A, (f s - f (s * swap a b)) * log (ce B f s) = 0 := by
 have hi : ∀ s, ce B f (s * swap a b) = ce B f s := fun s => ce_eq f (mem_fib.2 fun x hx => by simp [Perm.mul_apply, swap_apply_of_ne_of_ne (nm hx ha) (nm hx hb)])
 simp_rw [sub_mul]; rw [ssub, sw_symm a b fun s t => f t * log (ce B f s)]; simp_rw [hi]; rw [sub_self]
lemma dc2 (B : Finset A) {f : P A -> ℝ} (hf : ∀ s, 0 < f s) {a b : A} (ha : a ∈ B) (hb : b ∈ B) :
    ∑ s : P A, (f s - f (s * swap a b)) * log (ce B f s) <= (1 / 2 : ℝ) * ∑ s : P A, (f s - f (s * swap a b)) * (log (f s) - log (f (s * swap a b))) := by
 let sw (t : P A) := t * swap a b; let c := ce B f; let F s := fiber B s
 have hsA : ∀ x ∈ B, swap a b x ∈ B := fun x hx => by
  by_cases h1 : x = a
  · subst h1; simpa using hb
  · by_cases h2 : x = b
    · subst h2; simpa using ha
    · simpa [swap_apply_of_ne_of_ne h1 h2] using hx
 have hcm : ∀ s, ce B (fun t => f (sw t)) s = c (sw s) := fun s => by
  have hsb : ∀ g : P A -> ℝ, ∑ t ∈ F s, g (sw t) = ∑ t ∈ F (sw s), g t := fun g =>
   sum_bij (fun t _ => sw t) (fun _ ht => mem_fib.2 fun x hx => by simpa [sw, Perm.mul_apply] using mem_fib.1 ht (swap a b x) (hsA x hx))
    (fun _ _ _ _ h => mul_right_cancel h) (fun r hr => ⟨sw r, mem_fib.2 fun x hx => by simpa [sw, Perm.mul_apply] using mem_fib.1 hr (swap a b x) (hsA x hx), by simp [sw, mul_assoc]⟩) fun _ _ => rfl
  unfold c ce condExp; rw [hsb f]; have hc := hsb fun _ => 1; simp only [sc, mul_one] at hc; rw [hc]
 have hc : ∀ s t, t ∈ F s -> log (c t) = log (c s) := fun _ _ h => congrArg log (ce_eq f h)
 have hr : ∑ s : P A, (f s - f (sw s)) * log (c s) = ∑ s : P A, (c s - c (sw s)) * log (c s) := by
  simp_rw [sub_mul]; rw [ssub, ssub, sum_mul_fc B f _ hc, sum_mul_fc B (fun t => f (sw t)) _ hc]; exact congrArg _ (scon fun s _ => by rw [hcm s])
 rw [show (∑ s : P A, (f s - f (s * swap a b)) * log (ce B f s)) = ∑ s : P A, (c s - c (s * swap a b)) * log (c s) from hr, sw_half]
 refine ml ((sle fun s _ => ?_).trans (sum_condExp B _).le) (by norm_num)
 change (c s - c (sw s)) * (log (c s) - log (c (sw s))) <= ce B (fun t => (f t - f (sw t)) * (log (f t) - log (f (sw t)))) s
 rw [<- hcm s]; unfold c ce condExp; have hcp := fib_pos B s
 rw [log_div (sum_pos (fun t _ => hf t) (fib_ne B s)).ne' hcp.ne', log_div (sum_pos (fun t _ => hf (sw t)) (fib_ne B s)).ne' hcp.ne', sub_sub_sub_cancel_right, <- sub_div, div_mul_eq_mul_div]
 exact dr (phi_sum_le (F s) f (fun t => f (sw t)) (fib_ne B s) (fun t _ => hf t) (fun t _ => hf (sw t))) hcp.le
lemma dc3 (B : Finset A) {f : P A -> ℝ} (hf : ∀ s, 0 < f s) {i : A} (hi : i ∈ B) :
    ∑ j ∈ Bᶜ, ∑ s : P A, (f s - f (s * swap i j)) * log (ce B f s) <= (1 / 2 : ℝ) * ∑ j ∈ Bᶜ, ∑ s : P A, (f s - f (s * swap i j)) * (log (f s) - log (f (s * swap i j))) := by
 rw [scon fun j _ => sw_half i j f fun s => log (ce B f s), <- mul_sum]; refine ml ?_ (by norm_num)
 set U := (univ : Finset (P A)) ×ˢ Bᶜ; let om (s : P A) (j : A) := U.filter fun p => p.1 ∈ fiber B s /\ p.1 p.2 = s j
 let sw (p : P A × A) := p.1 * swap i p.2
 have hL : ∀ (g : P A -> ℝ) s j, j ∈ Bᶜ -> ∑ p ∈ om s j, g p.1 = ∑ t ∈ fiber B s, g t := fun g s j hj =>
  sum_bij (fun p _ => p.1) (fun _ hp => (mf.1 hp).2.1) (fun p1 h1 p2 h2 h => Prod.ext h (p1.1.injective ((mf.1 h1).2.2.trans (h ▸ (mf.1 h2).2.2).symm)))
   (fun t ht => ⟨(t, t.symm (s j)), mf.2 ⟨mem_product.2 ⟨mem_univ _, mem_compl.2 fun hm => by have hE := mem_fib.1 ht _ hm; simp only [apply_symm_apply] at hE; exact mem_compl.1 hj ((s.injective hE) ▸ hm)⟩, ht, by simp⟩, rfl⟩) fun _ _ => rfl
 have hmap : ∀ {s : P A} {j : A}, j ∈ Bᶜ -> ∀ {p : P A × A}, p ∈ om s j -> (sw p, p.2) ∈ om (s * swap i j) j := fun {s j} hj {p} hp => by
  have hp' := mf.1 hp; have hpk := (mem_product.1 hp'.1).2
  refine mf.2 ⟨mem_product.2 ⟨mem_univ _, hpk⟩, mem_fib.2 fun a ha => ?_, by simpa [sw, Perm.mul_apply, swap_apply_right] using mem_fib.1 hp'.2.1 i hi⟩
  by_cases hai : a = i; · subst hai; simpa [sw, Perm.mul_apply, swap_apply_left] using hp'.2.2
  · simpa [sw, Perm.mul_apply, swap_apply_of_ne_of_ne hai (nm ha (mem_compl.1 hpk)), swap_apply_of_ne_of_ne hai (nm ha (mem_compl.1 hj))] using mem_fib.1 hp'.2.1 a ha
 have hR : ∀ (g : P A -> ℝ) s j, j ∈ Bᶜ -> ∑ p ∈ om s j, g (sw p) = ∑ t ∈ fiber B (s * swap i j), g t := fun g s j hj =>
  (sum_bij (fun p _ => (sw p, p.2)) (fun _ hp => hmap hj hp) (fun _ _ _ _ h => Prod.ext (by have := (Prod.mk.inj h).1; dsimp [sw] at this; rw [(Prod.mk.inj h).2] at this; exact mul_right_cancel this) (Prod.mk.inj h).2)
   (fun q hq => ⟨(sw q, q.2), by simpa [sw, mul_assoc] using hmap hj hq, Prod.ext (by simp [sw, mul_assoc]) rfl⟩) fun _ _ => rfl).trans (hL g (s * swap i j) j hj)
 have hfc : ∀ s j, j ∈ Bᶜ -> ((fiber B (s * swap i j)).card : ℝ) = ((fiber B s).card : ℝ) := fun s j hj => by have h1 := (hR (fun _ => 1) s j hj).symm.trans (hL (fun _ => 1) s j hj); simp only [sc, mul_one] at h1; exact h1
 have hrefl : ∀ p ∈ U, p ∈ om p.1 p.2 := fun p hp => mf.2 ⟨hp, mem_fib.2 fun _ _ => rfl, rfl⟩
 have havg := sum_avg_part U (fun q => om q.1 q.2) (fun _ _ => filter_subset _ _) hrefl
   (fun p hp q hq => by simp only [om, mf, hp, hq, true_and, mem_fib]; exact ⟨fun ⟨h1, h2⟩ => ⟨fun a ha => (h1 a ha).symm, h2.symm⟩, fun ⟨h1, h2⟩ => ⟨fun a ha => (h1 a ha).symm, h2.symm⟩⟩)
   (fun _ _ q hq => by have hq' := mf.1 hq; ext r; simp only [om, mf]; exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, by rwa [fib_eq hq'.2.1] at h2, h3.trans hq'.2.2⟩, fun ⟨h1, h2, h3⟩ => ⟨h1, by rwa [fib_eq hq'.2.1], h3.trans hq'.2.2.symm⟩⟩)
 let d1 (q : P A × A) := (f q.1 - f (sw q)) * (log (ce B f q.1) - log (ce B f (sw q)))
 let d2 (q : P A × A) := (f q.1 - f (sw q)) * (log (f q.1) - log (f (sw q)))
 have hr : ∀ G : P A × A -> ℝ, ∑ j ∈ Bᶜ, ∑ s : P A, G (s, j) = ∑ q ∈ U, G q := fun _ => by rw [sum_comm, <- sum_product]
 change ∑ j ∈ Bᶜ, ∑ s : P A, d1 (s, j) <= ∑ j ∈ Bᶜ, ∑ s : P A, d2 (s, j)
 rw [hr d1, hr d2, <- havg d1, <- havg d2]; refine sle fun q hq => dr ?_ (Nat.cast_nonneg _)
 have hqj := (mem_product.1 hq).2; set S := om q.1 q.2; have hSne : S.Nonempty := ⟨q, hrefl q hq⟩
 dsimp [d1, d2]; rw [scon fun p hp => by rw [ce_eq f (mf.1 hp).2.1, ce_eq f (mf.1 (hmap hqj hp)).2.1], <- sum_mul, ssub]
 have hU := sum_pos (fun p (_ : p ∈ S) => hf p.1) hSne; have hV := sum_pos (fun p (_ : p ∈ S) => hf (sw p)) hSne
 rw [show log (ce B f q.1) - log (ce B f (sw q)) = log (∑ p ∈ S, f p.1) - log (∑ p ∈ S, f (sw p)) by
   unfold ce condExp; rw [<- hL f q.1 q.2 hqj, <- hR f q.1 q.2 hqj, hfc q.1 q.2 hqj, log_div hU.ne' (fib_pos B q.1).ne', log_div hV.ne' (fib_pos B q.1).ne', sub_sub_sub_cancel_right]]
 exact phi_sum_le S (fun p => f p.1) (fun p => f (sw p)) hSne (fun p _ => hf p.1) (fun p _ => hf (sw p))
lemma dir_ce_le_Q {Q : Finset A} (S : Finset A) (hSQ : S ⊆ Qᶜ) {f : P A -> ℝ} (hf : ∀ s, 0 < f s) :
    DF Q f (fun s => log (ce (Q ∪ S) f s)) <= (1 / 2 : ℝ) * ∑ p ∈ Qᶜ.offDiag.filter (fun p => p.1 ∈ S \/ p.2 ∈ S), ∑ s : P A, (f s - f (s * swap p.1 p.2)) * (log (f s) - log (f (s * swap p.1 p.2))) := by
 set D := Qᶜ.offDiag; set B := Q ∪ S; set E := D.filter fun p => p.1 ∈ S \/ p.2 ∈ S; set D11 := D.filter fun p => p.1 ∈ S /\ p.2 ∈ S
 have hE : ∀ g : A × A -> ℝ, (∀ a b, g (b, a) = g (a, b)) -> ∑ p ∈ E, g p = (∑ p ∈ D11, g p) + 2 * ∑ i ∈ S, ∑ j ∈ Bᶜ, g (i, j) := fun g hg => by
  let E1 := E.filter fun p => p.1 ∈ S; have h1 := (sum_filter_add_sum_filter_not E (fun p => p.1 ∈ S) g).symm; have h2 := (sum_filter_add_sum_filter_not E1 (fun p => p.2 ∈ S) g).symm
  have h11 : E1.filter (fun p => p.2 ∈ S) = D11 := by ext p; simp [E1, E, D11]; tauto
  have h10 : E1.filter (fun p => p.2 ∉ S) = S ×ˢ Bᶜ := by ext ⟨a, b⟩; simp only [E1, E, D, B, mf, mem_offDiag, mem_product, mem_compl, mem_union, not_or]; exact ⟨fun h => ⟨h.1.2, h.1.1.1.2.1, h.2⟩, fun h => ⟨⟨⟨⟨mem_compl.1 (hSQ h.1), h.2.1, nm h.1 h.2.2⟩, Or.inl h.1⟩, h.1⟩, h.2.2⟩⟩
  have h01 : E.filter (fun p => p.1 ∉ S) = Bᶜ ×ˢ S := by ext ⟨a, b⟩; simp only [E, D, B, mf, mem_offDiag, mem_product, mem_compl, mem_union, not_or]; exact ⟨fun h => ⟨⟨h.1.1.1, h.2⟩, h.1.2.resolve_left h.2⟩, fun h => ⟨⟨⟨h.1.1, mem_compl.1 (hSQ h.2), (nm h.2 h.1.2).symm⟩, Or.inr h.2⟩, h.1.2⟩⟩
  rw [h11, h10, sum_product] at h2; rw [h01, sum_product_right, scon fun _ _ => scon fun _ _ => hg _ _] at h1; linarith
 let gL (p : A × A) := ∑ s : P A, (f s - f (s * swap p.1 p.2)) * log (ce B f s)
 let gR (p : A × A) := ∑ s : P A, (f s - f (s * swap p.1 p.2)) * (log (f s) - log (f (s * swap p.1 p.2)))
 have h00 : DF Q f (fun s => log (ce B f s)) = ∑ p ∈ E, gL p := by
  unfold DF; rw [<- sum_filter_add_sum_filter_not D (fun p => p.1 ∈ S \/ p.2 ∈ S) gL]; convert add_zero _
  exact sum_eq_zero fun p hp => by have h := mf.1 hp; have hd := mem_offDiag.1 h.1; rw [not_or] at h; exact dc1 B f (by simp [B, mem_compl.1 hd.1, h.2.1]) (by simp [B, mem_compl.1 hd.2.1, h.2.2])
 have h11 : ∑ p ∈ D11, gL p <= (1 / 2 : ℝ) * ∑ p ∈ D11, gR p := by rw [mul_sum]; exact sle fun p hp => dc2 B hf (mem_union_right Q (mf.1 hp).2.1) (mem_union_right Q (mf.1 hp).2.2)
 have hS : ∑ i ∈ S, ∑ j ∈ Bᶜ, gL (i, j) <= (1 / 2 : ℝ) * ∑ i ∈ S, ∑ j ∈ Bᶜ, gR (i, j) := by rw [mul_sum]; exact sle fun i hi => dc3 B hf (mem_union_right Q hi)
 rw [h00, hE gL fun _ _ => by dsimp [gL]; rw [swap_comm], hE gR fun _ _ => by dsimp [gR]; rw [swap_comm]]; linarith
lemma dir_family_le_Q {Q : Finset A} {I : Type*} (s : Finset I) (S : I -> Finset A)
    (hSQ : ∀ x ∈ s, S x ⊆ Qᶜ) (d : ℕ) (hd : ∀ a ∈ Qᶜ, (s.filter fun x => a ∈ S x).card <= d) {f : P A -> ℝ} (hf : ∀ u, 0 < f u) :
    ∑ x ∈ s, DF Q f (fun u => log (ce (Q ∪ S x) f u)) <= (2 * d : ℝ) * DF Q f (fun u => log (f u)) := by
 classical
 let D := Qᶜ.offDiag; let gR (p : A × A) := ∑ u : P A, (f u - f (u * swap p.1 p.2)) * (log (f u) - log (f (u * swap p.1 p.2)))
 rw [DF_symm, <- mul_assoc, mul_comm (2 * d : ℝ), mul_assoc]; refine (sle fun x hx => dir_ce_le_Q (S x) (hSQ x hx) hf).trans ?_
 rw [<- mul_sum]; refine ml ?_ (by norm_num)
 calc ∑ x ∈ s, ∑ p ∈ D.filter (fun p => p.1 ∈ S x \/ p.2 ∈ S x), gR p = ∑ p ∈ D, ((s.filter fun x => p.1 ∈ S x \/ p.2 ∈ S x).card : ℝ) * gR p := by
       simp_rw [sum_filter]; rw [sum_comm]; exact scon fun _ _ => by rw [<- sum_filter, sc]
  _ <= ∑ p ∈ D, (2 * d : ℝ) * gR p := sle fun p hp => mr (by
      let F1 := s.filter fun x => p.1 ∈ S x; let F2 := s.filter fun x => p.2 ∈ S x
      have hle : (s.filter fun x => p.1 ∈ S x \/ p.2 ∈ S x).card <= 2 * d := by
       rw [show s.filter (fun x => p.1 ∈ S x \/ p.2 ∈ S x) = F1 ∪ F2 by ext x; simp [F1, F2, and_or_left]]
       have := card_union_le F1 F2; have : F1.card <= d := hd p.1 (mem_offDiag.1 hp).1; have : F2.card <= d := hd p.2 (mem_offDiag.1 hp).2.1; omega
      exact_mod_cast hle) (sum_nonneg fun u _ => phi_nonneg (hf u) (hf _))
  _ = _ := (mul_sum _ _ _).symm
theorem perm_shearer_cond_pos {Q : Finset A} {I : Type*} (s : Finset I) (S : I -> Finset A)
    (hSQ : ∀ x ∈ s, S x ⊆ Qᶜ) (d : ℕ) (hd : ∀ a ∈ Qᶜ, (s.filter fun x => a ∈ S x).card <= d)
    {f : P A -> ℝ} {m : ℝ} (hm : 0 < m) (hf : ∀ u, m <= f u) (hmean : avg f = 1) :
    ∑ x ∈ s, (ent (ce (Q ∪ S x) f) - ent (ce Q f)) <= (2 * d : ℝ) * (ent f - ent (ce Q f)) := by
 let N : ℝ := Fintype.card (P A); let C0 := sumEnt (ce Q f)
 let Dset : Set (P A -> ℝ) := (Set.univ.pi fun _ => Set.Icc m N) ∩ ⋂ u : P A, {g | ce Q g u = ce Q f u}
 have hmemD : ∀ g : P A -> ℝ, (∀ u, m <= g u) -> (∀ u, ce Q g u = ce Q f u) -> g ∈ Dset := fun g hg hce => by
  refine ⟨fun u _ => ⟨hg u, ?_⟩, Set.mem_iInter.2 hce⟩
  rw [<- show ∑ t : P A, g t = N by rw [<- sum_condExp Q g, scon fun t _ => hce t, sum_condExp Q f]; exact (div_eq_one_iff_eq pcard_pos.ne').1 hmean]
  exact single_le_sum (fun t _ => (hm.trans_le (hg t)).le) (mem_univ u)
 have hce0 : ∀ B u, Continuous fun g : P A -> ℝ => ce B g u := fun B u => (cont_sum (fiber B u) (fun t (g : P A -> ℝ) => g t) fun t _ => continuous_apply t).div_const _
 have hcomp : IsCompact Dset := (isCompact_univ_pi fun _ => isCompact_Icc).inter_right (isClosed_iInter fun u => isClosed_eq (hce0 Q u) continuous_const)
 have hε : ∀ ε : ℝ, 0 < ε -> ∑ x ∈ s, (sumEnt (ce (Q ∪ S x) f) - C0) <= (2 * d + ε) * (sumEnt f - C0) := fun ε hε0 => by
  let G (g : P A -> ℝ) := (∑ x ∈ s, (sumEnt (ce (Q ∪ S x) g) - C0)) - (2 * d + ε) * (sumEnt g - C0)
  have hcG : Continuous G := (cont_sum s (fun x g => sumEnt (ce (Q ∪ S x) g) - C0) fun x _ => (cont_sum univ (fun u g => ce (Q ∪ S x) g u * log (ce (Q ∪ S x) g u)) fun u _ => continuous_mul_log.comp (hce0 _ u)).sub continuous_const).sub (continuous_const.mul ((cont_sum univ (fun u (g : P A -> ℝ) => g u * log (g u)) fun u _ => continuous_mul_log.comp (continuous_apply u)).sub continuous_const))
  obtain ⟨g, hgD, hgmax⟩ := hcomp.exists_isMaxOn ⟨f, hmemD f hf fun _ => rfl⟩ hcG.continuousOn
  have hg0 : ∀ u, m <= g u := fun u => (hgD.1 u trivial).1; have hgp : ∀ u, 0 < g u := fun u => hm.trans_le (hg0 u); have hgQ := Set.mem_iInter.1 hgD.2
  let L := lapSum Q g; let S2 := ∑ u : P A, (L u) ^ 2; let D := DF Q g fun u => log (g u); let B := ((2 * d : ℝ) + ε) * S2 / m
  have hB : 0 <= B := div_nonneg (mul_nonneg (by positivity) (sum_nonneg fun _ _ => sq_nonneg _)) hm.le
  have hD0 : D <= 0 := by
   by_contra hDp; push Not at hDp; let Qod := Qᶜ.offDiag; let U := ε * D / (2 * (B + 1)); let e := min (1 / ((Qod.card : ℝ) + 1)) U; let g' := stepQ Q e g
   have h0 : 0 < e := lt_min (by positivity) (div_pos (mul_pos hε0 hDp) (by linarith))
   have h1 : e * (Qod.card : ℝ) <= 1 := (mr (min_le_left _ _) (Nat.cast_nonneg _)).trans (by rw [one_div, inv_mul_le_iff₀ (by positivity)]; linarith)
   have hsp : ∀ u, m <= g' u := fun u => by
    unfold g' stepQ lapSum; rw [ssub, sc]
    have : (Qod.card : ℝ) * m <= ∑ p ∈ Qod, g (u * swap p.1 p.2) := by rw [<- nsmul_eq_mul, <- sum_const]; exact sle fun _ _ => hg0 _
    nlinarith [hg0 u]
   have hce_s : ∀ u, ce Q g' u = ce Q f u := fun u => by
    rw [<- hgQ u]; unfold g' ce condExp stepQ lapSum; congr 1; rw [ssub, <- mul_sum, sum_comm]
    have h0 : ∑ p ∈ Qᶜ.offDiag, ∑ t ∈ fiber Q u, (g t - g (t * swap p.1 p.2)) = 0 := sum_eq_zero fun p hp => by
     have hfx : ∀ t ∈ fiber Q u, t * swap p.1 p.2 ∈ fiber Q u := fun t ht => mem_fib.2 fun a ha => by
      simpa [Perm.mul_apply, swap_apply_of_ne_of_ne (nm ha (mem_compl.1 (mem_offDiag.1 hp).1)) (nm ha (mem_compl.1 (mem_offDiag.1 hp).2.1))] using mem_fib.1 ht a ha
     rw [ssub, show ∑ t ∈ fiber Q u, g (t * swap p.1 p.2) = ∑ t ∈ fiber Q u, g t from sum_bij (fun t _ => t * swap p.1 p.2) hfx (fun _ _ _ _ h => mul_right_cancel h) (fun r hr => ⟨r * swap p.1 p.2, hfx r hr, by simp [mul_assoc]⟩) fun _ _ => rfl, sub_self]
    rw [h0, mul_zero, sub_zero]
   have hge : 0 <= G g - G g' := sub_nonneg.2 (hgmax (hmemD g' hsp hce_s))
   have hL1 : ∀ W : Finset A, sumEnt (ce W g) - sumEnt (ce W g') <= e * DF Q g (fun u => log (ce W g u)) := fun W => by
    let c := ce W g; let c' := ce W g'; let cl := ce W (fun t => e * L t)
    have hle := sle fun u (_ : u ∈ univ) => show c u * log (c u) - c' u * log (c' u) <= cl u * (1 + log (c u)) by
     have hd' : c u - c' u = cl u := by unfold c c' cl g' L ce condExp stepQ; rw [<- sub_div, <- ssub]; congr 1; exact scon fun _ _ => by ring
     linarith [mul_log_sub_ge (hm.trans_le (ce_ge W hg0 u)) (hm.trans_le (ce_ge W hsp u)), show (1 + log (c u)) * (c' u - c u) = -(cl u * (1 + log (c u))) by rw [<- hd']; ring]
    rw [ssub, <- sum_mul_fc W (fun t => e * L t) _ fun _ _ ht => congrArg (fun z => 1 + log z) (ce_eq g ht),
     show ∑ u : P A, e * L u * (1 + log (c u)) = e * (∑ u : P A, L u * 1 + ∑ u : P A, L u * log (c u)) by rw [<- sum_add_distrib, mul_sum]; exact scon fun _ _ => by ring,
     sum_lapSum_mul, sum_lapSum_mul, DF_one, zero_add] at hle; exact hle
   have hL : (∑ x ∈ s, (sumEnt (ce (Q ∪ S x) g) - C0)) - ∑ x ∈ s, (sumEnt (ce (Q ∪ S x) g') - C0) <= e * ((2 * d : ℝ) * D) := by
    rw [<- ssub]; simp_rw [sub_sub_sub_cancel_right]
    exact (sle fun x _ => hL1 (Q ∪ S x)).trans (by rw [<- mul_sum]; exact ml (dir_family_le_Q s S hSQ d hd hgp) h0.le)
   have hR0 : e * D - (e ^ 2 / m) * S2 <= sumEnt g - sumEnt g' := by
    have hle := sle fun u (_ : u ∈ univ) => show e * (L u * 1) + e * (L u * log (g u)) - (e ^ 2 / m) * (L u) ^ 2 <= g u * log (g u) - g' u * log (g' u) by
     have := mul_log_sub_ge (hm.trans_le (hsp u)) (hm.trans_le (hg0 u)); have := phi_lipschitz hm (hg0 u) (hsp u)
     linarith [show (1 + log (g u)) * (g u - g' u) - (g u - g' u) ^ 2 / m = e * (L u * 1) + e * (L u * log (g u)) - (e ^ 2 / m) * (L u) ^ 2 by unfold g' L stepQ; ring]
    rw [ssub, ssub, sum_add_distrib, <- mul_sum, <- mul_sum, <- mul_sum, sum_lapSum_mul, sum_lapSum_mul, DF_one, mul_zero, zero_add] at hle; exact hle
   have hR := ml hR0 (by positivity : (0 : ℝ) <= 2 * d + ε)
   have hle : ε * D <= B * e := le_of_mul_le_mul_left (by dsimp [G] at hge; linarith [show ((2 * d : ℝ) + ε) * (e * D - (e ^ 2 / m) * S2) = e * ((2 * d : ℝ) * D) + e * (ε * D) - e * (B * e) by dsimp [B]; field_simp [hm.ne']]) h0
   have h3 : B * U < ε * D := by dsimp [U]; rw [mul_div_assoc', div_lt_iff₀ (by linarith : (0 : ℝ) < 2 * (B + 1))]; nlinarith [mul_pos hε0 hDp]
   linarith [ml (min_le_right (1 / ((Qod.card : ℝ) + 1)) U) hB]
  have hsw : ∀ (u : P A) a b, a ∈ Qᶜ -> b ∈ Qᶜ -> g (u * swap a b) = g u := fun u a b ha hb => by
   by_cases hab : a = b; · subst hab; rw [swap_self, show Equiv.refl A = 1 from rfl, mul_one]
   · let F (p : A × A) (t : P A) := (g t - g (t * swap p.1 p.2)) * (log (g t) - log (g (t * swap p.1 p.2)))
     have hF : ∀ p t, 0 <= F p t := fun _ t => phi_nonneg (hgp t) (hgp _)
     have hs0 : ∑ p ∈ Qᶜ.offDiag, ∑ t : P A, F p t = 0 := le_antisymm (by rw [show D = _ from DF_symm Q g fun t => log (g t)] at hD0; linarith) (sum_nonneg fun p _ => sum_nonneg fun t _ => hF p t)
     rcases mul_eq_zero.1 ((sum_eq_zero_iff_of_nonneg fun t _ => hF (a, b) t).1 ((sum_eq_zero_iff_of_nonneg fun p _ => sum_nonneg fun t _ => hF p t).1 hs0 (a, b) (mem_offDiag.2 ⟨ha, hb, hab⟩)) u (mem_univ u)) with h | h; · linarith
     · exact log_injOn_pos (hgp (u * swap a b)) (hgp u) (by linarith)
  have hfib_ind : ∀ k (u v : P A), v ∈ fiber Q u -> (univ.filter fun a => u a ≠ v a).card = k -> g v = g u := fun k => Nat.strong_induction_on k fun k ih u v hv hk => by
   let df (p : P A) := univ.filter fun a => p a ≠ v a
   rcases (df u).eq_empty_or_nonempty with h0 | ⟨a, ha⟩
   · rw [show v = u by ext c; by_contra h; have hc : c ∈ df u := mf.2 ⟨mem_univ c, Ne.symm h⟩; rw [h0] at hc; simp at hc]
   · have huv := (mf.1 ha).2; set b := u.symm (v a); have hab : a ≠ b := fun h => huv ((congrArg u h).trans (u.apply_symm_apply (v a)))
     have haQ : a ∈ Qᶜ := mem_compl.2 fun h => huv (mem_fib.1 hv a h).symm
     have hbQ : b ∈ Qᶜ := mem_compl.2 fun h => hab (v.injective (by rw [mem_fib.1 hv b h]; simp [b])).symm
     let u' := u * swap a b
     have hv' : v ∈ fiber Q u' := mem_fib.2 fun q hq => by simpa [u', Perm.mul_apply, swap_apply_of_ne_of_ne (nm hq (mem_compl.1 haQ)) (nm hq (mem_compl.1 hbQ))] using mem_fib.1 hv q hq
     have hk' : (df u').card < k := by
      have hs : df u' ⊆ (df u).erase a := fun c hc => by
       have h1 := (mf.1 hc).2; have hca : c ≠ a := fun h => by subst h; exact h1 (by simp [u', Perm.mul_apply, b])
       refine mem_erase.2 ⟨hca, mf.2 ⟨mem_univ _, fun huc => h1 ?_⟩⟩
       by_cases hcb : c = b; · subst hcb; exact absurd (v.injective (by rw [<- huc]; simp [b])) hab.symm
       · simpa [u', Perm.mul_apply, swap_apply_of_ne_of_ne hca hcb] using huc
      have hle := card_le_card hs; rw [card_erase_of_mem ha] at hle; have hpos := card_pos.2 ⟨a, ha⟩; change (df u).card = k at hk; omega
     rw [ih _ hk' u' v hv' rfl, hsw u a b haQ hbQ]
  have hceB : ∀ B : Finset A, Q ⊆ B -> ce B g = g := fun B hQB => funext fun u => by
   unfold ce condExp; rw [scon fun t ht => hfib_ind _ u t (mem_fib.2 fun q hq => mem_fib.1 ht q (hQB hq)) rfl, sc, mul_div_cancel_left₀ _ (fib_pos B u).ne']
  have hg_eq : g = ce Q f := (hceB Q Subset.rfl).symm.trans (funext hgQ)
  have hGg : G g = 0 := by dsimp [G, C0]; simp_rw [fun x => hceB (Q ∪ S x) subset_union_left]; rw [hg_eq]; simp
  have hmf : G f <= G g := hgmax (hmemD f hf fun _ => rfl); dsimp [G] at hmf hGg; linarith
 have hsum : ∑ x ∈ s, (sumEnt (ce (Q ∪ S x) f) - C0) <= (2 * d : ℝ) * (sumEnt f - C0) := by
  rcases eq_or_lt_of_le (sub_nonneg.2 (sumEnt_ce_le Q fun u => hm.trans_le (hf u))) with h0 | hp
  · have := hε 1 one_pos; rw [<- h0] at this ⊢; linarith
  · refine le_of_forall_pos_le_add fun t ht => ?_
    have h1 := hε (t / (sumEnt f - C0)) (div_pos ht hp)
    have h2 : (2 * (d : ℝ) + t / (sumEnt f - C0)) * (sumEnt f - C0) = 2 * (d : ℝ) * (sumEnt f - C0) + t := by dsimp [C0]; field_simp [hp.ne']
    linarith
 unfold ent; simp_rw [<- sub_div]; rw [<- sum_div, <- mul_div_assoc]; exact dr hsum pcard_pos.le
end PermShearer


/-! Part 3 -/
structure AffineForm (K : Type*) where
 const : K
 slope : K
deriving DecidableEq
def AffineForm.eval {K : Type*} [Ring K] (L : AffineForm K) (x : K) : K := L.const + L.slope * x
structure Algo (r T : ℕ) where
 forms : Fin (T + 2) -> AffineForm (ZMod r)
 form0_eq : forms 0 = ⟨1, 0⟩
 form1_eq : forms 1 = ⟨0, 1⟩
 guess : (Fin (T + 2) -> ZMod r) -> ZMod r
section GGM
variable {r : ℕ} [Fact (Nat.Prime r)]
abbrev PZ (r : ℕ) := Perm (ZMod r)
abbrev F2 (S : ℕ) := Fin (2 ^ S)
def obs {T : ℕ} (A : Algo r T) (s : PZ r) (x : ZMod r) : Fin (T + 2) -> ZMod r := fun i => s ((A.forms i).eval x)
def wins {T : ℕ} (A : Algo r T) (s : PZ r) (x : ZMod r) : Prop := A.guess (obs A s x) = x
instance {T : ℕ} (A : Algo r T) (s : PZ r) (x : ZMod r) : Decidable (wins A s x) := inferInstanceAs (Decidable (A.guess (obs A s x) = x))
def solvedCount {S T : ℕ} (adv : PZ r -> F2 S) (alg : F2 S -> Algo r T) (s : PZ r) : ℕ := (univ.filter fun x : ZMod r => wins (alg (adv s)) s x).card
def totalWins {S T : ℕ} (adv : PZ r -> F2 S) (alg : F2 S -> Algo r T) : ℕ := ∑ s : PZ r, solvedCount adv alg s
noncomputable def successProb {S T : ℕ} (adv : PZ r -> F2 S) (alg : F2 S -> Algo r T) : ℝ := (totalWins adv alg : ℝ) / ((Fintype.card (PZ r) : ℝ) * (r : ℝ))
def collSet {T : ℕ} (A : Algo r T) : Finset (ZMod r) := univ.filter fun x : ZMod r => ∃ i j : Fin (T + 2), i < j /\ A.forms i ≠ A.forms j /\ (A.forms i).eval x = (A.forms j).eval x
def nonCollSet {T : ℕ} (A : Algo r T) : Finset (ZMod r) := (collSet A)ᶜ
def ncWins {T : ℕ} (A : Algo r T) (s : PZ r) : ℕ := ((nonCollSet A).filter fun x => wins A s x).card
noncomputable def nonCollAvgWins {S T : ℕ} (adv : PZ r -> F2 S) (alg : F2 S -> Algo r T) : ℝ := avg fun s : PZ r => (ncWins (alg (adv s)) s : ℝ)
def nonConstIdx {T : ℕ} (A : Algo r T) : Finset (Fin (T + 2)) := univ.filter fun i => (A.forms i).slope ≠ 0
def Q0 {T : ℕ} (A : Algo r T) : Finset (ZMod r) := (univ.filter fun i : Fin (T + 2) => (A.forms i).slope = 0).image fun i => (A.forms i).const
def S1 {T : ℕ} (A : Algo r T) (x : ZMod r) : Finset (ZMod r) := (nonConstIdx A).image fun i => (A.forms i).eval x
lemma hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.2 (Nat.Prime.pos Fact.out)
lemma ncWins_eq {T : ℕ} (A : Algo r T) (s : PZ r) : (ncWins A s : ℝ) = ∑ x ∈ nonCollSet A, if wins A s x then (1 : ℝ) else 0 := by unfold ncWins; rw [card_eq_sum_ones, Nat.cast_sum, sum_filter]; simp
lemma forms_eq_nc {T : ℕ} {A : Algo r T} {x : ZMod r} (hx : x ∈ nonCollSet A) {i j : Fin (T + 2)} (heq : (A.forms i).eval x = (A.forms j).eval x) : A.forms i = A.forms j := by
 by_contra hne; apply mem_compl.1 hx
 rcases lt_trichotomy i j with h | rfl | h; · exact mf.2 ⟨mem_univ _, i, j, h, hne, heq⟩
 · exact (hne rfl).elim
 · exact mf.2 ⟨mem_univ _, j, i, h, Ne.symm hne, heq.symm⟩
lemma collSet_card_le {T : ℕ} (A : Algo r T) : (collSet A).card <= Nat.choose (T + 2) 2 := by
 let ps := (univ : Finset (Fin (T + 2) × Fin (T + 2))).filter fun p => p.1 < p.2
 let sol (p : Fin (T + 2) × Fin (T + 2)) := univ.filter fun x : ZMod r => A.forms p.1 ≠ A.forms p.2 /\ (A.forms p.1).eval x = (A.forms p.2).eval x
 have hsub : collSet A ⊆ ps.biUnion sol := fun x hx => by obtain ⟨i, j, hij, hne, heq⟩ := (mf.1 hx).2; exact mem_biUnion.2 ⟨(i, j), mf.2 ⟨mem_univ _, hij⟩, mf.2 ⟨mem_univ _, hne, heq⟩⟩
 have hsol : ∀ p ∈ ps, (sol p).card <= 1 := fun p _ => card_le_one.2 fun x hx y hy => by
  obtain ⟨hne, hx'⟩ := (mf.1 hx).2; obtain ⟨_, hy'⟩ := (mf.1 hy).2
  rcases mul_eq_zero.1 (show ((A.forms p.1).slope - (A.forms p.2).slope) * (x - y) = 0 by unfold AffineForm.eval at hx' hy'; linear_combination hx' - hy') with hs | hxy
  · have hs' := sub_eq_zero.1 hs; have hc' : (A.forms p.1).const = (A.forms p.2).const := by unfold AffineForm.eval at hx'; rw [hs'] at hx'; exact add_right_cancel hx'
    exact absurd (by cases h1 : A.forms p.1; cases h2 : A.forms p.2; simp_all) hne
  · exact sub_eq_zero.1 hxy
 have hpc : ps.card = Nat.choose (T + 2) 2 := by
  let ps' := (univ : Finset (Fin (T + 2) × Fin (T + 2))).filter fun p => p.2 < p.1
  have heq : ps.card = ps'.card := card_bij (fun p _ => (p.2, p.1)) (fun _ hp => mf.2 ⟨mem_univ _, (mf.1 hp).2⟩) (fun _ _ _ _ h => Prod.ext (Prod.mk.inj h).2 (Prod.mk.inj h).1) (fun p hp => ⟨(p.2, p.1), mf.2 ⟨mem_univ _, (mf.1 hp).2⟩, rfl⟩)
  have htot := congrArg card (show (univ : Finset (Fin (T + 2))).offDiag = ps ∪ ps' by ext ⟨a, b⟩; simp only [ps, ps', mem_offDiag, mem_union, mf, mem_univ, true_and]; exact ne_iff_lt_or_gt)
  rw [offDiag_card, card_univ, Fintype.card_fin, card_union_of_disjoint (disjoint_left.2 fun _ h1 h2 => lt_asymm (mf.1 h1).2 (mf.1 h2).2), <- heq] at htot
  rw [Nat.choose_two_right, show T + 2 - 1 = T + 1 by omega]; rw [show (T + 2) * (T + 2) - (T + 2) = (T + 2) * (T + 1) from Nat.sub_eq_of_eq_add (by ring)] at htot; rw [htot, <- two_mul, Nat.mul_div_cancel_left _ (by omega)]
 exact (card_le_card hsub).trans (card_biUnion_le.trans ((sum_le_sum hsol).trans_eq (by rw [sum_const, smul_eq_mul, mul_one, hpc])))
lemma S1_sub_Q0c {T : ℕ} {A : Algo r T} {x : ZMod r} (hx : x ∈ nonCollSet A) : S1 A x ⊆ (Q0 A)ᶜ := fun u hu => mem_compl.2 fun hq => by
 obtain ⟨i, hi, rfl⟩ := mem_image.1 hu; obtain ⟨j, hj, hje⟩ := mem_image.1 hq
 exact (mf.1 hi).2 (by rw [forms_eq_nc hx (show (A.forms i).eval x = (A.forms j).eval x by simp [AffineForm.eval, (mf.1 hj).2, hje])]; exact (mf.1 hj).2)
lemma S1_cover_le {T : ℕ} (A : Algo r T) (u : ZMod r) : ((nonCollSet A).filter fun x => u ∈ S1 A x).card <= T + 1 := by
 have hsub : (nonCollSet A).filter (fun x => u ∈ S1 A x) ⊆ (nonConstIdx A).image fun i => (u - (A.forms i).const) * ((A.forms i).slope)⁻¹ := fun x hx => by
  obtain ⟨i, hi, hev⟩ := mem_image.1 (mf.1 hx).2; refine mem_image.2 ⟨i, hi, ?_⟩; have hs := (mf.1 hi).2; unfold AffineForm.eval at hev; rw [<- hev]; field_simp [hs]; ring
 have hnc : (nonConstIdx A).card <= T + 1 := by
  have h0 : (0 : Fin (T + 2)) ∉ nonConstIdx A := by simp [nonConstIdx, A.form0_eq]
  exact (card_le_card fun i hi => mem_erase.2 ⟨nm hi h0, mem_univ _⟩).trans_eq (by rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]; omega)
 exact (card_le_card hsub).trans (card_image_le.trans hnc)
lemma exists_perm_fix_Q0 {T : ℕ} {A : Algo r T} {x0 x : ZMod r} (hx0 : x0 ∈ nonCollSet A) (hx : x ∈ nonCollSet A) :
    ∃ p : PZ r, (∀ a ∈ Q0 A, p a = a) /\ ∀ i, p ((A.forms i).eval x0) = (A.forms i).eval x := by
 classical
 let U0 := univ.image fun i => (A.forms i).eval x0; let Ux := univ.image fun i => (A.forms i).eval x
 let f (u : ZMod r) := if h : ∃ i, (A.forms i).eval x0 = u then (A.forms (Classical.choose h)).eval x else u
 have hf : ∀ i, f ((A.forms i).eval x0) = (A.forms i).eval x := fun i => by
  have h : ∃ k, (A.forms k).eval x0 = (A.forms i).eval x0 := ⟨i, rfl⟩; simp only [f, h, ↓reduceDIte]; rw [forms_eq_nc hx0 (Classical.choose_spec h)]
 have him : U0.image f = Ux := by ext v; simp only [U0, Ux, mem_image, mem_univ, true_and]; exact ⟨by rintro ⟨_, ⟨i, rfl⟩, rfl⟩; exact ⟨i, (hf i).symm⟩, by rintro ⟨i, rfl⟩; exact ⟨_, ⟨i, rfl⟩, hf i⟩⟩
 have hinj : Set.InjOn f (U0 : Set (ZMod r)) := fun _ hu _ hv heq => by obtain ⟨i, _, rfl⟩ := mem_image.1 hu; obtain ⟨j, _, rfl⟩ := mem_image.1 hv; rw [hf i, hf j] at heq; rw [forms_eq_nc hx heq]
 let ei : {u // u ∈ U0} ≃ {u // u ∈ Ux} := Equiv.ofBijective (fun u => ⟨f u.1, by rw [<- him]; exact mem_image_of_mem f u.2⟩) ⟨fun u v h => Subtype.ext (hinj u.2 v.2 (congrArg Subtype.val h)), fun v => by obtain ⟨u, hu, hvu⟩ := mem_image.1 (by rw [him]; exact v.2 : v.1 ∈ U0.image f); exact ⟨⟨u, hu⟩, Subtype.ext hvu⟩⟩
 let eo := Fintype.equivOfCardEq (show Fintype.card {u // u ∈ U0ᶜ} = Fintype.card {u // u ∈ Uxᶜ} by simp only [Fintype.card_coe, card_compl, <- him, card_image_of_injOn hinj])
 let p : PZ r := ⟨fun u => if h : u ∈ U0 then (ei ⟨u, h⟩).1 else (eo ⟨u, mem_compl.2 h⟩).1, fun v => if h : v ∈ Ux then (ei.symm ⟨v, h⟩).1 else (eo.symm ⟨v, mem_compl.2 h⟩).1,
  fun u => by
   by_cases h : u ∈ U0
   · simp [h, (ei ⟨u, h⟩).2]
   · simp [h, mem_compl.1 (eo ⟨u, mem_compl.2 h⟩).2],
  fun v => by
   by_cases h : v ∈ Ux
   · simp [h, (ei.symm ⟨v, h⟩).2]
   · simp [h, mem_compl.1 (eo.symm ⟨v, mem_compl.2 h⟩).2]⟩
 have hp : ∀ i, p ((A.forms i).eval x0) = (A.forms i).eval x := fun i => by have hu : (A.forms i).eval x0 ∈ U0 := mem_image.2 ⟨i, mem_univ _, rfl⟩; dsimp [p]; simp only [hu, ↓reduceDIte]; exact hf i
 exact ⟨p, fun a ha => by obtain ⟨i, hi, rfl⟩ := mem_image.1 ha; simpa [AffineForm.eval, (mf.1 hi).2] using hp i, hp⟩
lemma q0_meas_nc_sum_le {T : ℕ} (A : Algo r T) (v : PZ r -> ℝ) (hv : ∀ s, 0 <= v s) (hQ : ∀ s t, t ∈ fiber (Q0 A) s -> v t = v s) :
    ∑ x ∈ nonCollSet A, avg (fun s => if wins A s x then v s else 0) <= avg v := by
 rcases (nonCollSet A).eq_empty_or_nonempty with h0 | ⟨x0, hx0⟩; · rw [h0, sum_empty]; exact avg_nonneg hv
 · unfold avg; rw [<- sum_div]; refine dr ?_ pcard_pos.le
   have ht : ∀ x ∈ nonCollSet A, ∑ s : PZ r, (if wins A s x then v s else 0) = ∑ s : PZ r, (if A.guess (obs A s x0) = x then v s else 0) := fun x hx => by
    obtain ⟨p, hpQ, hpe⟩ := exists_perm_fix_Q0 hx0 hx
    refine Fintype.sum_equiv ⟨(· * p), (· * p⁻¹), fun _ => by simp, fun _ => by simp⟩ _ _ fun s => ?_
    have hobs : obs A (s * p) x0 = obs A s x := by funext i; simp [obs, Perm.mul_apply, hpe i]
    simp only [Equiv.coe_fn_mk]; rw [hobs, hQ s (s * p) (mem_fib.2 fun a ha => by simp [Perm.mul_apply, hpQ a ha])]; rfl
   rw [scon ht, sum_comm]; exact sle fun s _ => by rw [sum_ite_eq]; split_ifs; exact le_rfl; exact hv s
lemma pos_nonColl_bound {T : ℕ} (A : Algo r T) {f : PZ r -> ℝ} {m : ℝ} (hm : 0 < m) (hf : ∀ s, m <= f s) (havg : avg f = 1) :
    let W := ∑ x ∈ nonCollSet A, avg (fun s => if wins A s x then f s else 0)
    W * log W - W <= (2 * (T + 1 : ℕ) : ℝ) * ent f := by
 intro W; let N : ℝ := Fintype.card (PZ r); have hN : 0 < N := pcard_pos; let nc := nonCollSet A
 have hf_nn : ∀ s, 0 <= f s := fun s => (hm.trans_le (hf s)).le; have hent_nn := ent_nonneg hf_nn havg
 let p (x : ZMod r) := avg fun s => if wins A s x then f s else 0
 have hp_nn : ∀ x, 0 <= p x := fun _ => avg_nonneg fun s => by split_ifs; exact hf_nn s; rfl
 by_cases hW1 : W <= 1
 · linarith [psi_nonpos (sum_nonneg fun x _ => hp_nn x) hW1, show 0 <= (2 * (T + 1 : ℕ) : ℝ) * ent f by positivity]
 · push Not at hW1; let c0 := ce (Q0 A) f; have hc0_p : ∀ s, 0 < c0 s := fun s => hm.trans_le (ce_ge (Q0 A) hf s)
   have hc0_avg : avg c0 = 1 := by unfold avg; rw [sum_condExp]; exact havg
   have hsh := perm_shearer_cond_pos nc (S1 A) (fun _ hx => S1_sub_Q0c hx) (T + 1) (fun u _ => S1_cover_le A u) hm hf havg
   let q (x : ZMod r) := avg fun s => if wins A s x then c0 s else 0
   have hq_nn : ∀ x, 0 <= q x := fun _ => avg_nonneg fun s => by split_ifs; exact (hc0_p s).le; rfl
   have hQsum : ∑ x ∈ nc, q x <= 1 := by rw [<- hc0_avg]; exact q0_meas_nc_sum_le A c0 (fun s => (hc0_p s).le) fun _ _ ht => ce_eq f ht
   let A1 (x : ZMod r) := Q0 A ∪ S1 A x; let D (x : ZMod r) := ent (ce (A1 x) f) - ent c0
   have hkl : ∀ x ∈ nc, p x * log (p x / q x) - p x + q x <= D x := fun x _ => by
    let c1 := ce (A1 x) f; let E := univ.filter fun s : PZ r => wins A s x
    have hw_c : ∀ s t, t ∈ fiber (A1 x) s -> (wins A t x ↔ wins A s x) := fun s t ht => by
     have hobs : obs A t x = obs A s x := by
      funext i; simp only [obs]; by_cases hs : (A.forms i).slope = 0
      · exact mem_fib.1 ht _ (mem_union_left _ (by rw [AffineForm.eval, hs, zero_mul, add_zero]; exact mem_image.2 ⟨i, mf.2 ⟨mem_univ _, hs⟩, rfl⟩))
      · exact mem_fib.1 ht _ (mem_union_right _ (mem_image.2 ⟨i, mf.2 ⟨mem_univ _, hs⟩, rfl⟩))
     simp [wins, hobs]
    have hEp : (∑ s ∈ E, c1 s) / N = p x := by dsimp [E, p]; unfold avg; congr 1; rw [sum_filter]; simpa [mul_ite] using (sum_mul_fc (A1 x) f (fun s => if wins A s x then (1 : ℝ) else 0) fun s t ht => by simp [hw_c s t ht]).symm
    have hKL : (∑ s : PZ r, c1 s * log (c1 s / c0 s)) / N = D x := by
     have hcQ : ∀ s t, t ∈ fiber (Q0 A) s -> log (c0 t) = log (c0 s) := fun _ _ ht => congrArg log (ce_eq f ht)
     rw [scon fun s _ => by rw [log_div (hm.trans_le (ce_ge (A1 x) hf s)).ne' (hc0_p s).ne', mul_sub], ssub,
      show ∑ s : PZ r, c1 s * log (c0 s) = ∑ s : PZ r, c0 s * log (c0 s) by rw [<- sum_mul_fc (A1 x) f _ fun s t ht => hcQ s t (mem_fib.2 fun a ha => mem_fib.1 ht a (mem_union_left _ ha)), sum_mul_fc (Q0 A) f _ hcQ], sub_div]; rfl
    have h1 := kl_event_avg E c1 c0 (fun s => (hm.trans_le (ce_ge _ hf s)).le) hc0_p (by rw [sum_condExp]; exact (div_eq_one_iff_eq hN.ne').1 havg) ((div_eq_one_iff_eq hN.ne').1 hc0_avg)
    dsimp only at h1; dsimp [N] at hEp hKL; rwa [hEp, show (∑ s ∈ E, c0 s) / (Fintype.card (PZ r) : ℝ) = q x by dsimp [E, q]; unfold avg; rw [sum_filter], hKL] at h1
   let Xp := nc.filter fun x => 0 < q x
   have hps : ∀ x ∈ nc, x ∉ Xp -> p x = 0 := fun x hx hnx => by
    have hnw : ∀ s, ¬wins A s x := fun s hw => by
     have : q x <= 0 := not_lt.1 fun h => hnx (mf.2 ⟨hx, h⟩)
     have h1 : c0 s <= ∑ t : PZ r, if wins A t x then c0 t else 0 := by simpa [hw] using single_le_sum (f := fun t => if wins A t x then c0 t else 0) (fun t _ => by split_ifs; exact (hc0_p t).le; rfl) (mem_univ s)
     have : 0 < q x := div_pos ((hc0_p s).trans_le h1) hN; linarith
    simp [p, avg, hnw]
   have hWeq : W = ∑ x ∈ Xp, p x := (sum_subset (filter_subset _ _) hps).symm
   have hXne : Xp.Nonempty := by by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h; rw [h, sum_empty] at hWeq; linarith
   have hQp := sum_pos (fun x hx => (mf.1 hx).2) hXne
   have hWlog : W * log W <= (∑ x ∈ Xp, p x) * log ((∑ x ∈ Xp, p x) / ∑ x ∈ Xp, q x) := by
    have hQ1 : ∑ x ∈ Xp, q x <= 1 := (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun x _ _ => hq_nn x).trans hQsum
    rw [<- hWeq]; exact ml (log_le_log (by linarith) (by rw [le_div_iff₀ hQp]; nlinarith)) (by linarith)
   have hlsi := log_sum_ineq Xp p q (fun x _ => hp_nn x) (fun x hx => (mf.1 hx).2)
   have hse : ∑ x ∈ Xp, D x <= ∑ x ∈ nc, D x := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun x hx _ => by
    have := hkl x hx; by_cases h0 : q x = 0; · simp [hps x hx (by simp [Xp, h0]), h0] at this; exact this
    · linarith [mul_log_div_ge_sub (hp_nn x) (lt_of_le_of_ne (hq_nn x) (Ne.symm h0))]
   have hskl : (∑ x ∈ Xp, p x * log (p x / q x)) - (∑ x ∈ Xp, p x) + ∑ x ∈ Xp, q x <= ∑ x ∈ Xp, D x := by rw [<- ssub, <- sum_add_distrib]; exact sle fun x hx => hkl x (filter_subset _ _ hx)
   have := ent_nonneg (fun s => (hc0_p s).le) hc0_avg; rw [hWeq] at hWlog ⊢; nlinarith [hQp.le]
lemma successProb_le_coll_add_nonColl {S T : ℕ} (adv : PZ r -> F2 S) (alg : F2 S -> Algo r T) :
    successProb adv alg <= ((Nat.choose (T + 2) 2 : ℝ) + nonCollAvgWins adv alg) / (r : ℝ) := by
 unfold successProb totalWins nonCollAvgWins
 rw [show ((∑ s : PZ r, solvedCount adv alg s : ℕ) : ℝ) / ((Fintype.card (PZ r) : ℝ) * (r : ℝ)) = avg (fun s : PZ r => (solvedCount adv alg s : ℝ)) / (r : ℝ) by unfold avg; rw [Nat.cast_sum]; ring]
 refine dr ?_ hr_pos.le; rw [<- avg_const (A := ZMod r) (Nat.choose (T + 2) 2 : ℝ), <- avg_add]; refine avg_mono fun s => ?_
 let A := alg (adv s)
 have hsp : (univ.filter fun x : ZMod r => wins A s x) ⊆ collSet A ∪ ((nonCollSet A).filter fun x => wins A s x) := fun x hx => by
  by_cases hc : x ∈ collSet A; · exact mem_union_left _ hc
  · exact mem_union_right _ (mf.2 ⟨mem_compl.2 hc, (mf.1 hx).2⟩)
 exact_mod_cast (card_le_card hsp).trans ((card_union_le _ _).trans (Nat.add_le_add_right (collSet_card_le A) _))
theorem nonadaptive_log_bound {S T : ℕ} (adv : PZ r -> F2 S) (alg : F2 S -> Algo r T) :
    nonCollAvgWins adv alg * log (nonCollAvgWins adv alg) - nonCollAvgWins adv alg <= (2 * log 2) * (S : ℝ) * ((T + 1 : ℕ) : ℝ) := by
 set W := nonCollAvgWins adv alg; have hlog2 : 0 <= log 2 := log_nonneg (by norm_num)
 let K : ℝ := (2 * (T + 1 : ℕ) : ℝ); let RHS := (2 * log 2) * (S : ℝ) * ((T + 1 : ℕ) : ℝ)
 by_cases hW1 : W <= 1
 · have hWnn : 0 <= W := avg_nonneg fun _ => Nat.cast_nonneg _; linarith [psi_nonpos hWnn hW1, show 0 <= RHS by positivity]
 · push Not at hW1; let N : ℝ := Fintype.card (PZ r); have hN : 0 < N := pcard_pos
   let F (a : F2 S) := univ.filter fun s : PZ r => adv s = a; let c (a : F2 S) : ℝ := (F a).card; let wt (a : F2 S) : ℝ := c a / N
   have hCs : ∑ a : F2 S, c a = N := by dsimp [c, N]; exact_mod_cast (show ∑ a : F2 S, (F a).card = Fintype.card (PZ r) by simp_rw [F, card_eq_sum_ones, sum_filter]; rw [sum_comm]; simp)
   have hws : ∑ a : F2 S, wt a = 1 := by dsimp [wt]; rw [<- sum_div, hCs, div_self hN.ne']
   have hH : ∑ a : F2 S, wt a * log (N / c a) <= (S : ℝ) * log 2 := by
    have hlsi := log_sum_ineq (univ : Finset (F2 S)) wt (fun _ => 1) (fun _ _ => div_nonneg (Nat.cast_nonneg _) hN.le) fun _ _ => one_pos
    rw [hws, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, one_mul, one_div, log_inv, show log ((2 ^ S : ℕ) : ℝ) = (S : ℝ) * log 2 by simp [log_pow]] at hlsi
    have ht : ∑ a : F2 S, wt a * log (wt a / 1) = -∑ a : F2 S, wt a * log (N / c a) := by
     rw [<- sum_neg_distrib]; refine scon fun a _ => ?_; dsimp [wt, c]; by_cases h0 : (F a).card = 0; · simp [h0]
     · have hp : (0 : ℝ) < (F a).card := Nat.cast_pos.2 (Nat.pos_of_ne_zero h0); rw [div_one, log_div hp.ne' hN.ne', log_div hN.ne' hp.ne']; ring
    linarith
   by_contra hgt; push Not at hgt; let W0 := W * log W; have hWlogp : 0 < W0 := mul_pos (by linarith) (log_pos hW1)
   let U := (W0 - W - RHS) / (2 * W0); let d := min (1 - 1 / W) U
   have hd0 : 0 < d := lt_min (by rw [sub_pos, div_lt_one (by linarith)]; exact hW1) (div_pos (by linarith) (by linarith))
   have hd1 : d < 1 := (min_le_left _ _).trans_lt (by have : 0 < 1 / W := div_pos one_pos (by linarith); linarith)
   have hdW : 1 <= (1 - d) * W := by have := min_le_left (1 - 1 / W) U; nlinarith [show (1 - (1 - 1 / W)) * W = 1 by field_simp [(by linarith : (0 : ℝ) < W).ne']; ring]
   let fa (a : F2 S) (s : PZ r) := if adv s = a then N / c a else 0; let fda (a : F2 S) (s : PZ r) := (1 - d) * fa a s + d
   let ncA (a : F2 S) := nonCollSet (alg a); let wd (a : F2 S) := ∑ x ∈ ncA a, avg fun s => if wins (alg a) s x then fda a s else 0
   have hfa_nn : ∀ a s, 0 <= fa a s := fun _ _ => by dsimp [fa]; split_ifs; exact div_nonneg hN.le (Nat.cast_nonneg _); rfl
   have hWd_ge : (1 - d) * W <= ∑ a : F2 S, wt a * wd a := by
    let I (a : F2 S) (s : PZ r) (x : ZMod r) := if wins (alg a) s x then (if adv s = a then 1 - d else 0) else 0
    have h1 : (1 - d) * W = ∑ a : F2 S, ∑ x ∈ ncA a, avg fun s => I a s x := by
     dsimp [W]; unfold nonCollAvgWins avg; rw [mul_div_assoc', mul_sum]; simp_rw [<- sum_div]; congr 1
     calc ∑ s : PZ r, (1 - d) * (ncWins (alg (adv s)) s : ℝ) = ∑ s : PZ r, ∑ a : F2 S, if adv s = a then (1 - d) * (ncWins (alg a) s : ℝ) else 0 := scon fun s _ => by rw [sum_eq_single (adv s) (fun b _ hb => by simp [hb.symm]) (by simp)]; simp
      _ = ∑ a : F2 S, ∑ s : PZ r, ∑ x ∈ ncA a, I a s x := by rw [sum_comm]; exact scon fun a _ => scon fun s _ => by rw [ncWins_eq, mul_sum]; split_ifs with h <;> simp [I, ncA, h]
      _ = _ := scon fun _ _ => sum_comm
    rw [h1]; refine sle fun a _ => ?_; dsimp [wd]; rw [mul_sum]; refine sle fun x _ => ?_
    rw [<- avg_cmul]; refine avg_mono fun s => ?_; dsimp [I]; split_ifs with hw h
    · have hp : 0 < c a := Nat.cast_pos.2 (card_pos.2 ⟨s, mf.2 ⟨mem_univ _, h⟩⟩)
      dsimp [wt, fda, fa]; simp only [h, ↓reduceIte]; nlinarith [div_nonneg hp.le hN.le, show c a / N * ((1 - d) * (N / c a)) = 1 - d by field_simp [hp.ne', hN.ne']]
    · exact mul_nonneg (div_nonneg (Nat.cast_nonneg _) hN.le) (by dsimp [fda]; nlinarith [hfa_nn a s])
    · simp
   have hfib : ∀ a : F2 S, wt a * (wd a * log (wd a) - wd a) <= K * (wt a * log (N / c a)) := fun a => by
    by_cases h0 : (F a).card = 0; · simp [wt, c, h0]
    · have hp : 0 < c a := Nat.cast_pos.2 (Nat.pos_of_ne_zero h0)
      have hfa_avg : avg (fa a) = 1 := by unfold avg; dsimp [fa]; rw [sum_ite, sum_const_zero, add_zero, sc]; dsimp [c, F, N] at hp hN ⊢; field_simp [hp.ne', hN.ne']
      have hfa_ent : ent (fa a) = log (N / c a) := by
       unfold ent sumEnt; rw [show ∑ s : PZ r, fa a s * log (fa a s) = ∑ _s ∈ F a, (N / c a) * log (N / c a) by dsimp [F]; rw [sum_filter]; exact scon fun s _ => by dsimp [fa]; split_ifs <;> simp, sc]; dsimp [c, N] at hp hN ⊢; field_simp [hp.ne', hN.ne']
      have hfd_ent : ent (fda a) <= log (N / c a) := by
       rw [<- hfa_ent]; have : ent (fda a) <= (1 - d) * ent (fa a) := by unfold ent sumEnt; rw [<- mul_div_assoc, mul_sum]; exact dr (sle fun s _ => mul_log_mix_le (hfa_nn a s) hd0 hd1) pcard_pos.le
       nlinarith [ent_nonneg (hfa_nn a) hfa_avg]
      exact (ml ((pos_nonColl_bound (alg a) hd0 (fun s => by dsimp [fda]; nlinarith [hfa_nn a s]) (by dsimp [fda]; rw [avg_add, avg_cmul, avg_const, hfa_avg]; ring)).trans (ml hfd_ent (by positivity))) (div_nonneg hp.le hN.le)).trans_eq (by dsimp [K, wt]; ring)
   have hjen := psi_jensen univ wt wd (fun _ _ => div_nonneg (Nat.cast_nonneg _) hN.le) (fun a _ => sum_nonneg fun _ _ => avg_nonneg fun s => by
    split_ifs
    · dsimp [fda]; nlinarith [hfa_nn a s]
    · rfl) hws
   have hmono : ((1 - d) * W) * log ((1 - d) * W) - (1 - d) * W <= (∑ a, wt a * wd a) * log (∑ a, wt a * wd a) - ∑ a, wt a * wd a := by
    have := mul_log_sub_ge (by linarith : (0 : ℝ) < (1 - d) * W) (by linarith : (0 : ℝ) < ∑ a, wt a * wd a); have := log_nonneg hdW; nlinarith
   have hstep : ((1 - d) * W) * log ((1 - d) * W) - (1 - d) * W <= RHS := by
    refine (hmono.trans hjen).trans ((sle fun a _ => hfib a).trans ?_); rw [<- mul_sum]
    exact (ml hH (by positivity)).trans_eq (by dsimp [K, RHS]; push_cast; ring)
   have hconv := mul_log_sub_ge (by linarith : (0 : ℝ) < W) (by linarith : (0 : ℝ) < (1 - d) * W)
   have hd3 : d * W0 <= (W0 - W - RHS) / 2 := (mr (min_le_right (1 - 1 / W) U) hWlogp.le).trans_eq (by dsimp [U]; field_simp [hWlogp.ne'])
   linarith [show (1 + log W) * ((1 - d) * W - W) = -d * W - d * W0 by dsimp [W0]; ring]

/-! Part 4 -/
theorem nonadaptive_success_bound_exact {S T : ℕ} (adv : PZ r -> F2 S) (alg : F2 S -> Algo r T) :
    successProb adv alg <= ((Nat.choose (T + 2) 2 : ℝ) + (2 * log 2) * (S : ℝ) * ((T + 1 : ℕ) : ℝ) + exp 1) / (r : ℝ) :=
 (successProb_le_coll_add_nonColl adv alg).trans (dr (by linarith [psi_linear_lower (nonCollAvgWins adv alg) 1 (avg_nonneg fun _ => Nat.cast_nonneg _), nonadaptive_log_bound adv alg]) hr_pos.le)
theorem nonadaptive_success_bound_rational {S T : ℕ} (adv : PZ r -> F2 S) (alg : F2 S -> Algo r T) :
    successProb adv alg <= ((Nat.choose (T + 2) 2 : ℝ) + 2 * (S : ℝ) * ((T + 1 : ℕ) : ℝ) + 3) / (r : ℝ) := by
 have : log 2 <= 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
 have : 0 <= (S : ℝ) * ((T + 1 : ℕ) : ℝ) := by positivity
 exact (nonadaptive_success_bound_exact adv alg).trans (dr (by nlinarith [exp_one_le_three]) hr_pos.le)
theorem zero_advice_shoup_bound {T : ℕ} (adv : PZ r -> F2 0) (alg : F2 0 -> Algo r T) :
    successProb adv alg <= ((Nat.choose (T + 2) 2 : ℝ) + 1) / (r : ℝ) := by
 refine (successProb_le_coll_add_nonColl adv alg).trans (dr ?_ hr_pos.le)
 have h0 : ∀ s, adv s = 0 := fun s => Fin.ext (by have := (adv s).2; simp at this; omega)
 have hW : nonCollAvgWins adv alg = ∑ x ∈ nonCollSet (alg 0), avg (fun s => if wins (alg 0) s x then (1 : ℝ) else 0) := by
  unfold nonCollAvgWins avg; simp_rw [h0, ncWins_eq]; rw [<- sum_div, sum_comm]
 have hle := q0_meas_nc_sum_le (alg 0) (fun _ => 1) (fun _ => by norm_num) fun _ _ _ => rfl
 rw [avg_const, <- hW] at hle; linarith
omit [Fact (Nat.Prime r)] in
lemma choose_le_quarter {T : ℕ} (hT : 2 * (T + 2) ^ 2 <= r) : (Nat.choose (T + 2) 2 : ℝ) <= (r : ℝ) / 4 := by
 have h1 : 4 * Nat.choose (T + 2) 2 <= r := by
  rw [Nat.choose_two_right]; have : (T + 2) * (T + 2 - 1) <= (T + 2) ^ 2 := by rw [show T + 2 - 1 = T + 1 by omega]; nlinarith
  have := Nat.div_mul_le_self ((T + 2) * (T + 2 - 1)) 2; omega
 have : (4 : ℝ) * (Nat.choose (T + 2) 2 : ℝ) <= (r : ℝ) := by exact_mod_cast h1
 linarith
theorem sqrt_r_advice_linear_lower_bound {S T : ℕ} (adv : PZ r -> F2 S) (alg : F2 S -> Algo r T)
    (hr24 : 24 <= r) (hT : 2 * (T + 2) ^ 2 <= r) (heps : (1 / 2 : ℝ) <= successProb adv alg) :
    (r : ℝ) <= 16 * (S : ℝ) * ((T + 1 : ℕ) : ℝ) /\ (((T + 1 : ℕ) : ℝ) <= sqrt (r : ℝ) -> sqrt (r : ℝ) / 16 <= (S : ℝ)) := by
 have h1 := heps.trans (nonadaptive_success_bound_rational adv alg); rw [le_div_iff₀ hr_pos] at h1
 have : (24 : ℝ) <= (r : ℝ) := by exact_mod_cast hr24
 have hlin : (r : ℝ) <= 16 * (S : ℝ) * ((T + 1 : ℕ) : ℝ) := by linarith [choose_le_quarter hT]
 refine ⟨hlin, fun hTsq => ?_⟩
 have h2 : sqrt (r : ℝ) * sqrt (r : ℝ) <= 16 * (S : ℝ) * sqrt (r : ℝ) := by rw [mul_self_sqrt hr_pos.le]; exact hlin.trans (ml hTsq (by positivity))
 linarith [le_of_mul_le_mul_right h2 (sqrt_pos.2 hr_pos)]
theorem sqrt_r_advice_log_lower_bound {S T : ℕ} (adv : PZ r -> F2 S) (alg : F2 S -> Algo r T)
    (hr30 : 30 <= r) (hT : 2 * (T + 2) ^ 2 <= r) (heps : (1 / 2 : ℝ) <= successProb adv alg) :
    (r : ℝ) * (log ((r : ℝ) / 4) - 1) <= (8 * log 2) * (S : ℝ) * ((T + 1 : ℕ) : ℝ) := by
 have h1 := heps.trans (successProb_le_coll_add_nonColl adv alg); rw [le_div_iff₀ hr_pos] at h1
 have hW : (r : ℝ) / 4 <= nonCollAvgWins adv alg := by linarith [choose_le_quarter hT]
 have hx : (1 : ℝ) <= (r : ℝ) / 4 := by linarith [show (30 : ℝ) <= (r : ℝ) by exact_mod_cast hr30]
 have := mul_log_sub_ge (by linarith : (0 : ℝ) < (r : ℝ) / 4) (by linarith : (0 : ℝ) < nonCollAvgWins adv alg)
 have := log_nonneg hx; have := nonadaptive_log_bound adv alg; nlinarith
theorem contrast_with_R16_adaptive {S : ℕ} (hr32 : 32 <= r) :
    let T := Nat.sqrt (r / 2) - 2
    2 * (T + 2) ^ 2 <= r /\ (r : ℝ) <= 4 * (1 : ℝ) * ((T + 2 : ℕ) : ℝ) ^ 2 /\
      ∀ (adv : PZ r -> F2 S) (alg : F2 S -> Algo r T), (1 / 2 : ℝ) <= successProb adv alg ->
        sqrt (r : ℝ) / 16 <= (S : ℝ) /\ (r : ℝ) * (log ((r : ℝ) / 4) - 1) <= (8 * log 2) * (S : ℝ) * sqrt (r : ℝ) := by
 intro T; have hm4 : 4 <= Nat.sqrt (r / 2) := Nat.le_sqrt.2 (by omega); have hT2 : T + 2 = Nat.sqrt (r / 2) := Nat.sub_add_cancel (by omega)
 have hsq_le : 2 * (T + 2) ^ 2 <= r := by rw [hT2, sq]; have := Nat.sqrt_le (r / 2); omega
 have hR16 : (r : ℝ) <= 4 * (1 : ℝ) * ((T + 2 : ℕ) : ℝ) ^ 2 := by
  have hlt := Nat.lt_succ_sqrt (r / 2); rw [Nat.succ_eq_add_one] at hlt; have : r <= 2 * (r / 2) + 1 := by omega
  exact_mod_cast (show r <= 4 * 1 * (T + 2) ^ 2 by rw [hT2]; nlinarith)
 refine ⟨hsq_le, hR16, fun adv alg heps => ?_⟩
 have hTsq : ((T + 1 : ℕ) : ℝ) <= sqrt (r : ℝ) := le_sqrt_of_sq_le (by exact_mod_cast (show (T + 1) ^ 2 <= r by nlinarith))
 have : 0 <= log 2 := log_nonneg (by norm_num)
 exact ⟨(sqrt_r_advice_linear_lower_bound adv alg (by omega) hsq_le heps).2 hTsq,
   (sqrt_r_advice_log_lower_bound adv alg (by omega) hsq_le heps).trans (ml hTsq (by positivity))⟩
end GGM
end NonAdaptiveGGM
