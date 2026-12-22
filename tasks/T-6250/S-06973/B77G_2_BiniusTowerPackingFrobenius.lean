import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Hom.Defs
import Mathlib.Tactic.Ring

namespace B77G_2

open Finset

def eqBit {L : Type*} [CommRing L] (bit : ℕ) (r : L) : L :=
  if bit = 0 then (1 - r) else r

def eqProd {L : Type*} [CommRing L] (k idx : ℕ) (r : ℕ → L) : L :=
  ∏ b ∈ Finset.range k, eqBit ((idx / 2 ^ b) % 2) (r b)

def pack {K L : Type*} [CommRing K] [CommRing L] (κ : ℕ) (ι : K →+* L)
    (β : ℕ → L) (w : ℕ → K) (hi : ℕ) : L :=
  ∑ lo ∈ Finset.range (2 ^ κ), ι (w (hi * 2 ^ κ + lo)) * β lo

def rowEval {K L : Type*} [CommRing K] [CommRing L] (n κ : ℕ) (ι : K →+* L)
    (w : ℕ → K) (r_hi : ℕ → L) (lo : ℕ) : L :=
  ∑ hi ∈ Finset.range (2 ^ n), ι (w (hi * 2 ^ κ + lo)) * eqProd n hi r_hi

def mle {L : Type*} [CommRing L] (k : ℕ) (f r : ℕ → L) : L :=
  ∑ x ∈ Finset.range (2 ^ k), f x * eqProd k x r

private theorem sum_range_comm {L : Type*} [CommRing L] (a b : ℕ) (g : ℕ → ℕ → L) :
    (∑ i ∈ Finset.range a, ∑ j ∈ Finset.range b, g i j) =
      ∑ j ∈ Finset.range b, ∑ i ∈ Finset.range a, g i j := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Finset.sum_range_succ, ih, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_range_succ]

private theorem sum_range_mul {L : Type*} [CommRing L] (A B : ℕ) (f : ℕ → L) :
    (∑ x ∈ Finset.range (A * B), f x) =
      ∑ hi ∈ Finset.range A, ∑ lo ∈ Finset.range B, f (hi * B + lo) := by
  induction A with
  | zero => simp
  | succ A ih =>
    have hAB : (A + 1) * B = A * B + B := by ring
    rw [hAB, Finset.sum_range_add, Finset.sum_range_succ, ih]

private theorem eqProd_split {L : Type*} [CommRing L] (n κ hi lo : ℕ) (hlo : lo < 2 ^ κ) (r : ℕ → L) :
    eqProd (n + κ) (hi * 2 ^ κ + lo) r =
      eqProd κ lo r * eqProd n hi (fun b => r (b + κ)) := by
  unfold eqProd
  have hcomm : n + κ = κ + n := Nat.add_comm n κ
  rw [hcomm, Finset.prod_range_add]
  congr 1
  · refine Finset.prod_congr rfl fun b hb => ?_
    have hbk : b < κ := Finset.mem_range.mp hb
    have h2pos : 0 < 2 ^ b := Nat.pow_pos (by omega)
    have hpow : 2 ^ κ = 2 ^ b * (2 * 2 ^ (κ - 1 - b)) := by
      have hexp : κ = b + (1 + (κ - 1 - b)) := by omega
      calc 2 ^ κ = 2 ^ (b + (1 + (κ - 1 - b))) := by rw [← hexp]
        _ = 2 ^ b * (2 ^ 1 * 2 ^ (κ - 1 - b)) := by rw [pow_add, pow_add]
        _ = 2 ^ b * (2 * 2 ^ (κ - 1 - b)) := by ring
    have hdiv : (hi * 2 ^ κ + lo) / 2 ^ b = lo / 2 ^ b + 2 * (hi * 2 ^ (κ - 1 - b)) := by
      have hrew : hi * 2 ^ κ + lo = lo + 2 ^ b * (2 * (hi * 2 ^ (κ - 1 - b))) := by
        rw [hpow]; ring
      rw [hrew, Nat.add_mul_div_left _ _ h2pos]
    rw [hdiv, Nat.add_mul_mod_self_left]
  · refine Finset.prod_congr rfl fun b _ => ?_
    have h2kpos : 0 < 2 ^ κ := Nat.pow_pos (by omega)
    have htop : (hi * 2 ^ κ + lo) / 2 ^ κ = hi := by
      rw [add_comm, Nat.add_mul_div_right _ _ h2kpos, Nat.div_eq_of_lt hlo, zero_add]
    have hdiv : (hi * 2 ^ κ + lo) / 2 ^ (κ + b) = hi / 2 ^ b := by
      rw [pow_add, ← Nat.div_div_eq_div_mul, htop]
    rw [hdiv, Nat.add_comm κ b]

private theorem char2_frob_pow2 {L : Type*} [CommRing L] (h2 : ∀ x : L, x + x = 0) (m : ℕ) :
    ∀ x y : L, (x + y) ^ (2 ^ m) = x ^ (2 ^ m) + y ^ (2 ^ m) := by
  induction m with
  | zero => intro x y; simp
  | succ m ih =>
    intro x y
    have hsq : ∀ a b : L, (a + b) ^ 2 = a ^ 2 + b ^ 2 := fun a b => by
      calc (a + b) ^ 2 = a ^ 2 + (a * b + a * b) + b ^ 2 := by ring
        _ = a ^ 2 + b ^ 2 := by rw [h2 (a * b), add_zero]
    rw [pow_succ, pow_mul, pow_mul, pow_mul, ih x y, hsq]

/-- `Binius` (Diamond-Posen, 2023) Small-Field Tower Packing, `(n + κ)` Equality-Basis Tensor
    Splitting, Packed-to-MLE Homomorphism & Characteristic-2 Binary-Tower Frobenius Linearity Theorem. -/
theorem binius_tower_packing_frobenius {K L : Type*} [CommRing K] [CommRing L] :
    (∀ (n κ hi lo : ℕ) (r : ℕ → L), lo < 2 ^ κ →
      eqProd (n + κ) (hi * 2 ^ κ + lo) r =
        eqProd κ lo r * eqProd n hi (fun b => r (b + κ))) ∧
    (∀ (n κ : ℕ) (ι : K →+* L) (β : ℕ → L) (w : ℕ → K) (r : ℕ → L),
      (∑ hi ∈ Finset.range (2 ^ n), pack κ ι β w hi * eqProd n hi (fun b => r (b + κ))) =
        ∑ lo ∈ Finset.range (2 ^ κ), rowEval n κ ι w (fun b => r (b + κ)) lo * β lo) ∧
    (∀ (n κ : ℕ) (ι : K →+* L) (w : ℕ → K) (r : ℕ → L),
      mle (n + κ) (fun x => ι (w x)) r =
        ∑ lo ∈ Finset.range (2 ^ κ), rowEval n κ ι w (fun b => r (b + κ)) lo * eqProd κ lo r) ∧
    ((∀ x : L, x + x = 0) →
      ∀ (m N : ℕ) (f : ℕ → L),
        (∑ i ∈ Finset.range N, f i) ^ (2 ^ m) = ∑ i ∈ Finset.range N, (f i) ^ (2 ^ m)) := by
  refine ⟨fun n κ hi lo r hlo => eqProd_split n κ hi lo hlo r, ?_, ?_, ?_⟩
  · intro n κ ι β w r
    unfold pack rowEval
    have hL : (∑ hi ∈ Finset.range (2 ^ n),
        (∑ lo ∈ Finset.range (2 ^ κ), ι (w (hi * 2 ^ κ + lo)) * β lo) * eqProd n hi (fun b => r (b + κ))) =
        ∑ hi ∈ Finset.range (2 ^ n), ∑ lo ∈ Finset.range (2 ^ κ),
          ι (w (hi * 2 ^ κ + lo)) * eqProd n hi (fun b => r (b + κ)) * β lo := by
      refine Finset.sum_congr rfl fun hi _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun lo _ => by ring
    rw [hL, sum_range_comm]
    refine Finset.sum_congr rfl fun lo _ => ?_
    rw [Finset.sum_mul]
  · intro n κ ι w r
    unfold mle rowEval
    rw [pow_add, sum_range_mul (2 ^ n) (2 ^ κ)]
    have hsplit : (∑ hi ∈ Finset.range (2 ^ n), ∑ lo ∈ Finset.range (2 ^ κ),
        ι (w (hi * 2 ^ κ + lo)) * eqProd (n + κ) (hi * 2 ^ κ + lo) r) =
        ∑ hi ∈ Finset.range (2 ^ n), ∑ lo ∈ Finset.range (2 ^ κ),
          ι (w (hi * 2 ^ κ + lo)) * eqProd n hi (fun b => r (b + κ)) * eqProd κ lo r := by
      refine Finset.sum_congr rfl fun hi _ => Finset.sum_congr rfl fun lo hlo => ?_
      rw [eqProd_split n κ hi lo (Finset.mem_range.mp hlo) r]; ring
    rw [hsplit, sum_range_comm]
    refine Finset.sum_congr rfl fun lo _ => ?_
    rw [Finset.sum_mul]
  · intro h2 m N f
    induction N with
    | zero =>
      simp only [Finset.range_zero, Finset.sum_empty]
      exact zero_pow (Nat.ne_of_gt (Nat.pow_pos (by omega)))
    | succ N ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, char2_frob_pow2 h2 m, ih]

end B77G_2
