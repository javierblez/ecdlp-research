import Mathlib.Data.Fin.Basic
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Group.Prod
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.NumberTheory.Bertrand
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Ring

namespace PrimeSidon

/-- Store the natural abscissa and its square modulo l in two separate digits. -/
def code (l : ℕ) (x : Fin l) : ℕ := 2 * l * x.val + x.val ^ 2 % l

theorem code_lt {l : ℕ} (x : Fin l) : code l x < 2 * l ^ 2 := by
  have hr : x.val ^ 2 % l < 2 * l :=
    Nat.lt_of_lt_of_le (Nat.mod_lt _ x.pos) (by rw [Nat.two_mul]; exact Nat.le_add_left _ _)
  calc
    code l x < 2 * l * (x.val + 1) := by
      rw [code, Nat.mul_add, Nat.mul_one]
      exact Nat.add_lt_add_left hr _
    _ ≤ 2 * l * l := Nat.mul_le_mul_left _ x.isLt
    _ = 2 * l ^ 2 := by rw [Nat.pow_two, Nat.mul_assoc]

/-- Summing two encodings does not carry from the low digit to the high digit. -/
theorem coord_sums_eq_of_codes_eq {l : ℕ} {a b c d : Fin l}
    (h : code l a + code l b = code l c + code l d) :
    (a.val + b.val = c.val + d.val) ∧
      (a.val ^ 2 % l + b.val ^ 2 % l = c.val ^ 2 % l + d.val ^ 2 % l) := by
  have hbase : 0 < 2 * l := Nat.mul_pos (by decide) a.pos
  have hsum (x y : Fin l) : code l x + code l y =
      2 * l * (x.val + y.val) + (x.val ^ 2 % l + y.val ^ 2 % l) := by
    simp only [code, Nat.mul_add]
    ac_rfl
  have hlow (x y : Fin l) : x.val ^ 2 % l + y.val ^ 2 % l < 2 * l := by
    rw [Nat.two_mul]
    exact Nat.add_lt_add (Nat.mod_lt _ x.pos) (Nat.mod_lt _ y.pos)
  have hdiv (x y : Fin l) : (code l x + code l y) / (2 * l) = x.val + y.val := by
    rw [hsum, Nat.mul_add_div hbase, Nat.div_eq_of_lt (hlow x y), Nat.add_zero]
  have hmod (x y : Fin l) : (code l x + code l y) % (2 * l) = x.val ^ 2 % l + y.val ^ 2 % l := by
    rw [hsum, Nat.mul_add_mod, Nat.mod_eq_of_lt (hlow x y)]
  constructor
  · simpa only [hdiv] using congrArg (fun n : ℕ => n / (2 * l)) h
  · simpa only [hmod] using congrArg (fun n : ℕ => n % (2 * l)) h

end PrimeSidon


namespace SquareSidon

/-- In characteristic different from two, two sums determine the unordered pair. -/
theorem pair_eq_of_sum_sq_sum {F : Type*} [Field F] {a b c d : F}
    (htwo : (2 : F) ≠ 0) (hsum : a + b = c + d)
    (hsquares : a ^ 2 + b ^ 2 = c ^ 2 + d ^ 2) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have hproduct : a * b = c * d := by
    apply mul_left_cancel₀ htwo
    linear_combination (a + b + c + d) * hsum - hsquares
  have hroot : (a - c) * (a - d) = 0 := by
    linear_combination a * hsum - hproduct
  rcases mul_eq_zero.mp hroot with hac | had
  · have hac' := sub_eq_zero.mp hac
    exact Or.inl ⟨hac', add_left_cancel (by simpa only [hac'] using hsum)⟩
  · have had' := sub_eq_zero.mp had
    exact Or.inr ⟨had', add_left_cancel (by simpa only [had', add_comm c d] using hsum)⟩

/-- The graph of squaring has unique unordered two-term sums in the additive plane. -/
theorem pair_eq_of_parabola_sum {F : Type*} [Field F] {a b c d : F}
    (htwo : (2 : F) ≠ 0)
    (h : (a, a ^ 2) + (b, b ^ 2) = (c, c ^ 2) + (d, d ^ 2)) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) :=
  pair_eq_of_sum_sq_sum htwo (congrArg Prod.fst h) (congrArg Prod.snd h)

/-- An additive embedding of the plane preserves uniqueness of unordered sums. -/
theorem pair_eq_of_embedded_parabola_sum {F G : Type*} [Field F] [AddMonoid G]
    {a b c d : F} (htwo : (2 : F) ≠ 0) (e : F × F →+ G) (he : Function.Injective e)
    (h : e (a, a ^ 2) + e (b, b ^ 2) = e (c, c ^ 2) + e (d, d ^ 2)) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  apply pair_eq_of_parabola_sum htwo
  apply he
  simpa only [map_add] using h

end SquareSidon


namespace PrimeSidon

open scoped BigOperators

/-- Put the carry-free code into the larger cyclic ring. -/
def encode (P : ℕ) {l : ℕ} (a : Fin l) : ZMod P := (code l a : ZMod P)

private theorem cast_fin_injective (l : ℕ) :
    Function.Injective (fun a : Fin l => (a.val : ZMod l)) := by
  intro a b h
  apply Fin.ext
  simpa only [ZMod.val_cast_of_lt a.isLt, ZMod.val_cast_of_lt b.isLt] using
    congrArg (fun z : ZMod l => z.val) h

/-- Equality of sums in the large modulus first gives integer equality, without wraparound.
Reducing the two separate coordinates yields equality of sums and sums of squares in the
smaller prime field. -/
theorem encode_pair_eq {l P : ℕ} [Fact l.Prime] (hl : 2 < l) (hP : 4 * l ^ 2 < P)
    {a b c d : Fin l} (heq : encode P a + encode P b = encode P c + encode P d) :
    (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  have hbound : 2 * l ^ 2 + 2 * l ^ 2 < P := by omega
  have hab : code l a + code l b < P := (Nat.add_lt_add (code_lt a) (code_lt b)).trans hbound
  have hcd : code l c + code l d < P := (Nat.add_lt_add (code_lt c) (code_lt d)).trans hbound
  have hcast : ((code l a + code l b : ℕ) : ZMod P) =
      ((code l c + code l d : ℕ) : ZMod P) := by simpa only [encode, Nat.cast_add] using heq
  have hcodes : code l a + code l b = code l c + code l d := by
    simpa only [ZMod.val_cast_of_lt hab, ZMod.val_cast_of_lt hcd] using
      congrArg (fun z : ZMod P => z.val) hcast
  obtain ⟨hsum, hrems⟩ := coord_sums_eq_of_codes_eq hcodes
  have hsum' : (a.val : ZMod l) + b.val = (c.val : ZMod l) + d.val := by
    simpa only [Nat.cast_add] using congrArg (fun z : ℕ => (z : ZMod l)) hsum
  have hsquares : (a.val : ZMod l)^2 + (b.val : ZMod l)^2 =
      (c.val : ZMod l)^2 + (d.val : ZMod l)^2 := by
    simpa only [Nat.cast_add, ZMod.natCast_mod, Nat.cast_pow] using
      congrArg (fun z : ℕ => (z : ZMod l)) hrems
  have htwo : (2 : ZMod l) ≠ 0 := by
    intro h
    have hdvd := (ZMod.natCast_eq_zero_iff 2 l).mp h
    exact (not_le_of_gt hl) (Nat.le_of_dvd (by decide : 0 < 2) hdvd)
  have hi := cast_fin_injective l
  rcases SquareSidon.pair_eq_of_sum_sq_sum htwo hsum' hsquares with ⟨hac, hbd⟩ | ⟨had, hbc⟩
  · exact Or.inl ⟨hi hac, hi hbd⟩
  · exact Or.inr ⟨hi had, hi hbc⟩

theorem encode_injective {l P : ℕ} [Fact l.Prime] (hl : 2 < l) (hP : 4 * l ^ 2 < P) :
    Function.Injective (encode P (l := l)) := by
  intro a b h
  have hs := congrArg (fun z : ZMod P => z + z) h
  rcases encode_pair_eq hl hP hs with ⟨hab, _⟩ | ⟨hab, _⟩ <;> exact hab

/-- The encoded set of slopes. -/
def slopes (l P : ℕ) : Finset (ZMod P) := Finset.univ.image (encode P (l := l))

theorem slopes_card {l P : ℕ} [Fact l.Prime] (hl : 2 < l) (hP : 4 * l ^ 2 < P) :
    (slopes l P).card = l := by
  rw [slopes, Finset.card_image_of_injective _ (encode_injective hl hP), Finset.card_univ, Fintype.card_fin]

theorem slopes_sidon {l P : ℕ} [Fact l.Prime] (hl : 2 < l) (hP : 4 * l ^ 2 < P) :
    Set.InjOn (fun s : Finset (ZMod P) => ∑ z ∈ s, z) (↑((slopes l P).powersetCard 2)) := by
  classical
  intro s hs t ht heq
  obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hs
  obtain ⟨htsub, htcard⟩ := Finset.mem_powersetCard.mp ht
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp hcard
  obtain ⟨c, d, hcd, rfl⟩ := Finset.card_eq_two.mp htcard
  have ha : a ∈ slopes l P := hsub (by simp)
  have hb : b ∈ slopes l P := hsub (by simp)
  have hc : c ∈ slopes l P := htsub (by simp)
  have hd : d ∈ slopes l P := htsub (by simp)
  obtain ⟨a', _, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨b', _, rfl⟩ := Finset.mem_image.mp hb
  obtain ⟨c', _, rfl⟩ := Finset.mem_image.mp hc
  obtain ⟨d', _, rfl⟩ := Finset.mem_image.mp hd
  simp [Finset.sum_insert, hab, hcd] at heq
  rcases encode_pair_eq hl hP heq with ⟨haa, hbb⟩ | ⟨had, hbc⟩
  · rw [haa, hbb]
  · rw [had, hbc, Finset.pair_comm]

end PrimeSidon


namespace PrimeSidon

open scoped BigOperators

/-- Choose an odd prime with enough room for both encoded summands. -/
theorem exists_prime_for_modulus (P : ℕ) (hP : 64 < P) :
    ∃ l : ℕ, l.Prime ∧ (P - 1).sqrt / 4 < l ∧ l < 2 * ((P - 1).sqrt / 4) ∧
      2 < l ∧ 4 * l ^ 2 < P := by
  let m := (P - 1).sqrt / 4
  have hs : 8 ≤ (P - 1).sqrt := Nat.le_sqrt.mpr (by omega)
  have hm : 2 ≤ m := (Nat.le_div_iff_mul_le (by decide : 0 < 4)).mpr (by omega)
  obtain ⟨l, hlprime, hml, hlm⟩ := Nat.exists_prime_lt_and_le_two_mul m (by omega)
  have hlm' : l < 2 * m := by
    rcases hlprime.eq_two_or_odd with htwo | hodd <;> omega
  refine ⟨l, hlprime, hml, hlm', by omega, ?_⟩
  have h4m : 4 * m ≤ (P - 1).sqrt := Nat.mul_div_le _ _
  have h2l : 2 * l ≤ 4 * m := by omega
  have hpowers : (2 * l) ^ 2 ≤ ((P - 1).sqrt) ^ 2 :=
    Nat.pow_le_pow_left (h2l.trans h4m) 2
  have hsquare : ((P - 1).sqrt) ^ 2 ≤ P - 1 := by
    rw [pow_two]
    exact Nat.sqrt_le _
  calc
    4 * l ^ 2 = (2 * l) ^ 2 := by ring
    _ ≤ ((P - 1).sqrt) ^ 2 := hpowers
    _ ≤ P - 1 := hsquare
    _ < P := by omega

/-- Every sufficiently large modulus has a weak Sidon set beyond the square-root threshold. -/
theorem exists_large_sidon (P : ℕ) (hP : 64 < P) :
    ∃ s : Finset (ZMod P), (P - 1).sqrt / 4 < s.card ∧
      Set.InjOn (fun t : Finset (ZMod P) => ∑ z ∈ t, z) (↑(s.powersetCard 2)) := by
  obtain ⟨l, hlprime, hsize, _, hl, hbound⟩ := exists_prime_for_modulus P hP
  let _ : Fact l.Prime := ⟨hlprime⟩
  refine ⟨slopes l P, ?_, slopes_sidon hl hbound⟩
  simpa only [slopes_card hl hbound] using hsize

end PrimeSidon
