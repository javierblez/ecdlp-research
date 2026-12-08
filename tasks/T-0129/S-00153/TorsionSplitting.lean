import Mathlib.Algebra.Group.Equiv.Defs
import Mathlib.Algebra.Group.Subgroup.Ker

namespace TorsionSplitting

/-- The subgroup of elements annihilated by multiplication by `n`. -/
def annihilated (A : Type*) [AddCommGroup A] (n : ℕ) : AddSubgroup A where
  carrier := {a | n • a = 0}
  zero_mem' := nsmul_zero n
  add_mem' := by
    intro x y hx hy
    change n • x = 0 at hx
    change n • y = 0 at hy
    change n • (x + y) = 0
    rw [nsmul_add, hx, hy, add_zero]
  neg_mem' := by
    intro x hx
    change n • x = 0 at hx
    change n • (-x) = 0
    rw [← zero_sub x, nsmul_sub, nsmul_zero, hx, sub_zero]

variable {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
variable (f : A →+ B) (n : ℕ)

/-- Restriction of `f` to the subgroup annihilated by `n`. -/
def restrict : annihilated A n →+ B := f.comp (annihilated A n).subtype

theorem restrict_surjective (hf : Function.Surjective f) (hB : ∀ b : B, n • b = 0)
    (hker : Function.Surjective (fun z : f.ker => n • z)) :
    Function.Surjective (restrict f n) := by
  intro b
  obtain ⟨x, hx⟩ := hf b
  let k : f.ker := ⟨n • x, AddMonoidHom.mem_ker.mpr (by rw [map_nsmul, hx, hB])⟩
  obtain ⟨y, hy⟩ := hker k
  have hyval : n • (y : A) = n • x := congrArg (fun z : f.ker => (z : A)) hy
  have hyker : f (y : A) = 0 := AddMonoidHom.mem_ker.mp y.property
  refine ⟨⟨x - (y : A), ?_⟩, ?_⟩
  · change n • (x - (y : A)) = 0
    rw [nsmul_sub, hyval, sub_self]
  · change f (x - (y : A)) = b
    rw [map_sub, hx, hyker, sub_zero]

theorem restrict_injective (hker : Function.Injective (fun z : f.ker => n • z)) :
    Function.Injective (restrict f n) := by
  intro x y hxy
  change f (x : A) = f (y : A) at hxy
  have hx : n • (x : A) = 0 := x.property
  have hy : n • (y : A) = 0 := y.property
  let difference : f.ker :=
    ⟨(x : A) - (y : A), AddMonoidHom.mem_ker.mpr (by rw [map_sub, hxy, sub_self])⟩
  have hann : n • difference = n • (0 : f.ker) := by
    apply Subtype.ext
    change n • ((x : A) - (y : A)) = n • (0 : A)
    rw [nsmul_sub, hx, hy, nsmul_zero, sub_zero]
  have hzero := hker hann
  apply Subtype.ext
  exact sub_eq_zero.mp (congrArg (fun z : f.ker => (z : A)) hzero)

/-- Each element of `B` has exactly one lift annihilated by `n`. -/
theorem unique_torsion_lift (hf : Function.Surjective f) (hB : ∀ b : B, n • b = 0)
    (hker : Function.Bijective (fun z : f.ker => n • z)) (b : B) :
    ∃! a : A, f a = b ∧ n • a = 0 := by
  obtain ⟨x, hx⟩ := restrict_surjective f n hf hB hker.2 b
  change f (x : A) = b at hx
  refine ⟨(x : A), ⟨hx, x.property⟩, ?_⟩
  rintro y ⟨hy, hyann⟩
  let lift : annihilated A n := ⟨y, hyann⟩
  have hlift : restrict f n lift = restrict f n x := hy.trans hx.symm
  exact congrArg (fun z : annihilated A n => (z : A)) (restrict_injective f n hker.1 hlift)

variable (hf : Function.Surjective f) (hB : ∀ b : B, n • b = 0)
  (hker : Function.Bijective (fun z : f.ker => n • z))

/-- Restriction of `f` yields a bundled additive equivalence onto `B`. -/
noncomputable def torsionEquiv : annihilated A n ≃+ B :=
  AddEquiv.ofBijective (restrict f n)
    ⟨restrict_injective f n hker.1, restrict_surjective f n hf hB hker.2⟩

/-- The additive section given by the unique lifts annihilated by `n`. -/
noncomputable def torsionSection : B →+ A :=
  (annihilated A n).subtype.comp (torsionEquiv f n hf hB hker).symm.toAddMonoidHom

theorem section_rightInverse : Function.RightInverse (torsionSection f n hf hB hker) f :=
  (torsionEquiv f n hf hB hker).apply_symm_apply

theorem nsmul_section (b : B) : n • torsionSection f n hf hB hker b = 0 :=
  ((torsionEquiv f n hf hB hker).symm b).property

/-- A homomorphism to a group with trivial `n`-torsion vanishes on the section. -/
theorem comp_section_eq_zero (g : A →+ C) (hC : ∀ c : C, n • c = 0 → c = 0) :
    g.comp (torsionSection f n hf hB hker) = 0 := by
  apply AddMonoidHom.ext
  intro b
  change g (torsionSection f n hf hB hker b) = 0
  apply hC
  rw [← map_nsmul, nsmul_section, map_zero]

end TorsionSplitting
