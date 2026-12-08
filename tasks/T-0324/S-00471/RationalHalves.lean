import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Data.Set.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.Ring.Commute
import Mathlib.Tactic.FieldSimp
import Mathlib.GroupTheory.Index
import Mathlib.Tactic.Abel
import Mathlib.Tactic.IntervalCases
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.Data.Fintype.Option
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Card

/-! Rational halves of split two-torsion on smooth Weierstrass curves. -/

namespace SplitHalve

variable {K : Type*} [Field K]

/-- Tangent slope on y²=z(z+d)(z+e). -/
def slope (d e z y : K) : K := (3*z^2 + 2*(d+e)*z + d*e) / (2*y)

def doubleX (d e z y : K) : K := (slope d e z y)^2 - (d+e) - 2*z

def doubleY (d e z y : K) : K := slope d e z y * (z-doubleX d e z y) - y

/-- The point is on the curve, has a finite tangent slope, and doubles to (0,0). -/
def Halves (d e z y : K) : Prop :=
  y^2 = z*(z+d)*(z+e) ∧ y ≠ 0 ∧ doubleX d e z y = 0 ∧ doubleY d e z y = 0

theorem halves_iff (d e z y : K) (h2 : (2 : K) ≠ 0)
    (hd : d ≠ 0) (he : e ≠ 0) (hne : d-e ≠ 0) :
    Halves d e z y ↔ ∃ u v : K, u^2=d ∧ v^2=e ∧ z=u*v ∧ y=u*v*(u+v) := by
  constructor
  · rintro ⟨hc, hy, hx, hY⟩
    let m := slope d e z y
    have hmsq : m^2 = d+e+2*z := by
      change m^2-(d+e)-2*z=0 at hx
      linear_combination hx
    have hmz : m*z=y := by
      unfold doubleY at hY
      rw [hx, sub_zero] at hY
      exact sub_eq_zero.mp hY
    have hz : z ≠ 0 := fun h => hy (by rw [← hmz, h, mul_zero])
    have hm : m ≠ 0 := fun h => hy (by rw [← hmz, h, zero_mul])
    have hzero : z*(z^2-d*e)=0 := by
      rw [← hmz] at hc
      linear_combination hc - z^2*hmsq
    have hzsq : z^2=d*e := sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left hz)
    refine ⟨(d+z)/m, (e+z)/m, ?_, ?_, ?_, ?_⟩
    · rw [div_pow]
      apply (div_eq_iff (pow_ne_zero 2 hm)).mpr
      linear_combination hzsq - d*hmsq
    · rw [div_pow]
      apply (div_eq_iff (pow_ne_zero 2 hm)).mpr
      linear_combination hzsq - e*hmsq
    · rw [div_mul_div_comm]
      apply (eq_div_iff (mul_ne_zero hm hm)).mpr
      linear_combination hzsq + z*hmsq
    · have hprod : (d+z)/m * ((e+z)/m) = z := by
        rw [div_mul_div_comm]
        apply (div_eq_iff (mul_ne_zero hm hm)).mpr
        linear_combination -hzsq - z*hmsq
      have hsum : (d+z)/m + (e+z)/m = m := by
        rw [← add_div]
        apply (div_eq_iff hm).mpr
        linear_combination -hmsq
      rw [hprod, hsum, mul_comm, hmz]
  · rintro ⟨u,v, rfl,rfl,rfl,rfl⟩
    have hu : u ≠ 0 := fun h => hd (by simp [h])
    have hv : v ≠ 0 := fun h => he (by simp [h])
    have hsum : u+v ≠ 0 := by
      intro h
      have hu' := eq_neg_iff_add_eq_zero.mpr h
      apply hne
      rw [hu']
      ring
    have hy := mul_ne_zero (mul_ne_zero hu hv) hsum
    have hs : slope (u^2) (v^2) (u*v) (u*v*(u+v)) = u+v := by
      unfold slope
      apply (div_eq_iff (mul_ne_zero h2 hy)).mpr
      ring
    have hx : doubleX (u^2) (v^2) (u*v) (u*v*(u+v)) = 0 := by
      unfold doubleX
      rw [hs]
      ring
    refine ⟨by ring, hy, hx, ?_⟩
    unfold doubleY
    rw [hx, hs]
    ring

end SplitHalve

namespace SplitHalve

variable {K : Type*} [Field K]

def shortSlope (i j k x y : K) : K := (3*x^2 + (i*j+j*k+k*i))/(2*y)

def shortDoubleX (i j k x y : K) : K := (shortSlope i j k x y)^2 - 2*x

def shortDoubleY (i j k x y : K) : K :=
  shortSlope i j k x y * (x-shortDoubleX i j k x y) - y

/-- Doubling in the original coordinates of y²=(x−i)(x−j)(x−k),
when i+j+k=0 removes the quadratic term. The designated target is (i,0). -/
def ShortHalf (i j k x y : K) : Prop :=
  y^2 = (x-i)*(x-j)*(x-k) ∧ y ≠ 0 ∧ shortDoubleX i j k x y = i ∧
    shortDoubleY i j k x y = 0

theorem shortHalf_iff_halves (i j k x y : K) (hs : i+j+k=0) :
    ShortHalf i j k x y ↔ Halves (i-j) (i-k) (x-i) y := by
  have hk : k = -i-j := by linear_combination hs
  have hcurve : (x-i)*((x-i)+(i-j))*((x-i)+(i-k)) = (x-i)*(x-j)*(x-k) := by ring
  have hm : slope (i-j) (i-k) (x-i) y = shortSlope i j k x y := by
    unfold slope shortSlope
    rw [hk]
    congr 1
    ring
  have hx : doubleX (i-j) (i-k) (x-i) y = shortDoubleX i j k x y - i := by
    unfold doubleX shortDoubleX
    rw [hm, hk]
    ring
  have hy : doubleY (i-j) (i-k) (x-i) y = shortDoubleY i j k x y := by
    unfold doubleY shortDoubleY
    rw [hx, hm]
    ring
  unfold ShortHalf Halves
  rw [hcurve, hx, hy, sub_eq_zero]

theorem shortHalf_iff_signed_roots (i j k x y : K) (hs : i+j+k=0)
    (h2 : (2 : K) ≠ 0) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    ShortHalf i j k x y ↔ ∃ u v : K,
      u^2=i-j ∧ v^2=i-k ∧ x=i+u*v ∧ y=u*v*(u+v) := by
  have hdiff : i-j-(i-k) ≠ 0 := by
    rwa [show i-j-(i-k)=k-j by ring, sub_ne_zero, ne_comm]
  rw [shortHalf_iff_halves i j k x y hs, halves_iff _ _ _ _ h2 (sub_ne_zero.mpr hij)
    (sub_ne_zero.mpr hik) hdiff]
  constructor
  · rintro ⟨u,v,hu,hv,hx,hy⟩
    exact ⟨u,v,hu,hv,by linear_combination hx,hy⟩
  · rintro ⟨u,v,hu,hv,hx,hy⟩
    exact ⟨u,v,hu,hv,by linear_combination hx,hy⟩

end SplitHalve

namespace SplitHalveFour

variable {K : Type*} [Field K]

def coord (u v : K) : K × K := (u*v, u*v*(u+v))

def outputs (d e : K) : Set (K × K) :=
  {P | ∃ u v, u^2 = d ∧ v^2 = e ∧ coord u v = P}

noncomputable def signs (u : K) : Finset K := by
  classical
  exact {u, -u}

theorem mem_signs {u x : K} : x ∈ signs u ↔ x^2 = u^2 := by
  classical
  simp [signs, sq_eq_sq_iff_eq_or_eq_neg]

noncomputable def four (u v : K) : Finset (K × K) := by
  classical
  exact ((signs u).product (signs v)).image fun w => coord w.1 w.2

theorem outputs_eq_four (u v : K) : outputs (u^2) (v^2) = ↑(four u v) := by
  classical
  ext P
  constructor
  · rintro ⟨x, y, hx, hy, hP⟩
    exact Finset.mem_image.mpr ⟨(x, y),
      Finset.mem_product.mpr ⟨mem_signs.mpr hx, mem_signs.mpr hy⟩, hP⟩
  · intro h
    obtain ⟨⟨x, y⟩, hxy, hP⟩ := Finset.mem_image.mp (show P ∈ four u v from h)
    exact ⟨x, y, mem_signs.mp (Finset.mem_product.mp hxy).1,
      mem_signs.mp (Finset.mem_product.mp hxy).2, hP⟩

/-- In the nondegenerate case the two coordinates recover the ordered roots. -/
theorem recover (u v : K) (hu : u ≠ 0) (hv : v ≠ 0) (hne : u^2 ≠ v^2) :
    ((u^2+(coord u v).1) / ((coord u v).2 / (coord u v).1),
     (v^2+(coord u v).1) / ((coord u v).2 / (coord u v).1)) = (u, v) := by
  have hs : u + v ≠ 0 := by
    intro h
    exact hne (sq_eq_sq_iff_eq_or_eq_neg.mpr (Or.inr (eq_neg_iff_add_eq_zero.mpr h)))
  apply Prod.ext
  all_goals dsimp [coord]
  all_goals field_simp [hu, hv, hs]
  ring

private theorem signs_card (u : K) (h2 : (2 : K) ≠ 0) (hu : u ≠ 0) :
    (signs u).card = 2 := by
  classical
  apply Finset.card_pair_eq_two_iff.mpr
  intro h
  exact (mul_ne_zero h2 hu) ((two_mul u).trans (eq_neg_iff_add_eq_zero.mp h))

theorem four_card (u v : K) (h2 : (2 : K) ≠ 0) (hu : u ≠ 0) (hv : v ≠ 0)
    (hne : u^2 ≠ v^2) : (four u v).card = 4 := by
  classical
  have undo (w : K × K) (hw : w ∈ (signs u).product (signs v)) :
      ((u^2+(coord w.1 w.2).1) / ((coord w.1 w.2).2 / (coord w.1 w.2).1),
       (v^2+(coord w.1 w.2).1) / ((coord w.1 w.2).2 / (coord w.1 w.2).1)) = w := by
    obtain ⟨x, y⟩ := w
    have hx : x^2 = u^2 := mem_signs.mp (Finset.mem_product.mp hw).1
    have hy : y^2 = v^2 := mem_signs.mp (Finset.mem_product.mp hw).2
    have hx0 : x ≠ 0 := fun h => (pow_ne_zero 2 hu) (by simpa [h] using hx.symm)
    have hy0 : y ≠ 0 := fun h => (pow_ne_zero 2 hv) (by simpa [h] using hy.symm)
    simpa only [hx, hy] using recover x y hx0 hy0 (by rwa [hx, hy])
  have hi : Set.InjOn (fun w : K × K => coord w.1 w.2)
      ((signs u).product (signs v) : Finset (K × K)) := by
    intro w hw t ht h
    change coord w.1 w.2 = coord t.1 t.2 at h
    have hw' := undo w hw
    rw [h] at hw'
    exact hw'.symm.trans (undo t ht)
  unfold four
  rw [Finset.card_image_iff.mpr hi]
  calc
    _ = (signs u).card * (signs v).card := Finset.card_product _ _
    _ = 4 := by rw [signs_card u h2 hu, signs_card v h2 hv]

theorem outputs_ncard (d e u v : K) (h2 : (2 : K) ≠ 0) (hd : d ≠ 0) (he : e ≠ 0)
    (hne : d ≠ e) (hu : u^2 = d) (hv : v^2 = e) : (outputs d e).ncard = 4 := by
  subst d
  subst e
  rw [outputs_eq_four, Set.ncard_coe_finset]
  exact four_card u v h2 (fun h => hd (by simp [h])) (fun h => he (by simp [h])) hne

theorem outputs_empty_of_nonsquare (d e : K)
    (h : (¬ ∃ u : K, u^2 = d) ∨ (¬ ∃ v : K, v^2 = e)) :
    outputs d e = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro P ⟨u, v, hu, hv, _⟩
  exact h.elim (fun h' => h' ⟨u, hu⟩) (fun h' => h' ⟨v, hv⟩)

end SplitHalveFour

namespace SplitHalveGroup

variable (G : Type*) [AddCommGroup G]

/-- The rational n-torsion group inside the given group of rational points. -/
def torsion (n : ℕ) : AddSubgroup G := (nsmulAddMonoidHom (α := G) n).ker

private theorem four_eq_twice_twice (x : G) : (4 : ℕ) • x = 2 • (2 • x) := by abel

/-- Doubling a 4-torsion point lands in the rational 2-torsion subgroup. -/
def doubleOnFour : torsion G 4 →+ torsion G 2 where
  toFun x := ⟨(2 : ℕ) • (x : G), by
    change 2 • (2 • (x : G)) = 0
    rw [← four_eq_twice_twice]
    exact x.property⟩
  map_zero' := by apply Subtype.ext; simp
  map_add' x y := by apply Subtype.ext; exact nsmul_add .. 

/-- The rationally halvable 2-torsion points form the image subgroup. -/
def halvable : AddSubgroup (torsion G 2) := (doubleOnFour G).range

theorem mem_halvable_iff (t : torsion G 2) :
    t ∈ halvable G ↔ ∃ z : G, (2 : ℕ) • z = (t : G) := by
  change (∃ z : torsion G 4, doubleOnFour G z = t) ↔ _
  constructor
  · rintro ⟨z, hz⟩
    exact ⟨z.val, congrArg Subtype.val hz⟩
  · rintro ⟨z,hz⟩
    have hz4 : z ∈ torsion G 4 := by
      change (4 : ℕ) • z = 0
      rw [four_eq_twice_twice, hz]
      exact t.property
    exact ⟨⟨z,hz4⟩, Subtype.ext hz⟩

/-- Translation by a witness identifies every nonempty doubling fiber with rational 2-torsion. -/
def fiberEquiv (t z : G) (hz : (2 : ℕ) • z = t) :
    {x : G // (2 : ℕ) • x = t} ≃ torsion G 2 where
  toFun x := ⟨x.val-z, by
    change (2 : ℕ) • (x.val-z) = 0
    rw [nsmul_sub, x.property, hz, sub_self]⟩
  invFun u := ⟨u.val+z, by
    have hu : (2 : ℕ) • u.val = 0 := u.property
    rw [nsmul_add, hu, hz, zero_add]⟩
  left_inv x := Subtype.ext (sub_add_cancel x.val z)
  right_inv u := Subtype.ext (add_sub_cancel_right u.val z)

theorem fiber_card_of_witness (t z : G) (hz : (2 : ℕ) • z = t) :
    Nat.card {x : G // (2 : ℕ) • x = t} = Nat.card (torsion G 2) :=
  Nat.card_congr (fiberEquiv G t z hz)

/-- Forget the witness of 4-torsion on the kernel of restricted doubling. -/
def kernelEquivTwo : (doubleOnFour G).ker ≃ torsion G 2 where
  toFun x := ⟨x.val.val, congrArg Subtype.val
    (show doubleOnFour G x.val = 0 from x.property)⟩
  invFun u := by
    have hu : (2 : ℕ) • u.val = 0 := u.property
    have hu4 : u.val ∈ torsion G 4 := by
      change (4 : ℕ) • u.val = 0
      rw [four_eq_twice_twice, hu, nsmul_zero]
    exact ⟨⟨u.val, hu4⟩, Subtype.ext hu⟩
  left_inv x := rfl
  right_inv u := rfl

theorem four_card_eq :
    Nat.card (torsion G 4) = Nat.card (torsion G 2) * Nat.card (halvable G) := by
  have hc := (AddSubgroup.card_ker_mul_card_range (doubleOnFour G)).symm
  rw [Nat.card_congr (kernelEquivTwo G)] at hc
  exact hc

private theorem divisor_four (n : ℕ) (hn : n ∣ 4) : n = 1 ∨ n = 2 ∨ n = 4 := by
  have hle : n ≤ 4 := Nat.le_of_dvd (by decide : 0 < 4) hn
  interval_cases n <;> simp_all

theorem halvable_card_cases [Finite G] (h2 : Nat.card (torsion G 2) = 4) :
    Nat.card (halvable G) = 1 ∨ Nat.card (halvable G) = 2 ∨ Nat.card (halvable G) = 4 := by
  apply divisor_four
  rw [← h2]
  exact (halvable G).card_addSubgroup_dvd_card

theorem four_card_cases [Finite G] (h2 : Nat.card (torsion G 2) = 4) :
    Nat.card (torsion G 4) = 4 ∨ Nat.card (torsion G 4) = 8 ∨ Nat.card (torsion G 4) = 16 := by
  rw [four_card_eq, h2]
  rcases halvable_card_cases G h2 with h | h | h <;> omega

theorem four_halves_of_halvable (h2 : Nat.card (torsion G 2) = 4) (t : torsion G 2)
    (ht : t ∈ halvable G) : Nat.card {x : G // (2 : ℕ) • x = (t : G)} = 4 := by
  obtain ⟨z, hz⟩ := (mem_halvable_iff G t).mp ht
  exact (fiber_card_of_witness G t z hz).trans h2

theorem no_halves_of_not_halvable (t : torsion G 2) (ht : t ∉ halvable G) :
    IsEmpty {x : G // (2 : ℕ) • x = (t : G)} :=
  ⟨fun z => ht ((mem_halvable_iff G t).mpr ⟨z.val, z.property⟩)⟩

/-- After omitting the neutral point, zero, one or three nontrivial
rational 2-torsion points are divisible by two in the rational group. -/
theorem nonzero_halvable_card_cases [Finite G] (h2 : Nat.card (torsion G 2) = 4) :
    Nat.card (halvable G) - 1 = 0 ∨ Nat.card (halvable G) - 1 = 1 ∨
      Nat.card (halvable G) - 1 = 3 := by
  rcases halvable_card_cases G h2 with h | h | h <;> omega

end SplitHalveGroup

namespace SplitHalveCurve
variable {K : Type*} [Field K]

/-- After translating the chosen root to zero, the curve is y²=z(z+d)(z+e). -/
def model (d e : K) : WeierstrassCurve.Affine K := ⟨0,d+e,0,d*e,0⟩

theorem coordinate_translation (i j k x : K) :
    (x-i)*(x-j)*(x-k)=(x-i)*((x-i)+(i-j))*((x-i)+(i-k)) := by ring

theorem eqn (d e x y : K) : (model d e).Equation x y ↔
    y^2=x*(x+d)*(x+e) := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp only [model, zero_mul, add_zero]
  ring_nf

theorem ns_at_root (d e x : K) (hd : d≠0) (he : e≠0) (hne : d≠e)
    (hx : x=0 ∨ x= -d ∨ x= -e) : (model d e).Nonsingular x 0 := by
  rw [WeierstrassCurve.Affine.nonsingular_iff', eqn]
  refine ⟨?_, Or.inl ?_⟩
  · rcases hx with rfl | rfl | rfl <;> simp
  · simp only [model, zero_mul, zero_sub, neg_ne_zero]
    rcases hx with rfl | rfl | rfl
    · simpa using mul_ne_zero hd he
    · convert mul_ne_zero hd (sub_ne_zero.mpr hne) using 1; ring
    · convert mul_ne_zero he (sub_ne_zero.mpr (Ne.symm hne)) using 1; ring

def rootPt (d e x : K) (h : (model d e).Nonsingular x 0) : (model d e).Point := .some x 0 h

theorem finite_points (d e : K) [Finite K] : Finite (model d e).Point :=
  by
    let _ : Finite (WithZero {xy : K × K // (model d e).Nonsingular xy.1 xy.2}) :=
      inferInstanceAs (Finite (Option {xy : K × K // (model d e).Nonsingular xy.1 xy.2}))
    exact Finite.of_equiv _ (WeierstrassCurve.Affine.nonsingularPointEquiv (model d e)).symm

theorem two_some_iff [DecidableEq K] (d e x y : K) (h2 : (2:K)≠0)
    (h : (model d e).Nonsingular x y) :
    2 • (WeierstrassCurve.Affine.Point.some x y h) = 0 ↔ y=0 := by
  rw [two_nsmul]
  constructor
  · intro hsum
    by_contra hy
    have hh : y ≠ (model d e).negY x y := by
      intro hh
      simp only [WeierstrassCurve.Affine.negY, model, zero_mul, sub_zero] at hh
      exact (mul_ne_zero h2 hy) (by linear_combination hh)
    rw [WeierstrassCurve.Affine.Point.add_self_of_Y_ne hh] at hsum
    exact WeierstrassCurve.Affine.Point.some_ne_zero _ hsum
  · rintro rfl
    apply WeierstrassCurve.Affine.Point.add_self_of_Y_eq
    simp [WeierstrassCurve.Affine.negY, model]

noncomputable def branchPoints [DecidableEq K] (d e : K)
    (hd : d≠0) (he : e≠0) (hne : d≠e) : Finset (model d e).Point :=
  {0, rootPt d e 0 (ns_at_root d e _ hd he hne (Or.inl rfl)),
    rootPt d e (-d) (ns_at_root d e _ hd he hne (Or.inr (Or.inl rfl))),
    rootPt d e (-e) (ns_at_root d e _ hd he hne (Or.inr (Or.inr rfl)))}

theorem mem_branch [DecidableEq K] (d e : K) (h2 : (2:K)≠0)
    (hd : d≠0) (he : e≠0) (hne : d≠e) (P : (model d e).Point) :
    P ∈ branchPoints d e hd he hne ↔ 2 • P = 0 := by
  cases P with
  | zero => simp [branchPoints, ← WeierstrassCurve.Affine.Point.zero_def]
  | some x y h =>
    rw [two_some_iff d e x y h2 h]
    simp only [branchPoints, rootPt, Finset.mem_insert, Finset.mem_singleton,
      WeierstrassCurve.Affine.Point.some_ne_zero, false_or,
      WeierstrassCurve.Affine.Point.some.injEq]
    constructor
    · rintro (⟨_, hy⟩ | ⟨_, hy⟩ | ⟨_, hy⟩) <;> exact hy
    · rintro rfl
      have hh := (eqn d e x 0).mp h.1
      have hr : x=0 ∨ x= -d ∨ x= -e := by
        simpa [mul_eq_zero, add_eq_zero_iff_eq_neg, or_assoc] using hh.symm
      rcases hr with hr | hr | hr
      · exact Or.inl ⟨hr,rfl⟩
      · exact Or.inr (Or.inl ⟨hr,rfl⟩)
      · exact Or.inr (Or.inr ⟨hr,rfl⟩)

theorem branch_card [DecidableEq K] (d e : K) (hd : d≠0) (he : e≠0) (hne : d≠e) :
    (branchPoints d e hd he hne).card = 4 := by
  classical
  simp [branchPoints, rootPt, WeierstrassCurve.Affine.Point.zero_def,
    hd, he, hne]

theorem two_card [DecidableEq K] (d e : K) (h2 : (2:K)≠0)
    (hd : d≠0) (he : e≠0) (hne : d≠e) :
    Nat.card {P : (model d e).Point // 2 • P = 0} = 4 := by
  let t := branchPoints d e hd he hne
  have E : {P : (model d e).Point // 2 • P = 0} ≃ ↥t :=
    Equiv.subtypeEquivProp (funext fun p => propext (mem_branch d e h2 hd he hne p).symm)
  exact (Nat.card_congr E).trans ((Nat.card_eq_fintype_card).trans
    ((Fintype.card_coe t).trans (branch_card d e hd he hne)))
end SplitHalveCurve

namespace SplitHalveCurve

open WeierstrassCurve.Affine

variable {K : Type*} [Field K]

private theorem model_equation (d e z y : K) :
    (model d e).Equation z y ↔ y^2 = z*(z+d)*(z+e) := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp only [model, zero_mul, add_zero]
  constructor <;> intro h <;> linear_combination h

theorem smooth_of_equation_of_y_ne {d e z y : K}
    (h2 : (2 : K) ≠ 0) (hy : y ≠ 0) (hc : y^2 = z*(z+d)*(z+e)) :
    (model d e).Nonsingular z y := by
  apply ((model d e).nonsingular_iff' z y).mpr
  exact ⟨(model_equation d e z y).mpr hc, Or.inr (by simpa [model] using mul_ne_zero h2 hy)⟩

theorem origin_smooth_of_nonzero {d e : K} (hd : d ≠ 0) (he : e ≠ 0) :
    (model d e).Nonsingular 0 0 := by
  apply ((model d e).nonsingular_iff' 0 0).mpr
  exact ⟨(model_equation d e 0 0).mpr (by simp), Or.inl (by simpa [model] using mul_ne_zero hd he)⟩

private theorem negY_model (d e z y : K) : (model d e).negY z y = -y := by
  simp [WeierstrassCurve.Affine.negY, model]

private theorem slope_model [DecidableEq K] {d e z y : K} (hn : y ≠ (model d e).negY z y) :
    (model d e).slope z z y y = SplitHalve.slope d e z y := by
  rw [slope_of_Y_ne rfl hn, negY_model, SplitHalve.slope]
  simp only [model, zero_mul, sub_zero, sub_neg_eq_add, two_mul]

private theorem x_model (d e z y : K) :
    (model d e).addX z z (SplitHalve.slope d e z y) = SplitHalve.doubleX d e z y := by
  simp only [addX, model, zero_mul, add_zero, SplitHalve.doubleX]
  ring

private theorem y_model (d e z y : K) :
    (model d e).addY z z y (SplitHalve.slope d e z y) = SplitHalve.doubleY d e z y := by
  rw [addY, negY_model, negAddY, x_model, SplitHalve.doubleY]
  ring

/-- Equivalence with doubling in the additive group of actual nonsingular points. -/
theorem twice_some_eq_iff_halves [DecidableEq K] {d e z y : K} (h2 : (2 : K) ≠ 0)
    (hP : (model d e).Nonsingular z y) (hT : (model d e).Nonsingular 0 0) :
    (2 : ℕ) • Point.some z y hP = Point.some 0 0 hT ↔ SplitHalve.Halves d e z y := by
  have hc := (model_equation d e z y).mp hP.1
  rw [two_nsmul]
  by_cases hy : y = 0
  · have hself : y = (model d e).negY z y := by rw [negY_model, hy, neg_zero]
    rw [Point.add_self_of_Y_eq hself]
    exact ⟨fun h => (Point.some_ne_zero hT h.symm).elim, fun h => (h.2.1 hy).elim⟩
  · have hn : y ≠ (model d e).negY z y := by
      rw [negY_model]
      intro heq
      have hsum : y+y=0 := eq_neg_iff_add_eq_zero.mp heq
      exact (mul_ne_zero h2 hy) (by rwa [two_mul])
    rw [Point.add_self_of_Y_ne hn, Point.some.injEq]
    rw [slope_model hn, x_model, y_model]
    exact ⟨fun h => ⟨hc,hy,h⟩, fun h => h.2.2⟩

/-- Every field-rational candidate is included: the point at infinity doubles to itself. -/
theorem exists_twice_target_iff_squares [DecidableEq K] {d e : K} (h2 : (2 : K) ≠ 0)
    (hd : d ≠ 0) (he : e ≠ 0) (hne : d-e ≠ 0) (hT : (model d e).Nonsingular 0 0) :
    (∃ P : (model d e).Point, (2 : ℕ) • P = Point.some 0 0 hT) ↔
      IsSquare d ∧ IsSquare e := by
  constructor
  · rintro ⟨P,hP⟩
    cases P with
    | zero =>
      change (2 : ℕ) • (0 : (model d e).Point) = Point.some 0 0 hT at hP
      rw [nsmul_zero] at hP
      exact (Point.some_ne_zero hT hP.symm).elim
    | some z y hp =>
      have h := (twice_some_eq_iff_halves h2 hp hT).mp hP
      obtain ⟨u,v,hu,hv,_,_⟩ := (SplitHalve.halves_iff d e z y h2 hd he hne).mp h
      exact ⟨(isSquare_iff_exists_sq d).mpr ⟨u,hu.symm⟩,
        (isSquare_iff_exists_sq e).mpr ⟨v,hv.symm⟩⟩
  · rintro ⟨hu,hv⟩
    obtain ⟨u,hu⟩ := (isSquare_iff_exists_sq d).mp hu
    obtain ⟨v,hv⟩ := (isSquare_iff_exists_sq e).mp hv
    have h := (SplitHalve.halves_iff d e (u*v) (u*v*(u+v)) h2 hd he hne).mpr
      ⟨u,v,hu.symm,hv.symm,rfl,rfl⟩
    have hp := smooth_of_equation_of_y_ne h2 h.2.1 h.1
    exact ⟨Point.some _ _ hp, (twice_some_eq_iff_halves h2 hp hT).mpr h⟩

end SplitHalveCurve

namespace SplitHalveExamples

/-- The finite-field squares, including zero for the root being tested. -/
def squares (p : ℕ) [NeZero p] : Finset (ZMod p) :=
  Finset.univ.image (fun z : ZMod p => z^2)

/-- The three rational roots whose differences from both other roots are squares.
The self-difference contributes zero automatically. -/
def qualifyingRoots {p : ℕ} [NeZero p] (a b c : ZMod p) : Finset (ZMod p) :=
  ({a,b,c} : Finset (ZMod p)).filter (fun e =>
    e-a ∈ squares p ∧ e-b ∈ squares p ∧ e-c ∈ squares p)

theorem mem_squares {p : ℕ} [NeZero p] {x : ZMod p} :
    x ∈ squares p ↔ ∃ z : ZMod p, z^2 = x := by
  simp [squares, Finset.mem_image]

theorem qualifying_iff {p : ℕ} [NeZero p] (a b c e : ZMod p) :
    e ∈ qualifyingRoots a b c ↔
      e ∈ ({a,b,c} : Finset (ZMod p)) ∧ (∃ z, z^2 = e-a) ∧
        (∃ z, z^2 = e-b) ∧ (∃ z, z^2 = e-c) := by
  simp only [qualifyingRoots, Finset.mem_filter, mem_squares]

theorem p5_no_roots : qualifyingRoots (0 : ZMod 5) 2 3 = ∅ := by decide
theorem p5_one_root : qualifyingRoots (0 : ZMod 5) 1 4 = {0} := by decide
theorem p13_three_roots : qualifyingRoots (2 : ZMod 13) 5 6 = {2,5,6} := by decide

/-- The three examples feed 0, 1 and 3 nonidentity points into the halving criterion. -/
theorem example_counts :
    (qualifyingRoots (0 : ZMod 5) 2 3).card = 0 ∧
    (qualifyingRoots (0 : ZMod 5) 1 4).card = 1 ∧
    (qualifyingRoots (2 : ZMod 13) 5 6).card = 3 := by decide

/-- Each split cubic describes the stated short model over its own ground field. -/
theorem example_equations :
    (∀ x : ZMod 5, x*(x-2)*(x-3) = x^3+x) ∧
    (∀ x : ZMod 5, x*(x-1)*(x-4) = x^3+4*x) ∧
    (∀ x : ZMod 13, (x-2)*(x-5)*(x-6) = x^3+5) := by decide

end SplitHalveExamples
namespace SplitHalveCurve
variable {K : Type*} [Field K] [DecidableEq K]

/-- Every nonempty doubling fiber of the actual group has exactly four rational points. -/
theorem curve_fiber_card (d e : K) (h2 : (2:K)≠0) (hd : d≠0) (he : e≠0) (hne : d≠e)
    (P Q : (model d e).Point) (hQ : (2:ℕ) • Q = P) :
    Nat.card {X : (model d e).Point // (2:ℕ) • X = P} = 4 :=
  (SplitHalveGroup.fiber_card_of_witness _ P Q hQ).trans (two_card d e h2 hd he hne)

/-- The group count uses the actual nonsingular points, including infinity. -/
theorem curve_four_card [Finite K] (d e : K) (h2 : (2:K)≠0)
    (hd : d≠0) (he : e≠0) (hne : d≠e) :
    let G := (model d e).Point
    Nat.card (SplitHalveGroup.torsion G 4) = 4 ∨
    Nat.card (SplitHalveGroup.torsion G 4) = 8 ∨
    Nat.card (SplitHalveGroup.torsion G 4) = 16 := by
  let _ : Finite (model d e).Point := finite_points d e
  exact SplitHalveGroup.four_card_cases _ (two_card d e h2 hd he hne)

theorem translated_curve_four_card [Finite K] (i j k : K) (h2 : (2:K)≠0)
    (hij : i≠j) (hik : i≠k) (hjk : j≠k) :
    let G := (model (i-j) (i-k)).Point
    Nat.card (SplitHalveGroup.torsion G 4) = 4 ∨
    Nat.card (SplitHalveGroup.torsion G 4) = 8 ∨
    Nat.card (SplitHalveGroup.torsion G 4) = 16 := by
  apply curve_four_card _ _ h2 (sub_ne_zero.mpr hij) (sub_ne_zero.mpr hik)
  exact fun h => hjk (sub_right_inj.mp h)

end SplitHalveCurve

