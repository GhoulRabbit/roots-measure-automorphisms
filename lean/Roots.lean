import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Order.Hom.BoundedLattice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.ByContra
import Mathlib.Dynamics.PeriodicPts.Defs

/-!
# Roots of measure-preserving transformations

The underlying space is a complete separable atomless probability algebra.
The theorem statements use its group of mass-preserving order automorphisms.
The weak topology is characterized by the symmetric-difference criterion in
`Roots.weak_tendsto_measure`. See `Roots.theoremOne`, `Roots.multiplicity_criterion`
and `Roots.theoremFour`. The two cited inputs are explicit
propositions. `Roots.FRWTrees` is part A of the unit-interval restatement of
the Foreman–Rudolph–Weiss theorem. `Roots.King` is used only for comeagreness.
`Roots.global_from_trees` and `Roots.local_from_trees` include the continuous
reduction from arbitrary analytic subsets of Baire space to the specific tree
space in the reference. The final two results transport the statements along
any given topological group identification with a point-transformation model.

The local proof works directly with repeated copies of the target transformation.
It gives the quantitative estimate `Roots.padded_estimate` on any finite set
of tests without a periodic-approximation argument.
-/

/- 1. Probability Algebra -/
noncomputable section
namespace Roots
open Set Filter Topology

/-- Finite-measure-algebra facts used by the reductions. Events have already
been identified modulo null symmetric difference. -/
class Prob (X : Type) [BooleanAlgebra X] where
  mass : X → ℝ
  strict : StrictMono mass
  bot : mass ⊥ = 0
  top : mass ⊤ = 1
  modular : ∀ x y, mass (x ⊔ y) + mass (x ⊓ y) = mass x + mass y

export Prob (mass)
attribute [simp] Prob.bot Prob.top

variable {X Y : Type} [BooleanAlgebra X] [BooleanAlgebra Y] [Prob X] [Prob Y]

theorem mass_le {x y : X} (h : x ≤ y) : mass x ≤ mass y := Prob.strict.monotone h
theorem mass_nonneg (x : X) : 0 ≤ mass x := by simpa using mass_le (bot_le : ⊥ ≤ x)
theorem mass_le_one (x : X) : mass x ≤ 1 := by simpa using mass_le (le_top : x ≤ ⊤)
theorem mass_pos {x : X} (hx : x ≠ ⊥) : 0 < mass x := by
  simpa using Prob.strict (bot_lt_iff_ne_bot.mpr hx)
theorem bottom_ne_top (X : Type) [BooleanAlgebra X] [Prob X] : (⊥ : X) ≠ ⊤ := by
  intro h
  simpa using congrArg (mass (X := X)) h

theorem mass_add {x y : X} (hd : Disjoint x y) : mass (x ⊔ y) = mass x + mass y := by
  simpa only [hd.eq_bot,Prob.bot,add_zero] using Prob.modular x y

theorem mass_compl (x : X) : mass xᶜ = 1 - mass x := by
  have h := Prob.modular x xᶜ
  simp at h
  linarith

def gap (x y : X) := mass x + mass y - 2 * mass (x ⊓ y)

theorem gap_symm (x y : X) : gap x y = gap y x := by unfold gap; rw [inf_comm,add_comm]
@[simp] theorem gap_self (x : X) : gap x x = 0 := by simp [gap]; ring
theorem gap_nonneg (x y : X) : 0 ≤ gap x y := by
  unfold gap
  linarith [mass_le (inf_le_left : x ⊓ y ≤ x),mass_le (inf_le_right : x ⊓ y ≤ y)]
theorem gap_le (x y : X) : gap x y ≤ 1 := by
  unfold gap
  linarith [Prob.modular x y,mass_le_one (x ⊔ y),mass_nonneg (x ⊓ y)]

theorem gap_eq_mass (x y : X) : gap x y = mass ((x ⊔ y) ⊓ (x ⊓ y)ᶜ) := by
  have h := Prob.modular (x ⊔ y) (x ⊓ y)ᶜ
  have htop : (x ⊔ y) ⊔ (x ⊓ y)ᶜ = ⊤ := by
    apply top_unique
    rw [← (show (x ⊓ y) ⊔ (x ⊓ y)ᶜ = ⊤ from sup_compl_eq_top)]
    exact sup_le_sup (inf_le_left.trans le_sup_left) le_rfl
  rw [htop,Prob.top,mass_compl] at h
  unfold gap
  linarith [Prob.modular x y]

theorem gap_triangle (x y z : X) : gap x z ≤ gap x y + gap y z := by
  have h₁ : (x ⊓ y) ⊔ (y ⊓ z) ≤ y := sup_le inf_le_right inf_le_left
  have h₂ : (x ⊓ y) ⊓ (y ⊓ z) ≤ x ⊓ z :=
    inf_le_inf inf_le_left inf_le_right
  unfold gap
  linarith [mass_le h₁,mass_le h₂,Prob.modular (x ⊓ y) (y ⊓ z)]

theorem gap_eq_zero {x y : X} (h : gap x y = 0) : x = y := by
  have h₁ : mass (x ⊓ y) ≤ mass x := mass_le inf_le_left
  have h₂ : mass (x ⊓ y) ≤ mass y := mass_le inf_le_right
  unfold gap at h
  have h₃ : x ⊓ y = x := (inf_le_left : x ⊓ y ≤ x).eq_of_not_lt (fun he => by linarith [Prob.strict he])
  have h₄ : x ⊓ y = y := (inf_le_right : x ⊓ y ≤ y).eq_of_not_lt (fun he => by linarith [Prob.strict he])
  exact h₃.symm.trans h₄

end Roots
#print axioms Roots.gap_eq_mass
#print axioms Roots.gap_triangle
end

/- 2. Measure Iso -/
noncomputable section
namespace Roots
open Set Filter Topology
variable {X Y Z : Type} [BooleanAlgebra X] [BooleanAlgebra Y] [BooleanAlgebra Z]
  [Prob X] [Prob Y] [Prob Z]

structure Iso (X Y : Type) [BooleanAlgebra X] [BooleanAlgebra Y] [Prob X] [Prob Y] where
  equiv : X ≃o Y
  measure : ∀ x, mass (equiv x) = mass x

instance : CoeFun (Iso X Y) (fun _ => X → Y) := ⟨fun e => e.equiv⟩

namespace Iso

@[ext] theorem ext {e f : Iso X Y} (h : ∀ x, e x = f x) : e = f := by
  cases e
  cases f
  congr
  exact OrderIso.ext (funext h)

def refl (X : Type) [BooleanAlgebra X] [Prob X] : Iso X X := ⟨OrderIso.refl _,fun _ => rfl⟩
def symm (e : Iso X Y) : Iso Y X where
  equiv := e.equiv.symm
  measure y := by simpa using (e.measure (e.equiv.symm y)).symm

def trans (e : Iso X Y) (f : Iso Y Z) : Iso X Z where
  equiv := e.equiv.trans f.equiv
  measure x := (f.measure _).trans (e.measure x)

@[simp] theorem apply_symm_apply (e : Iso X Y) (y : Y) : e (e.symm y) = y :=
  e.equiv.apply_symm_apply y
@[simp] theorem symm_apply_apply (e : Iso X Y) (x : X) : e.symm (e x) = x :=
  e.equiv.symm_apply_apply x
@[simp] theorem symm_symm (e : Iso X Y) : e.symm.symm = e := by ext; rfl
@[simp] theorem trans_apply (e : Iso X Y) (f : Iso Y Z) (x : X) :
    (e.trans f) x = f (e x) := rfl
theorem injective (e : Iso X Y) : Function.Injective e := e.equiv.injective
theorem surjective (e : Iso X Y) : Function.Surjective e := e.equiv.surjective
@[simp] theorem le (e : Iso X Y) {x y : X} : e x ≤ e y ↔ x ≤ y := e.equiv.le_iff_le
@[simp] theorem bot (e : Iso X Y) : e ⊥ = ⊥ := map_bot e.equiv
@[simp] theorem top (e : Iso X Y) : e ⊤ = ⊤ := map_top e.equiv
@[simp] theorem inf (e : Iso X Y) (x y : X) : e (x ⊓ y) = e x ⊓ e y := map_inf e.equiv x y
@[simp] theorem sup (e : Iso X Y) (x y : X) : e (x ⊔ y) = e x ⊔ e y := map_sup e.equiv x y
@[simp] theorem mass_apply (e : Iso X Y) (x : X) : mass (e x) = mass x := e.measure x
@[simp] theorem gap_apply (e : Iso X Y) (x y : X) : gap (e x) (e y) = gap x y := by
  unfold gap
  rw [← e.inf,e.mass_apply,e.mass_apply,e.mass_apply]
end Iso

abbrev G (X : Type) [BooleanAlgebra X] [Prob X] := Iso X X

instance : Group (G X) where
  mul g h := h.trans g
  one := Iso.refl _
  inv := Iso.symm
  mul_assoc _ _ _ := Iso.ext (fun _ => rfl)
  one_mul _ := Iso.ext (fun _ => rfl)
  mul_one _ := Iso.ext (fun _ => rfl)
  inv_mul_cancel g := Iso.ext g.symm_apply_apply

@[simp] theorem one_apply (x : X) : (1 : G X) x = x := rfl
@[simp] theorem mul_apply (g h : G X) (x : X) : (g*h) x = g (h x) := rfl
@[simp] theorem inv_apply_apply (g : G X) (x : X) : g⁻¹ (g x) = x := g.symm_apply_apply x
@[simp] theorem apply_inv_apply (g : G X) (x : X) : g (g⁻¹ x) = x := g.apply_symm_apply x

def powerSet (X : Type) [BooleanAlgebra X] [Prob X] (k : ℕ) : Set (G X) :=
  Set.range (fun R => R^k)
def Ergodic (g : G X) := ∀ x, g x = x → x = ⊥ ∨ x = ⊤
def Conjugate (g h : G X) := ∃ e : G X, ∀ x, e (g x) = h (e x)

theorem Conjugate.refl (g : G X) : Conjugate g g := ⟨1,fun _ => rfl⟩
theorem Conjugate.symm {g h : G X} (hc : Conjugate g h) : Conjugate h g := by
  obtain ⟨e,he⟩ := hc
  refine ⟨e.symm,fun x => ?_⟩
  apply e.injective
  rw [e.apply_symm_apply,he,e.apply_symm_apply]

theorem Conjugate.trans {g h t : G X} (hg : Conjugate g h) (hh : Conjugate h t) :
    Conjugate g t := by
  obtain ⟨e,he⟩ := hg
  obtain ⟨f,hf⟩ := hh
  refine ⟨f*e,fun x => ?_⟩
  rw [mul_apply,he,hf,mul_apply]

theorem intertwine_pow {g : G X} {h : G Y} {e : X → Y} (he : ∀ x, e (g x) = h (e x))
    (k : ℕ) (x : X) : e ((g^k) x) = (h^k) (e x) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ',pow_succ',mul_apply,mul_apply,he,ih]

theorem Ergodic.transfer {g : G X} {h : G Y} (hg : Ergodic g) (e : Iso X Y)
    (he : ∀ x, e (g x) = h (e x)) : Ergodic h := by
  intro y hy
  obtain ⟨x,rfl⟩ := e.surjective y
  rw [← he] at hy
  rcases hg x (e.injective hy) with h|h
  · rw [h,e.bot]; exact Or.inl rfl
  · rw [h,e.top]; exact Or.inr rfl

end Roots
#print axioms Roots.intertwine_pow
#print axioms Roots.Ergodic.transfer
end

/- 3. Finite Columns -/
noncomputable section
namespace Roots
open Set Filter Topology
variable {X Y Z : Type} [BooleanAlgebra X] [BooleanAlgebra Y] [BooleanAlgebra Z]
  [Prob X] [Prob Y] [Prob Z]

variable {I J : Type} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]

instance probColumns : Prob (I → X) where
  mass a := (∑ i, mass (a i)) / (Fintype.card I : ℝ)
  strict := by
    intro a b hab
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hab.ne
    exact div_lt_div_of_pos_right
      (Finset.sum_lt_sum (fun j _ => mass_le (hab.le j))
        ⟨i,Finset.mem_univ _,Prob.strict ((hab.le i).lt_of_ne hi)⟩)
      (by exact_mod_cast Fintype.card_pos)
  bot := by simp
  top := by
    have h : (Fintype.card I : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simp [h]
  modular := by
    intro a b
    rw [← add_div,← add_div,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    exact congrArg (· / (Fintype.card I : ℝ)) (Finset.sum_congr rfl fun i _ =>
      Prob.modular (a i) (b i))

theorem mass_columns (a : I → X) :
    mass a = (∑ i, mass (a i)) / (Fintype.card I : ℝ) := rfl

theorem gap_columns (a b : I → X) :
    gap a b = (∑ i, gap (a i) (b i)) / (Fintype.card I : ℝ) := by
  unfold gap
  simp only [mass_columns,Pi.inf_apply,Finset.sum_sub_distrib,Finset.sum_add_distrib,
    ← Finset.mul_sum,sub_div,add_div,mul_div_assoc]

open Classical in
def put (i : I) (x : X) (j : I) := if j = i then x else ⊥
def cell (X : Type) [BooleanAlgebra X] (i : I) : I → X := put i ⊤

section
omit [Prob X] [Fintype I] [Nonempty I]
@[simp] theorem put_at (i : I) (x : X) : put i x i = x := by simp [put]
theorem put_other {i j : I} (h : i ≠ j) (x : X) : put j x i = ⊥ := by simp [put,h]
@[simp] theorem put_bot (i : I) : put i (⊥ : X) = ⊥ := by ext; simp [put]
@[simp] theorem cell_at (i : I) : cell X i i = ⊤ := put_at i ⊤
theorem cell_other {i j : I} (h : i ≠ j) : cell X j i = ⊥ := put_other h ⊤

theorem put_inj (i : I) : Function.Injective (put (X := X) i) := by
  intro x y h
  simpa using congrFun h i

end

omit [Fintype I] [Nonempty I] in
theorem cell_inj (X : Type) [BooleanAlgebra X] [Prob X] :
    Function.Injective (cell (I := I) X) := by
  intro i j h
  by_contra hn
  have h' := congrFun h i
  rw [cell_at,cell_other hn] at h'
  exact bottom_ne_top X h'.symm

section
omit [Prob X] [Fintype I] [Nonempty I]
theorem put_le {x y : X} (i : I) : put i x ≤ put i y ↔ x ≤ y := by
  constructor
  · intro h; simpa using h i
  intro h j
  by_cases he : j = i
  · subst j; simpa
  · rw [put_other he,put_other he]

theorem put_le_cell (i : I) (x : X) : put i x ≤ cell X i := (put_le i).2 le_top

theorem put_of_le {i : I} {a : I → X} (h : a ≤ cell X i) : put i (a i) = a := by
  ext j
  by_cases he : j = i
  · subst j; simp
  rw [put_other he]
  have hj := h j
  rw [cell_other he] at hj
  exact (bot_unique hj).symm

theorem cell_inf (a : I → X) (i : I) : a ⊓ cell X i = put i (a i) := by
  ext j
  by_cases he : j = i
  · subst j; simp
  rw [Pi.inf_apply,cell_other he,inf_bot_eq,put_other he]

end

theorem cell_mass (i : I) (x : X) :
    mass (put i x) = mass x / (Fintype.card I : ℝ) := by
  rw [mass_columns,Finset.sum_eq_single i]
  · rw [put_at]
  · intro j _ hj; rw [put_other hj,Prob.bot]
  · simp

omit [Fintype I] [Nonempty I] in
theorem cell_ne_bot (X : Type) [BooleanAlgebra X] [Prob X] (i : I) : cell X i ≠ ⊥ := by
  intro h
  apply bottom_ne_top X
  simpa using congrFun h.symm i

end Roots
#print axioms Roots.gap_columns
#print axioms Roots.put_of_le
#print axioms Roots.cell_mass
end

/- 4. Relabel -/
noncomputable section
namespace Roots
open Set Filter Topology
variable {X Y Z : Type} [BooleanAlgebra X] [BooleanAlgebra Y] [BooleanAlgebra Z]
  [Prob X] [Prob Y] [Prob Z]

namespace Iso

def carry (e : Iso X Y) (g : G X) : G Y := (e.symm.trans g).trans e

@[simp] theorem carry_apply (e : Iso X Y) (g : G X) (y : Y) :
    e.carry g y = e (g (e.symm y)) := rfl

@[simp] theorem carry_back (e : Iso X Y) (g : G X) : e.symm.carry (e.carry g) = g := by
  apply Iso.ext
  intro x
  simp

theorem carry_pow (e : Iso X Y) (g : G X) (k : ℕ) :
    e.carry (g^k) = (e.carry g)^k := by
  apply Iso.ext
  intro y
  have h := intertwine_pow (g := g) (h := e.carry g) (e := e)
    (fun x => by simp) k (e.symm y)
  rw [e.apply_symm_apply] at h
  exact h

theorem power_carry (e : Iso X Y) (g : G X) (k : ℕ) :
    e.carry g ∈ powerSet Y k ↔ g ∈ powerSet X k := by
  constructor
  · rintro ⟨r,hr⟩
    refine ⟨e.symm.carry r,?_⟩
    dsimp only at hr ⊢
    rw [← carry_pow,hr,e.carry_back]
  · rintro ⟨r,rfl⟩
    exact ⟨e.carry r,(e.carry_pow r k).symm⟩

end Iso

theorem power_commute {r g : G X} {k : ℕ} (h : r^k = g) (x : X) :
    r (g x) = g (r x) := by
  rw [← h]
  change (r * r^k) x = (r^k * r) x
  rw [← pow_succ',pow_succ]

variable {I : Type} [Fintype I] [Nonempty I]

def diagonal (g : I → G X) : G (I → X) where
  equiv :=
    { toFun := fun x i => g i (x i)
      invFun := fun y i => (g i).symm (y i)
      left_inv := fun _ => funext (fun _ => Iso.symm_apply_apply _ _)
      right_inv := fun _ => funext (fun _ => Iso.apply_symm_apply _ _)
      map_rel_iff' := by
        intro a b
        change (∀ i, g i (a i) ≤ g i (b i)) ↔ ∀ i, a i ≤ b i
        simp only [Iso.le] }
  measure x := by
    change mass (fun i => g i (x i)) = mass x
    rw [mass_columns,mass_columns]
    simp only [Iso.mass_apply]

@[simp] theorem diagonal_apply (g : I → G X) (x : I → X) (i : I) :
    diagonal g x i = g i (x i) := rfl

theorem diagonal_pow (g : I → G X) (k : ℕ) :
    diagonal g ^ k = diagonal (fun i => g i ^ k) := by
  induction k with
  | zero => ext x i; simp
  | succ k ih =>
    ext x i
    rw [pow_succ',ih,mul_apply,diagonal_apply,diagonal_apply,diagonal_apply,pow_succ',mul_apply]

def shuffle (σ : Equiv.Perm I) : G (I → X) where
  equiv :=
    { toFun := fun a i => a (σ.symm i)
      invFun := fun a i => a (σ i)
      left_inv := fun a => funext (fun i => congrArg a (σ.symm_apply_apply i))
      right_inv := fun a => funext (fun i => congrArg a (σ.apply_symm_apply i))
      map_rel_iff' := by
        intro a b
        change (∀ i, a (σ.symm i) ≤ b (σ.symm i)) ↔ ∀ i, a i ≤ b i
        constructor
        · intro h i; simpa using h (σ i)
        · exact fun h i => h (σ.symm i) }
  measure a := by
    change mass (fun i => a (σ.symm i)) = mass a
    rw [mass_columns,mass_columns]
    exact congrArg (· / (Fintype.card I : ℝ)) (Equiv.sum_comp σ.symm (fun i => mass (a i)))

@[simp] theorem shuffle_apply (σ : Equiv.Perm I) (a : I → X) (i : I) :
    shuffle σ a i = a (σ.symm i) := rfl

end Roots
#print axioms Roots.Iso.power_carry
#print axioms Roots.diagonal_pow
end

/- 5. Fixed Cells -/
noncomputable section
namespace Roots
open Set Filter Topology
variable {X Y Z : Type} [BooleanAlgebra X] [BooleanAlgebra Y] [BooleanAlgebra Z]
  [Prob X] [Prob Y] [Prob Z]

variable {I : Type} [Fintype I] [Nonempty I] {i j : I}

/-- An atom of the algebra of invariant events. -/
def Component (g : G X) (a : X) : Prop :=
  a ≠ ⊥ ∧ g a = a ∧ ∀ b ≤ a, g b = b → b = ⊥ ∨ b = a

theorem Component.transfer {g : G X} {h : G Y} {a : X} (ha : Component g a)
    (e : Iso X Y) (he : ∀ x, e (g x) = h (e x)) : Component h (e a) := by
  refine ⟨fun hb => ha.1 (e.injective (hb.trans e.bot.symm)), by rw [← he,ha.2.1],?_⟩
  intro b hb hb'
  obtain ⟨x,rfl⟩ := e.surjective b
  rw [← he] at hb'
  rcases ha.2.2 x (e.le.mp hb) (e.injective hb') with h|h
  · exact Or.inl (h ▸ e.bot)
  · exact Or.inr (congrArg e h)

theorem diag_put (g : I → G X) (i : I) (a : X) :
    diagonal g (put i a) = put i (g i a) := by
  ext j
  by_cases h : j = i
  · subst j; simp
  rw [diagonal_apply,put_other h,put_other h,Iso.bot]

theorem fixed_cell (g : I → G X) (i : I) : diagonal g (cell X i) = cell X i := by
  rw [cell,diag_put,Iso.top]

theorem cell_component {g : I → G X} (he : Ergodic (g i)) :
    Component (diagonal g) (cell X i) := by
  refine ⟨cell_ne_bot _ _,fixed_cell _ _,fun a ha hf => ?_⟩
  have hi : g i (a i) = a i := congrFun hf i
  rw [← put_of_le ha]
  rcases he _ hi with h|h
  · rw [h,put_bot]; exact Or.inl rfl
  · rw [h]; exact Or.inr rfl

theorem component_in_cell {g : I → G X} {a : I → X} (ha : Component (diagonal g) a) :
    ∃ j, a ≤ cell X j := by
  have h : ∃ j, a j ≠ ⊥ := by
    by_contra! h'
    exact ha.1 (funext h')
  obtain ⟨j,hj⟩ := h
  have hfix : diagonal g (a ⊓ cell X j) = a ⊓ cell X j := by
    rw [Iso.inf,ha.2.1,fixed_cell]
  rcases ha.2.2 _ inf_le_left hfix with h|h
  · apply False.elim
    apply hj
    simpa using congrFun h j
  · exact ⟨j,inf_eq_left.mp h⟩

theorem component_eq_cell {g : I → G X} {a : I → X} (ha : Component (diagonal g) a)
    (hm : mass a = mass (cell X i)) : ∃ j, a = cell X j := by
  obtain ⟨j,hj⟩ := component_in_cell ha
  refine ⟨j,hj.eq_of_not_lt fun h => ?_⟩
  have he := Prob.strict h
  rw [hm,cell,cell,cell_mass,cell_mass] at he
  exact (lt_irrefl _ he)

end Roots
#print axioms Roots.cell_component
#print axioms Roots.component_eq_cell
end

/- 6. Component Map -/
noncomputable section
namespace Roots
open Set Filter Topology
variable {X Y Z : Type} [BooleanAlgebra X] [BooleanAlgebra Y] [BooleanAlgebra Z]
  [Prob X] [Prob Y] [Prob Z]

variable {I : Type} [Fintype I] [Nonempty I] {i j : I}
variable {e : G (I → X)}

theorem back_cell (h : e (cell X i) = cell X j) : e.symm (cell X j) = cell X i := by
  rw [← h,e.symm_apply_apply]

theorem slice_eq (h : e (cell X i) = cell X j) (x : X) :
    put j (e (put i x) j) = e (put i x) := by
  apply put_of_le
  rw [← h]
  exact e.le.mpr (put_le_cell _ _)

def restriction (h : e (cell X i) = cell X j) : G X where
  equiv :=
    { toFun := fun x => e (put i x) j
      invFun := fun y => e.symm (put j y) i
      left_inv := by
        intro x
        dsimp only
        rw [slice_eq h,e.symm_apply_apply,put_at]
      right_inv := by
        intro y
        dsimp only
        rw [slice_eq (back_cell h),e.apply_symm_apply,put_at]
      map_rel_iff' := by
        intro a b
        change e (put i a) j ≤ e (put i b) j ↔ a ≤ b
        rw [← put_le j,slice_eq h,slice_eq h,e.le,put_le] }
  measure x := by
    change mass (e (put i x) j) = mass x
    have hc : (Fintype.card I : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    apply (div_left_inj₀ hc).mp
    rw [← cell_mass j,← cell_mass i,slice_eq h,e.mass_apply]

theorem put_restriction (h : e (cell X i) = cell X j) (x : X) :
    put j (restriction h x) = e (put i x) := slice_eq h x

theorem restriction_comm {g f : I → G X} (h : e (cell X i) = cell X j)
    (he : ∀ a, e (diagonal g a) = diagonal f (e a)) (x : X) :
    restriction h (g i x) = f j (restriction h x) := by
  apply put_inj j
  rw [put_restriction,← diag_put,he,← diag_put,put_restriction]

theorem component_conjugacy {g f : I → G X} (hi : Ergodic (g i))
    (he : ∀ a, e (diagonal g a) = diagonal f (e a)) :
    ∃ j, e (cell X i) = cell X j ∧ Conjugate (g i) (f j) := by
  obtain ⟨j,hj⟩ := component_eq_cell ((cell_component hi).transfer e he) (e.mass_apply _)
  exact ⟨j,hj,restriction hj,restriction_comm hj he⟩

theorem restriction_pow (h : e (cell X i) = cell X i) (m : ℕ) (x : X) :
    put i ((restriction h ^ m) x) = (e ^ m) (put i x) := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ',pow_succ',mul_apply,mul_apply,put_restriction,ih]

theorem root_component {g : I → G X} {k : ℕ} (h : e (cell X i) = cell X i)
    (he : e^k = diagonal g) : g i ∈ powerSet X k := by
  refine ⟨restriction h, Iso.ext fun x => ?_⟩
  apply put_inj i
  dsimp only
  rw [restriction_pow,he,diag_put]

end Roots
#print axioms Roots.component_conjugacy
#print axioms Roots.root_component
end

/- 7. Tower -/
noncomputable section
namespace Roots
open Set Filter Topology
variable {X Y Z : Type} [BooleanAlgebra X] [BooleanAlgebra Y] [BooleanAlgebra Z]
  [Prob X] [Prob Y] [Prob Z]

variable {k : ℕ} [NeZero k]

/-- Image action on the equally weighted k-level tower. -/
def tower (k : ℕ) [NeZero k] (T : G X) : G (ZMod k → X) :=
  diagonal (fun i => if i = (0 : ZMod k) then T else 1) * shuffle (Equiv.addRight 1)

theorem tower_step (T : G X) (a : ZMod k → X) (i : ZMod k) :
    tower k T a (i+1) = if i+1 = 0 then T (a i) else a i := by
  simp only [tower,mul_apply,diagonal_apply,shuffle_apply,Equiv.addRight_symm_apply,
    add_neg_cancel_right]
  split <;> rfl

theorem tower_put (T : G X) (a : X) (i : ZMod k) :
    tower k T (put i a) = put (i+1) (if i+1 = 0 then T a else a) := by
  funext j
  obtain ⟨j,rfl⟩ := (Equiv.addRight (1:ZMod k)).surjective j
  change tower k T (put i a) (j+1) = put (i+1) (if i+1 = 0 then T a else a) (j+1)
  rw [tower_step]
  by_cases h : j = i
  · subst j; rw [put_at]; exact (put_at _ _).symm
  rw [put_other h,put_other (show j+1 ≠ i+1 from fun hj => h (add_right_cancel hj))]
  simp

theorem tower_cell (T : G X) (i : ZMod k) : tower k T (cell X i) = cell X (i+1) := by
  rw [cell,tower_put,Iso.top,ite_self]
  rfl

theorem tower_cell_pow (T : G X) (i : ZMod k) (m : ℕ) :
    (tower k T ^ m) (cell X i) = cell X (i + m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ',mul_apply,ih,tower_cell,Nat.cast_succ,add_assoc]

theorem tower_initial (T : G X) (a : ZMod k → X) {m : ℕ} (hm : m < k) :
    (tower k T ^ m) a (m : ZMod k) = a 0 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hn : (m:ZMod k) + 1 ≠ 0 := by
      rw [← Nat.cast_succ]
      intro h
      have hi := congrArg ZMod.val h
      rw [ZMod.val_natCast_of_lt hm,ZMod.val_zero] at hi
      omega
    rw [pow_succ',mul_apply,Nat.cast_succ,tower_step,ite_eq_right hn,ih (by omega)]

theorem tower_return (T : G X) (a : ZMod k → X) :
    (tower k T ^ k) a 0 = T (a 0) := by
  have hk : k-1+1 = k := Nat.sub_add_cancel (NeZero.pos k)
  have he : ((k-1:ℕ):ZMod k) + 1 = 0 := by
    rw [← Nat.cast_succ,show (k-1).succ = k from hk,ZMod.natCast_self]
  have hp : tower k T ^ k = tower k T * tower k T ^ (k-1) := by rw [← pow_succ',hk]
  rw [hp,mul_apply,← he,tower_step,ite_eq_left he,tower_initial _ _ (by omega)]
  rw [he]

theorem tower_power (T : G X) (k : ℕ) [NeZero k] :
    tower k T ^ k = diagonal (fun _ : ZMod k => T) := by
  ext a i
  obtain ⟨b,rfl⟩ := (tower k T ^ i.val).surjective a
  rw [diagonal_apply]
  have hc : (tower k T ^ k) ((tower k T ^ i.val) b) =
      (tower k T ^ i.val) ((tower k T ^ k) b) := by
    change (tower k T ^ k * tower k T ^ i.val) b = (tower k T ^ i.val * tower k T ^ k) b
    rw [← pow_add,← pow_add,add_comm]
  rw [hc]
  have he (c : ZMod k → X) : (tower k T ^ i.val) c i = c 0 := by
    simpa only [ZMod.natCast_zmod_val] using tower_initial T c i.val_lt
  rw [he,he,tower_return]

end Roots
#print axioms Roots.tower_cell_pow
#print axioms Roots.tower_power
end

/- 8. Tower Rigidity -/
noncomputable section
namespace Roots
open Set Filter Topology
variable {X Y Z : Type} [BooleanAlgebra X] [BooleanAlgebra Y] [BooleanAlgebra Z]
  [Prob X] [Prob Y] [Prob Z]

variable {T S : G X} {k : ℕ} [NeZero k]

theorem iterate_fixed {g : G X} {a : X} (h : g a = a) (m : ℕ) : (g ^ m) a = a := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ',mul_apply,ih,h]

theorem tower_ergodic (h : Ergodic T) (k : ℕ) [NeZero k] : Ergodic (tower k T) := by
  intro a ha
  have hi (i : ZMod k) : a i = a 0 := by
    have he := tower_initial T a i.val_lt
    rw [iterate_fixed ha,ZMod.natCast_zmod_val] at he
    exact he
  have h₀ := tower_return T a
  rw [iterate_fixed ha] at h₀
  rcases h _ h₀.symm with hb|hb
  · exact Or.inl (funext fun i => (hi i).trans hb)
  · exact Or.inr (funext fun i => (hi i).trans hb)

theorem lift_conjugacy (e : G X) (he : ∀ x, e (T x) = S (e x))
    (a : ZMod k → X) :
    diagonal (fun _ => e) (tower k T a) = tower k S (diagonal (fun _ => e) a) := by
  funext i
  obtain ⟨i,rfl⟩ := (Equiv.addRight (1:ZMod k)).surjective i
  have h : Equiv.addRight (1:ZMod k) i = i+1 := rfl
  rw [h,diagonal_apply,tower_step,tower_step,diagonal_apply]
  split
  · exact he _
  · rfl

theorem tower_conjugacy (hT : Ergodic T) (k : ℕ) [NeZero k] :
    Conjugate (tower k T) (tower k S) ↔ Conjugate T S := by
  constructor
  · rintro ⟨e,he⟩
    have h := intertwine_pow (g := tower k T) (h := tower k S) (e := e) he k
    rw [tower_power,tower_power] at h
    obtain ⟨j,_,hj⟩ := component_conjugacy (e := e) (g := fun _ : ZMod k => T)
      (f := fun _ => S) (i := 0) hT h
    exact hj
  · rintro ⟨e,he⟩
    exact ⟨diagonal (fun _ => e),lift_conjugacy e he⟩

theorem tower_root_coprime (hT : Ergodic T) {d : ℕ}
    (h : tower k T ∈ powerSet (ZMod k → X) d) : d.Coprime k := by
  obtain ⟨R,hr⟩ := h
  change R^d = tower k T at hr
  have hc := power_commute hr
  have h' := intertwine_pow (g := tower k T) (h := tower k T) (e := R) hc k
  rw [tower_power] at h'
  obtain ⟨j,hj,_⟩ := component_conjugacy (e := R) (g := fun _ : ZMod k => T)
    (f := fun _ => T) (i := 0) hT h'
  have ha (i : ZMod k) : R (cell X i) = cell X (j+i) := by
    have he := intertwine_pow (g := tower k T) (h := tower k T) (e := R) hc i.val (cell X 0)
    rw [hj,tower_cell_pow,tower_cell_pow,ZMod.natCast_zmod_val,zero_add] at he
    exact he
  have hb (m : ℕ) : (R^m) (cell X 0) = cell X ((m : ZMod k) * j) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ',mul_apply,ih,ha,Nat.cast_succ,add_mul,one_mul,add_comm j]
  have he := hb d
  rw [hr,tower_cell,zero_add] at he
  exact (ZMod.isUnit_iff_coprime d k).mp (IsUnit.of_mul_eq_one j (cell_inj X he.symm))

theorem tower_no_root (hT : Ergodic T) (hk : 2 ≤ k) :
    tower k T ∉ powerSet (ZMod k → X) k := by
  intro h
  have := (Nat.coprime_self k).mp (tower_root_coprime hT h)
  omega

end Roots
#print axioms Roots.tower_ergodic
#print axioms Roots.tower_conjugacy
#print axioms Roots.tower_root_coprime
#print axioms Roots.tower_no_root
end

/- 9. Union Power -/
noncomputable section
namespace Roots
open Set Filter Topology
variable {X Y Z : Type} [BooleanAlgebra X] [BooleanAlgebra Y] [BooleanAlgebra Z]
  [Prob X] [Prob Y] [Prob Z]

variable {I J : Type} [Fintype I] [Fintype J] [Nonempty I]
open Sum

def combine (A : G (I → X)) (B : J → G X) : G (I ⊕ J → X) where
  equiv :=
    { toFun := fun a => Sum.elim (A (a ∘ inl)) (fun j => B j (a (inr j)))
      invFun := fun a => Sum.elim (A.symm (a ∘ inl)) (fun j => (B j).symm (a (inr j)))
      left_inv := by
        intro a
        funext i
        cases i with
        | inl i => exact congrFun (A.symm_apply_apply (a ∘ inl)) i
        | inr j => exact (B j).symm_apply_apply _
      right_inv := by
        intro a
        funext i
        cases i with
        | inl i => exact congrFun (A.apply_symm_apply (a ∘ inl)) i
        | inr j => exact (B j).apply_symm_apply _
      map_rel_iff' := by
        intro a b
        constructor
        · intro h i
          cases i with
          | inl i =>
            have hx : A (a ∘ inl) ≤ A (b ∘ inl) := fun j => h (inl j)
            exact A.le.mp hx i
          | inr j => exact (B j).le.mp (h (inr j))
        · intro h i
          cases i with
          | inl i =>
            have hx : a ∘ (inl : I → I ⊕ J) ≤ b ∘ inl := fun j => h (inl j)
            exact A.le.mpr hx i
          | inr j => exact (B j).le.mpr (h (inr j)) }
  measure a := by
    change mass (Sum.elim (A (a ∘ inl)) (fun j => B j (a (inr j)))) = mass a
    rw [mass_columns,mass_columns,Fintype.sum_sum_type,Fintype.sum_sum_type]
    have hc : (Fintype.card I : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    have hh := A.mass_apply (a ∘ inl)
    rw [mass_columns,mass_columns,div_left_inj₀ hc] at hh
    simp only [elim_inl,elim_inr,Iso.mass_apply,hh,Function.comp_apply]

@[simp] theorem combine_left (A : G (I → X)) (B : J → G X) (a : I ⊕ J → X) (i : I) :
    combine A B a (inl i) = A (a ∘ inl) i := rfl
@[simp] theorem combine_right (A : G (I → X)) (B : J → G X) (a : I ⊕ J → X) (j : J) :
    combine A B a (inr j) = B j (a (inr j)) := rfl

theorem combine_pow (A : G (I → X)) (B : J → G X) (k : ℕ) :
    combine A B ^ k = combine (A^k) (fun j => (B j)^k) := by
  induction k with
  | zero =>
    ext a i
    cases i <;> simp
  | succ k ih =>
    rw [pow_succ',ih]
    ext a i
    cases i with
    | inl i =>
      rw [mul_apply,combine_left,combine_left,pow_succ',mul_apply]
      rfl
    | inr j => simp [pow_succ']

theorem combine_diagonal (A : I → G X) (B : J → G X) :
    combine (diagonal A) B = diagonal (Sum.elim A B) := by
  ext a i
  cases i <;> rfl

end Roots
#print axioms Roots.combine_pow
#print axioms Roots.combine_diagonal
end

/- 10. Encoding -/
noncomputable section
namespace Roots
open Set Filter Topology
variable {X Y Z : Type} [BooleanAlgebra X] [BooleanAlgebra Y] [BooleanAlgebra Z]
  [Prob X] [Prob Y] [Prob Z]

variable {T S : G X} {k : ℕ} [NeZero k]

theorem copies_root (A : ZMod k → G X) (U : G X) (h : ∀ i, Conjugate U (A i)) :
    diagonal A ∈ powerSet (ZMod k → X) k := by
  unfold Conjugate at h
  choose e he using h
  refine ⟨(diagonal e).carry (tower k U),?_⟩
  change (diagonal e).carry (tower k U) ^ k = _
  rw [← Iso.carry_pow,tower_power]
  apply Iso.ext
  intro x
  obtain ⟨y,rfl⟩ := (diagonal e).surjective x
  rw [Iso.carry_apply,Iso.symm_apply_apply]
  exact funext fun i => he i _

def code (T S : G X) (i : ZMod k) := tower k (if i = 0 then S else T)

theorem code_ergodic (hT : Ergodic T) (hS : Ergodic S) (i : ZMod k) :
    Ergodic (code T S i) := by
  unfold code
  apply tower_ergodic
  split <;> assumption

theorem code_power (hT : Ergodic T) (h : Conjugate T S) (k : ℕ) [NeZero k] :
    diagonal (code (k := k) T S) ∈ powerSet (ZMod k → ZMod k → X) k := by
  apply copies_root _ (tower k T)
  intro i
  apply (tower_conjugacy hT k).2
  split
  · exact h
  · exact Conjugate.refl _

theorem exceptional_root {I : Type} [Fintype I] [Nonempty I]
    {A : I → G (ZMod k → X)} {i : I} (hi : A i = tower k S) (hS : Ergodic S)
    (hk : 2 ≤ k) (h : diagonal A ∈ powerSet (I → ZMod k → X) k) :
    ∃ j, j ≠ i ∧ Conjugate (tower k S) (A j) := by
  obtain ⟨R,hr⟩ := h
  change R^k = diagonal A at hr
  have he : Ergodic (A i) := hi.symm ▸ tower_ergodic hS k
  obtain ⟨j,hj,hconj⟩ := component_conjugacy (e := R) (f := A) he (power_commute hr)
  rw [hi] at hconj
  refine ⟨j,fun h => ?_,hconj⟩
  subst j
  have hp := root_component hj hr
  rw [hi] at hp
  exact tower_no_root hS hk hp

theorem code_iff (hk : 2 ≤ k) (hT : Ergodic T) (hS : Ergodic S) :
    Conjugate T S ↔ diagonal (code (k := k) T S) ∈ powerSet (ZMod k → ZMod k → X) k := by
  refine ⟨fun h => code_power hT h k,fun h => ?_⟩
  obtain ⟨j,hj,hc⟩ := exceptional_root (i := 0) (by simp [code]) hS hk h
  rw [code,ite_eq_right hj] at hc
  exact ((tower_conjugacy hS k).mp hc).symm

theorem diagonal_not_ergodic (U : G X) (hk : 2 ≤ k) :
    ¬ Ergodic (diagonal (fun _ : ZMod k => U)) := by
  intro h
  have hi : (1 : ZMod k) ≠ 0 := by
    have hh := ZMod.val_natCast_of_lt (show 1 < k from hk)
    rw [Nat.cast_one] at hh
    intro he
    rw [he,ZMod.val_zero] at hh
    omega
  rcases h _ (fixed_cell _ 0) with hb|ht
  · exact cell_ne_bot X _ hb
  · have he := congrFun ht 1
    rw [cell_other hi] at he
    exact bottom_ne_top X he

end Roots
#print axioms Roots.code_iff
#print axioms Roots.diagonal_not_ergodic
end

/- 11. Local Code -/
noncomputable section
namespace Roots
open Set Filter Topology
variable {X Y Z : Type} [BooleanAlgebra X] [BooleanAlgebra Y] [BooleanAlgebra Z]
  [Prob X] [Prob Y] [Prob Z]

variable {T S : G X} {k : ℕ} [NeZero k] {J : Type} [Fintype J]

def padded (k : ℕ) [NeZero k] (J : Type) [Fintype J] (W T S : G X) :
    G ((ZMod k ⊕ J) → ZMod k → X) :=
  diagonal (Sum.elim (code T S) (fun _ => diagonal fun _ => W))

/-- Each background component is a k-fold diagonal copy. Its own cyclic tower
supplies a root. Such a background component can never be conjugate to the
exceptional ergodic component of the code. -/
theorem padded_iff (hk : 2 ≤ k) (hT : Ergodic T) (hS : Ergodic S) (W : G X) :
    Conjugate T S ↔ padded k J W T S ∈ powerSet ((ZMod k ⊕ J) → ZMod k → X) k := by
  constructor
  · intro h
    obtain ⟨R,hr⟩ := code_power hT h k
    change R^k = _ at hr
    refine ⟨combine R (fun _ : J => tower k W),?_⟩
    dsimp only
    rw [combine_pow,hr]
    simp only [tower_power,combine_diagonal,padded]
  · intro h
    unfold padded at h
    obtain ⟨j,hj,hc⟩ := exceptional_root (i := Sum.inl 0) (by simp [code]) hS hk h
    cases j with
    | inl j =>
      have hn : j ≠ 0 := fun h => hj (congrArg Sum.inl h)
      rw [Sum.elim_inl,code,ite_eq_right hn] at hc
      exact ((tower_conjugacy hS k).mp hc).symm
    | inr j =>
      obtain ⟨e,he⟩ := hc
      exact (diagonal_not_ergodic W hk ((tower_ergodic hS k).transfer e he)).elim

def EqualComponents (g : G X) (k : ℕ) : Prop :=
  ∃ a : ZMod k → X, Function.Injective a ∧
    (∀ i, Component g (a i) ∧ mass (a i) = 1 / (k:ℝ)) ∧
    (∀ i j, i ≠ j → Disjoint (a i) (a j)) ∧
    (∀ x, (∀ i, a i ≤ x) → x = ⊤) ∧
    ∀ x, Component g x → ∃ i, a i = x

omit [NeZero k] in
theorem EqualComponents.carry {g : G X} (h : EqualComponents g k) (e : Iso X Y) :
    EqualComponents (e.carry g) k := by
  obtain ⟨a,hin,hcomp,hdis,hcov,hall⟩ := h
  refine ⟨fun i => e (a i),e.injective.comp hin,fun i =>
    ⟨(hcomp i).1.transfer e (fun _ => by simp),by rw [e.mass_apply,(hcomp i).2]⟩,?_,?_,?_⟩
  · intro i j hij
    rw [disjoint_iff,← e.inf,(hdis i j hij).eq_bot,e.bot]
  · intro y hy
    obtain ⟨x,rfl⟩ := e.surjective y
    rw [hcov x (fun i => e.le.mp (hy i)),e.top]
  · intro y hy
    have he := hy.transfer (h := g) e.symm (by intro u; simp)
    obtain ⟨i,hi⟩ := hall _ he
    exact ⟨i,(congrArg e hi).trans (e.apply_symm_apply y)⟩

theorem diagonal_components (A : ZMod k → G X) (h : ∀ i, Ergodic (A i)) :
    EqualComponents (diagonal A) k := by
  refine ⟨cell X,cell_inj X,fun i => ⟨cell_component (h i),?_⟩,?_,?_,?_⟩
  · rw [cell,cell_mass,ZMod.card,Prob.top]
  · intro i j hij
    rw [disjoint_iff,cell_inf,cell_other hij.symm,put_bot]
  · intro x hx
    exact funext fun i => top_unique (by simpa using hx i i)
  · intro x hx
    obtain ⟨i,hi⟩ := component_in_cell hx
    rcases (cell_component (h i)).2.2 _ hi hx.2.1 with hb|he
    · exact (hx.1 hb).elim
    · exact ⟨i,he.symm⟩

end Roots
#print axioms Roots.padded_iff
#print axioms Roots.diagonal_components
#print axioms Roots.EqualComponents.carry
end

/- 12. Weak Topology -/
noncomputable section
namespace Roots
open Set Filter Topology
variable {X Y Z : Type} [BooleanAlgebra X] [BooleanAlgebra Y] [BooleanAlgebra Z]
  [Prob X] [Prob Y] [Prob Z]

def observe (T : G X) (a : X × X) := gap (T a.1) a.2

instance weak : TopologicalSpace (G X) :=
  TopologicalSpace.induced (observe (X := X)) inferInstance

theorem observe_inducing : IsInducing (observe (X := X)) := ⟨rfl⟩

theorem continuous_test {A : Type} [TopologicalSpace A] {f : A → G X} :
    Continuous f ↔ ∀ x y : X, Continuous (fun a => gap (f a x) y) := by
  rw [observe_inducing.continuous_iff,continuous_pi_iff]
  exact ⟨fun h x y => h (x,y),fun h a => h a.1 a.2⟩

theorem observe_continuous (x y : X) : Continuous (fun T : G X => gap (T x) y) :=
  continuous_test.mp continuous_id x y

theorem weak_tendsto {A : Type} {l : Filter A} {f : A → G X} {g : G X} :
    Tendsto f l (𝓝 g) ↔ ∀ x, Tendsto (fun a => gap (f a x) (g x)) l (𝓝 0) := by
  rw [observe_inducing.tendsto_nhds_iff,tendsto_pi_nhds]
  constructor
  · intro h x
    simpa only [Function.comp_apply,observe,gap_self] using h (x,g x)
  intro h p
  rcases p with ⟨x,y⟩
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [(h x).eventually (gt_mem_nhds hε)] with i hi
  change dist (gap (f i x) y) (gap (g x) y) < ε
  rw [Real.dist_eq,abs_lt]
  have h₁ := gap_triangle (f i x) (g x) y
  have h₂ := gap_triangle (g x) (f i x) y
  rw [gap_symm (g x) (f i x)] at h₂
  constructor <;> linarith

theorem weak_tendsto_measure {A : Type} {l : Filter A} {f : A → G X} {g : G X} :
    Tendsto f l (𝓝 g) ↔ ∀ x, Tendsto
      (fun a => mass ((f a x ⊔ g x) ⊓ (f a x ⊓ g x)ᶜ)) l (𝓝 0) := by
  simp only [weak_tendsto,gap_eq_mass]

theorem weak_tendsto_mul {A : Type} {l : Filter A} {f h : A → G X} {g t : G X}
    (hf : Tendsto f l (𝓝 g)) (hh : Tendsto h l (𝓝 t)) :
    Tendsto (fun a => f a * h a) l (𝓝 (g*t)) := by
  apply weak_tendsto.mpr
  intro x
  have ha := (weak_tendsto.mp hh x).add (weak_tendsto.mp hf (t x))
  rw [add_zero] at ha
  refine tendsto_const_nhds.squeeze ha (fun _ => gap_nonneg _ _) ?_
  intro i
  have ht := gap_triangle (f i (h i x)) (f i (t x)) (g (t x))
  rw [Iso.gap_apply] at ht
  exact ht

instance : IsTopologicalGroup (G X) where
  continuous_mul := continuous_iff_continuousAt.mpr fun _ =>
    weak_tendsto_mul continuous_fst.continuousAt continuous_snd.continuousAt
  continuous_inv := by
    apply continuous_test.mpr
    intro x y
    have he (g : G X) : gap (g⁻¹ x) y = gap (g y) x := by
      rw [← g.gap_apply (g⁻¹ x) y,apply_inv_apply,gap_symm]
    simp_rw [he]
    exact observe_continuous _ _

theorem carry_continuous (e : Iso X Y) : Continuous e.carry := by
  apply continuous_test.mpr
  intro x y
  obtain ⟨y,rfl⟩ := e.surjective y
  simp only [Iso.carry_apply,Iso.gap_apply]
  exact observe_continuous _ _

end Roots
#print axioms Roots.weak_tendsto_measure
#print axioms Roots.weak_tendsto_mul
#print axioms Roots.carry_continuous
end

/- 13. Weak Tests -/
noncomputable section
namespace Roots
open Set Filter Topology
variable {X Y Z : Type} [BooleanAlgebra X] [BooleanAlgebra Y] [BooleanAlgebra Z]
  [Prob X] [Prob Y] [Prob Z]

theorem weak_open_tests {V : Set (G X)} (hv : IsOpen V) {g : G X} (hg : g ∈ V) :
    ∃ E : Finset X, ∃ ε : ℝ, 0 < ε ∧ ∀ u : G X,
      (∀ x ∈ E, gap (u x) (g x) < ε) → u ∈ V := by
  classical
  by_contra! h
  choose f hf hn using fun a : Finset X × ℕ =>
    h a.1 (1/((a.2:ℝ)+1)) (by positivity)
  have ht : Tendsto f atTop (𝓝 g) := by
    apply weak_tendsto.mpr
    intro x
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨N,hN⟩ := eventually_atTop.1
      (tendsto_one_div_add_atTop_nhds_zero_nat.eventually (gt_mem_nhds hε))
    filter_upwards [eventually_ge_atTop (({x} : Finset X),N)] with i hi
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (gap_nonneg _ _)]
    have hx : x ∈ i.1 := hi.1 (Finset.mem_singleton_self x)
    exact (hf i x hx).trans (hN _ hi.2)
  obtain ⟨i,hi⟩ := (ht.eventually (hv.mem_nhds hg)).exists
  exact hn i hi

variable {A I : Type} [TopologicalSpace A] [Fintype I] [Nonempty I]

theorem diagonal_continuous {f : A → I → G X} (hf : ∀ i, Continuous (fun a => f a i)) :
    Continuous (fun a => diagonal (f a)) := by
  apply continuous_test.mpr
  intro x y
  simp only [gap_columns,diagonal_apply]
  apply Continuous.div_const
  apply continuous_finsetSum
  intro i _
  exact continuous_test.mp (hf i) _ _

theorem tower_continuous (k : ℕ) [NeZero k] :
    Continuous (tower k (X := X)) := by
  unfold tower
  apply Continuous.mul _ continuous_const
  apply diagonal_continuous
  intro i
  by_cases h : i = 0
  · simp only [ite_eq_left h]; exact continuous_id
  · simp only [ite_eq_right h]; exact continuous_const

abbrev E (X : Type) [BooleanAlgebra X] [Prob X] := {T : G X // Ergodic T}
abbrev Inputs (X : Type) [BooleanAlgebra X] [Prob X] := E X × E X
def relation (p : Inputs X) : Prop := Conjugate p.1.1 p.2.1

theorem code_continuous {k : ℕ} [NeZero k] (i : ZMod k) :
    Continuous (fun a : Inputs X => code a.1.1 a.2.1 i) := by
  unfold code
  apply (tower_continuous k).comp
  by_cases h : i = 0
  · simp only [ite_eq_left h]
    exact continuous_subtypeVal.comp continuous_snd
  · simp only [ite_eq_right h]
    exact continuous_subtypeVal.comp continuous_fst

theorem map_continuous (k : ℕ) [NeZero k] :
    Continuous (fun a : Inputs X => diagonal (code (k := k) a.1.1 a.2.1)) :=
  diagonal_continuous fun _ => code_continuous _

theorem padded_continuous (k : ℕ) [NeZero k] (J : Type) [Fintype J] (W : G X) :
    Continuous (fun a : Inputs X => padded k J W a.1.1 a.2.1) := by
  apply diagonal_continuous
  intro i
  cases i with
  | inl i => exact code_continuous i
  | inr j => exact continuous_const

end Roots
#print axioms Roots.weak_open_tests
#print axioms Roots.tower_continuous
#print axioms Roots.map_continuous
#print axioms Roots.padded_continuous
end

/- 14. Standard Model -/
noncomputable section
namespace Roots
open Set Filter Topology
variable {X Y Z : Type} [BooleanAlgebra X] [BooleanAlgebra Y] [BooleanAlgebra Z]
  [Prob X] [Prob Y] [Prob Z]

/-- The measure-algebra metric. This is only installed in local sections. -/
@[instance_reducible] def probMetric (X : Type) [BooleanAlgebra X] [Prob X] : MetricSpace X where
  dist := gap
  dist_self := gap_self
  dist_comm := gap_symm
  dist_triangle := gap_triangle
  eq_of_dist_eq_zero := gap_eq_zero

attribute [local instance] probMetric

/-- Standard atomless probability algebra in its intrinsic form. -/
class Standard (X : Type) [BooleanAlgebra X] [Prob X] : Prop where
  complete : CompleteSpace X
  separable : TopologicalSpace.SeparableSpace X
  atomless : ∀ a : X, a ≠ ⊥ → ∃ b : X, b ≠ ⊥ ∧ b < a

attribute [local instance] Standard.complete Standard.separable

theorem dist_gap (x y : X) : dist x y = gap x y := rfl
theorem mass_dist (x : X) : mass x = dist x ⊥ := by simp [dist_gap,gap]
theorem continuous_mass : Continuous (mass (X := X)) := by
  simp_rw [show mass (X := X) = (fun x => dist x ⊥) from funext mass_dist]
  exact continuous_id.dist continuous_const

theorem le_gap (x y : X) : x ≤ y ↔ gap x y = mass y - mass x := by
  constructor
  · intro h
    rw [gap,inf_eq_left.mpr h]; ring
  intro h
  apply inf_eq_left.mp
  apply (inf_le_left : x ⊓ y ≤ x).eq_of_not_lt
  intro hx
  unfold gap at h
  linarith [Prob.strict hx]

theorem gap_comparable {x y : X} (h : x ≤ y ∨ y ≤ x) : gap x y = |mass x - mass y| := by
  rcases h with h|h
  · rw [(le_gap x y).mp h,abs_of_nonpos (sub_nonpos.mpr (mass_le h)),neg_sub]
  · rw [gap_symm,(le_gap y x).mp h,abs_of_nonneg (sub_nonneg.mpr (mass_le h))]

theorem mass_order {x y : X} (h : x ≤ y ∨ y ≤ x) (hm : mass x ≤ mass y) : x ≤ y := by
  exact (le_gap _ _).mpr (by rw [gap_comparable h,abs_of_nonpos (sub_nonpos.mpr hm),neg_sub])

theorem iso_isometry (e : Iso X Y) : Isometry e :=
  Isometry.of_dist_eq fun x y => e.gap_apply x y

theorem seq_approx [Standard X] : ∃ a : ℕ → X, DenseRange a := by
  exact ⟨TopologicalSpace.denseSeq X,TopologicalSpace.denseRange_denseSeq X⟩

end Roots
#print axioms Roots.continuous_mass
#print axioms Roots.mass_order
#print axioms Roots.seq_approx
end

/- 15. Small Pieces -/
noncomputable section
namespace Roots
open Set Filter Topology
variable {X Y Z : Type} [BooleanAlgebra X] [BooleanAlgebra Y] [BooleanAlgebra Z]
  [Prob X] [Prob Y] [Prob Z]

attribute [local instance] probMetric Standard.complete Standard.separable

theorem split_mass (a b : X) : mass (a ⊓ b) + mass (a ⊓ bᶜ) = mass a := by
  have hd : Disjoint (a ⊓ b) (a ⊓ bᶜ) :=
    disjoint_compl_right.mono inf_le_right inf_le_right
  rw [← mass_add hd,sup_inf_inf_compl]

theorem remainder_mass {a b : X} (h : b ≤ a) : mass (a ⊓ bᶜ) = mass a - mass b := by
  have he := split_mass a b
  rw [inf_eq_right.mpr h] at he
  linarith

variable [Standard X]

theorem small_piece {a : X} (ha : a ≠ ⊥) :
    ∃ b ≤ a, b ≠ ⊥ ∧ mass b ≤ mass a / 2 := by
  obtain ⟨b,hb,hle⟩ := Standard.atomless a ha
  by_cases h : mass b ≤ mass a / 2
  · exact ⟨b,hle.le,hb,h⟩
  have hm := remainder_mass hle.le
  refine ⟨a ⊓ bᶜ,inf_le_left,fun h' => ?_,by linarith⟩
  rw [h',Prob.bot] at hm
  linarith [Prob.strict hle]

theorem tiny_piece {a : X} (ha : a ≠ ⊥) {ε : ℝ} (hε : 0 < ε) :
    ∃ b ≤ a, b ≠ ⊥ ∧ mass b < ε := by
  have h (n : ℕ) : ∃ b ≤ a, b ≠ ⊥ ∧ mass b ≤ (1/2:ℝ)^n := by
    induction n with
    | zero => exact ⟨a,le_rfl,ha,by rw [pow_zero]; exact mass_le_one a⟩
    | succ n ih =>
      obtain ⟨b,hb,hb',hm⟩ := ih
      obtain ⟨c,hc,hc',hl⟩ := small_piece hb'
      exact ⟨c,hc.trans hb,hc',by rw [pow_succ]; linarith⟩
  obtain ⟨n,hn⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1/2:ℝ) < 1)
  obtain ⟨b,hb,hb',hm⟩ := h n
  exact ⟨b,hb,hb',hm.trans_lt hn⟩

theorem extend_piece {a x : X} (hx : x ≤ a) {r : ℝ} (hxr : mass x < r) (hr : r ≤ mass a) :
    ∃ y, x < y ∧ y ≤ a ∧ mass y ≤ r := by
  have hn : a ⊓ xᶜ ≠ ⊥ := by
    intro h
    have h' := remainder_mass hx
    rw [h,Prob.bot] at h'
    linarith
  obtain ⟨c,hc,hc',hm⟩ := tiny_piece hn (sub_pos.mpr hxr)
  have hd : Disjoint x c := disjoint_compl_right.mono_right (hc.trans inf_le_right)
  have he := mass_add hd
  refine ⟨x ⊔ c,lt_of_le_of_ne le_sup_left ?_,sup_le hx (hc.trans inf_le_left),by linarith⟩
  intro h
  have hh := congrArg mass h
  linarith [mass_pos hc']

end Roots
#print axioms Roots.tiny_piece
#print axioms Roots.extend_piece
end

/- 16. Cutting -/
noncomputable section
namespace Roots
open Set Filter Topology
variable {X Y Z : Type} [BooleanAlgebra X] [BooleanAlgebra Y] [BooleanAlgebra Z]
  [Prob X] [Prob Y] [Prob Z]

theorem real_limit_eq {u : ℕ → ℝ} {a b : ℝ}
    (h : Tendsto u atTop (𝓝 a)) (j : Tendsto u atTop (𝓝 b)) : a = b :=
  tendsto_nhds_unique h j

attribute [local instance] probMetric Standard.complete Standard.separable

theorem cauchy_transfer {u : ℕ → X} {v : ℕ → Y} (hu : CauchySeq u)
    (h : ∀ i j, dist (v i) (v j) = dist (u i) (u j)) : CauchySeq v := by
  simpa only [Metric.cauchySeq_iff,h] using hu

theorem cut_chain_bound [Standard X] (a : X) (t : ℝ) (c : Set X)
    (hc : c ⊆ {x | x ≤ a ∧ mass x ≤ t}) (hchain : IsChain (· ≤ ·) c) (h : c.Nonempty) :
    ∃ b ∈ {x | x ≤ a ∧ mass x ≤ t}, ∀ z ∈ c, z ≤ b := by
  have hs : BddAbove (mass '' c) := ⟨t,by
    rintro _ ⟨x,hx,rfl⟩
    exact (hc hx).2⟩
  obtain ⟨u,_,hu,hmem⟩ := exists_seq_tendsto_sSup (h.image mass) hs
  choose x hx he using hmem
  have hu' := Metric.cauchySeq_iff.mp hu.cauchySeq
  have hq : CauchySeq x := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N,hN⟩ := hu' ε hε
    refine ⟨N,fun i hi j hj => ?_⟩
    rw [dist_gap,gap_comparable (hchain.total (hx i) (hx j)),he,he,← Real.dist_eq]
    exact hN _ hi _ hj
  obtain ⟨b,hb⟩ := cauchySeq_tendsto_of_complete hq
  have hm : mass b = sSup (mass '' c) := by
    have hh : Tendsto u atTop (𝓝 (mass b)) :=
      ((continuous_mass.tendsto b).comp hb).congr' (Eventually.of_forall he)
    exact real_limit_eq hh hu
  have hdist (z : X) (hz : ∀ n, z ≤ x n ∨ x n ≤ z) :
      gap z b = |mass z - mass b| := by
    have h₁ : Tendsto (fun n => dist z (x n)) atTop (𝓝 (dist z b)) :=
      tendsto_const_nhds.dist hb
    have h₂ : Tendsto (fun n => |mass z - mass (x n)|) atTop (𝓝 |mass z - mass b|) :=
      (tendsto_const_nhds.sub ((continuous_mass.tendsto _).comp hb)).abs
    apply real_limit_eq h₁
    exact h₂.congr' (Eventually.of_forall fun n => (gap_comparable (hz n)).symm)
  have hba := le_of_tendsto ((continuous_mass.tendsto _).comp hb)
    (Eventually.of_forall fun i => mass_le (hc (hx i)).1)
  refine ⟨b,⟨?_,hm.trans_le (csSup_le (h.image mass) (by
    rintro _ ⟨z,hz,rfl⟩
    exact (hc hz).2))⟩,?_⟩
  · apply (le_gap _ _).mpr
    rw [gap_symm,hdist a (fun i => Or.inr (hc (hx i)).1),abs_of_nonneg (sub_nonneg.mpr hba)]
  intro z hz
  have hmz := (le_csSup hs (mem_image_of_mem mass hz)).trans hm.ge
  apply (le_gap _ _).mpr
  rw [hdist z (fun i => hchain.total hz (hx i)),abs_of_nonpos (sub_nonpos.mpr hmz),neg_sub]

theorem cut [Standard X] (a : X) (t : ℝ) (ht : 0 ≤ t) (ha : t ≤ mass a) :
    ∃ b ≤ a, mass b = t := by
  obtain ⟨x,_,hx⟩ := zorn_le_nonempty₀ {x | x ≤ a ∧ mass x ≤ t}
    (fun c hc hchain y hy => cut_chain_bound a t c hc hchain ⟨y,hy⟩) ⊥
    ⟨bot_le,by simpa using ht⟩
  refine ⟨x,hx.1.1,hx.1.2.eq_of_not_lt fun h => ?_⟩
  obtain ⟨y,hy,hy',hm⟩ := extend_piece hx.1.1 h ha
  exact not_le_of_gt hy (hx.le_of_ge ⟨hy',hm⟩ hy.le)

end Roots
#print axioms Roots.cut_chain_bound
#print axioms Roots.cut
end

/- 17. Column Model -/
noncomputable section
namespace Roots
open Set Filter Topology
variable {X Y Z : Type} [BooleanAlgebra X] [BooleanAlgebra Y] [BooleanAlgebra Z]
  [Prob X] [Prob Y] [Prob Z]

attribute [local instance] probMetric Standard.complete Standard.separable

variable {I : Type} [Fintype I] [Nonempty I]

theorem gap_lt_columns {a b : I → X} {t : ℝ} (h : ∀ i, gap (a i) (b i) < t) :
    gap a b < t := by
  rw [gap_columns,div_lt_iff₀ (by exact_mod_cast Fintype.card_pos)]
  have hh := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => h i)
  simpa only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_comm t] using hh

theorem gap_of_column {a b : I → X} {t : ℝ} (h : gap a b < t / (Fintype.card I : ℝ)) (i : I) :
    gap (a i) (b i) < t := by
  rw [gap_columns,div_lt_div_iff_of_pos_right (by exact_mod_cast Fintype.card_pos)] at h
  exact lt_of_le_of_lt
    (Finset.single_le_sum (f := fun j => gap (a j) (b j)) (fun _ _ => gap_nonneg _ _)
      (Finset.mem_univ i)) h

theorem standard_by_gap {A : Type} [Countable A] (u : A → X)
    (hd : ∀ x : X, ∀ ε : ℝ, 0 < ε → ∃ i, gap x (u i) < ε)
    (hc : ∀ v : ℕ → X, (∀ ε : ℝ, 0 < ε → ∃ N : ℕ,
                  ∀ n ≥ N, ∀ m ≥ N, gap (v n) (v m) < ε) →
           ∃ x, ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, gap (v n) x < ε)
    (ha : ∀ a : X, a ≠ ⊥ → ∃ b : X, b ≠ ⊥ ∧ b < a) : Standard X where
  complete := by
    apply Metric.complete_of_cauchySeq_tendsto
    intro v hv
    obtain ⟨x,hx⟩ := hc v (Metric.cauchySeq_iff.mp hv)
    exact ⟨x,Metric.tendsto_nhds.mpr hx⟩
  separable := ⟨⟨Set.range u,Set.countable_range _,Metric.denseRange_iff.mpr hd⟩⟩
  atomless := ha

instance standard_columns [Standard X] : Standard (I → X) := by
  classical
  obtain ⟨d,hd⟩ := seq_approx (X := X)
  apply standard_by_gap (fun (s : I → ℕ) (i : I) => d (s i))
  · intro x ε hε
    choose s hs using fun i => Metric.denseRange_iff.mp hd (x i) ε hε
    exact ⟨s,gap_lt_columns hs⟩
  · intro u hu
    have hq (i : I) : CauchySeq (fun n => u n i) := by
      apply Metric.cauchySeq_iff.mpr
      intro ε hε
      obtain ⟨N,hN⟩ := hu (ε / (Fintype.card I : ℝ))
        (div_pos hε (by exact_mod_cast Fintype.card_pos))
      exact ⟨N,fun j hj l hl => gap_of_column (hN j hj l hl) i⟩
    choose x hx using fun i => cauchySeq_tendsto_of_complete (hq i)
    refine ⟨x,fun ε hε => ?_⟩
    have h (i : I) := Metric.tendsto_nhds.mp (hx i) ε hε
    filter_upwards [eventually_all.2 h] with j hj using gap_lt_columns hj
  · intro a ha
    obtain ⟨i,hi⟩ := Function.ne_iff.mp ha
    obtain ⟨c,hc,hca⟩ := Standard.atomless (a i) hi
    refine ⟨put i c,fun h => hc (by simpa using congrFun h i),?_⟩
    refine lt_iff_le_not_ge.mpr ⟨?_,?_⟩
    · intro j
      by_cases hj : j = i
      · subst j; rw [put_at]; exact hca.le
      · rw [put_other hj]; exact bot_le
    intro h
    exact not_le_of_gt hca (by simpa using h i)

end Roots
#print axioms Roots.standard_columns
end

/- 18. Aligned -/
noncomputable section
namespace Roots
open Set Filter Topology
variable {X Y Z : Type} [BooleanAlgebra X] [BooleanAlgebra Y] [BooleanAlgebra Z]
  [Prob X] [Prob Y] [Prob Z]

/-- On every Boolean cell cut out by the list of paired tests,
the two sets have equal mass. -/
def Aligned : List (X × Y) → X → Y → Prop
  | [], a, b => mass a = mass b
  | p :: l, a, b => Aligned l (a ⊓ p.1) (b ⊓ p.2) ∧
                      Aligned l (a ⊓ p.1ᶜ) (b ⊓ p.2ᶜ)

variable {l : List (X × Y)} {a : X} {b : Y}

theorem Aligned.meas (h : Aligned l a b) : mass a = mass b := by
  induction l generalizing a b with
  | nil => exact h
  | cons p l ih =>
    rw [Aligned] at h
    rw [← split_mass a p.1,← split_mass b p.2,ih h.1,ih h.2]

theorem Aligned.restrict (h : Aligned l a b) {p : X × Y} (hp : p ∈ l) :
    Aligned l (a ⊓ p.1) (b ⊓ p.2) := by
  induction l generalizing a b with
  | nil => cases hp
  | cons q l ih =>
    rw [Aligned] at h ⊢
    rw [inf_right_comm a p.1 q.1,inf_right_comm b p.2 q.2,
        inf_right_comm a p.1 q.1ᶜ,inf_right_comm b p.2 q.2ᶜ]
    rcases List.mem_cons.mp hp with hq|hm
    · subst p
      constructor
      · simpa [inf_assoc] using h.1
      · simp only [inf_assoc,compl_inf_self,inf_bot_eq]
        clear h ih
        induction l with
        | nil => simp [Aligned]
        | cons r l ih => simp [Aligned,ih]
    exact ⟨ih h.1 hm,ih h.2 hm⟩

theorem Aligned.metric (h : Aligned l ⊤ ⊤) {p q : X × Y} (hp : p ∈ l) (hq : q ∈ l) :
    gap p.1 q.1 = gap p.2 q.2 := by
  have hr {u : X × Y} (hu : u ∈ l) : Aligned l u.1 u.2 := by
    simpa using h.restrict hu
  unfold gap
  rw [(hr hp).meas,(hr hq).meas,((hr hp).restrict hq).meas]

theorem Aligned.swap (h : Aligned l a b) : Aligned (l.map Prod.swap) b a := by
  induction l generalizing a b with
  | nil => exact (Aligned.meas h).symm
  | cons p l ih =>
    rw [Aligned] at h
    exact ⟨ih h.1,ih h.2⟩

omit [Prob X] in
theorem split_lift (s t b : X) (hs : s ≤ b) (ht : t ≤ bᶜ) :
    (s ⊔ t) ⊓ b = s ∧ (s ⊔ t) ⊓ bᶜ = t := by
  have hd : Disjoint t b := disjoint_compl_left.mono_left ht
  have he : Disjoint s bᶜ := disjoint_compl_right.mono_left hs
  simp only [inf_sup_right,inf_eq_left.mpr hs,inf_eq_left.mpr ht,hd.eq_bot,he.eq_bot,
             sup_bot_eq,bot_sup_eq,and_self]

theorem Aligned.choose [Standard Y] (h : Aligned l a b) (z : X) :
    ∃ w ≤ b, Aligned l (a ⊓ z) (b ⊓ w) ∧ Aligned l (a ⊓ zᶜ) (b ⊓ wᶜ) := by
  induction l generalizing a b with
  | nil =>
    have hm := h.meas
    obtain ⟨w,hw,he⟩ := cut b (mass (a ⊓ z)) (mass_nonneg _) (hm ▸ mass_le inf_le_left)
    refine ⟨w,hw,?_,?_⟩
    · rw [Aligned,inf_eq_right.mpr hw,he]
    rw [Aligned,remainder_mass hw,he,← hm]
    linarith [split_mass a z]
  | cons p l ih =>
    rw [Aligned] at h
    obtain ⟨s,hs,hu,hv⟩ := ih h.1
    obtain ⟨t,ht,hw,hz⟩ := ih h.2
    have he := split_lift s t p.2 (hs.trans inf_le_right) (ht.trans inf_le_right)
    have eq (q r u : Y) (hqr : q ⊓ u = r) : qᶜ ⊓ u = rᶜ ⊓ u := by
      rw [← hqr,compl_inf,inf_sup_right,compl_inf_self,sup_bot_eq]
    refine ⟨s ⊔ t,sup_le (hs.trans inf_le_left) (ht.trans inf_le_left),?_,?_⟩
    · rw [Aligned,inf_right_comm a z p.1,inf_right_comm a z p.1ᶜ,
        inf_assoc b,he.1,inf_assoc b,he.2]
      rw [inf_eq_right.mpr hs] at hu
      rw [inf_eq_right.mpr ht] at hw
      rw [inf_eq_right.mpr (hs.trans inf_le_left),inf_eq_right.mpr (ht.trans inf_le_left)]
      exact ⟨hu,hw⟩
    rw [Aligned,inf_right_comm a zᶜ p.1,inf_right_comm a zᶜ p.1ᶜ,
        inf_assoc b,eq _ _ _ he.1,inf_assoc b,eq _ _ _ he.2,← inf_assoc,← inf_assoc,
        inf_right_comm b sᶜ p.2,inf_right_comm b tᶜ p.2ᶜ]
    exact ⟨hv,hz⟩

end Roots
#print axioms Roots.Aligned.metric
#print axioms Roots.Aligned.choose
end

/- 19. Back Forth -/
noncomputable section
namespace Roots
open Set Filter Topology
variable {X Y Z : Type} [BooleanAlgebra X] [BooleanAlgebra Y] [BooleanAlgebra Z]
  [Prob X] [Prob Y] [Prob Z]

attribute [local instance] probMetric Standard.complete Standard.separable

variable {l : List (X × Y)}

theorem Aligned.more [Standard X] [Standard Y] (h : Aligned l ⊤ ⊤) (z : X) (w : Y) :
    ∃ m : List (X × Y), Aligned m ⊤ ⊤ ∧ (∀ p ∈ l, p ∈ m) ∧
      (∃ y, (z,y) ∈ m) ∧ (∃ x, (x,w) ∈ m) := by
  obtain ⟨y,_,h₁,h₂⟩ := h.choose z
  have hj : Aligned ((z,y)::l) ⊤ ⊤ := ⟨h₁,h₂⟩
  have hs := hj.swap
  obtain ⟨x,_,h₃,h₄⟩ := hs.choose w
  have hk : Aligned ((w,x)::(((z,y)::l).map Prod.swap)) ⊤ ⊤ := ⟨h₃,h₄⟩
  refine ⟨(x,w)::(z,y)::l,?_,fun p hp => by simp [hp],⟨y,by simp⟩,⟨x,by simp⟩⟩
  simpa [List.map_map,Function.comp_def] using hk.swap

/-- Back-and-forth on two dense sequences gives a partial isometry with
dense domain and range containing every originally specified pair. -/
theorem Aligned.dense_pairs [Standard X] [Standard Y] (h : Aligned l ⊤ ⊤) :
    ∃ R : Set (X × Y), (∀ p ∈ l, p ∈ R) ∧
      (∀ p ∈ R, mass p.1 = mass p.2) ∧
      (∀ p ∈ R, ∀ q ∈ R, gap p.1 q.1 = gap p.2 q.2) ∧
      (∀ x : X, ∀ ε : ℝ, 0 < ε → ∃ p ∈ R, gap x p.1 < ε) ∧
      ∀ y : Y, ∀ ε : ℝ, 0 < ε → ∃ p ∈ R, gap y p.2 < ε := by
  obtain ⟨d,hd⟩ := seq_approx (X := X)
  obtain ⟨e,he⟩ := seq_approx (X := Y)
  let L := {m : List (X × Y) // Aligned m ⊤ ⊤}
  have next_step (n : ℕ) (m : L) :
      ∃ r : L, (∀ p ∈ m.val, p ∈ r.val) ∧ (∃ y, (d n,y) ∈ r.val) ∧
          (∃ x, (x,e n) ∈ r.val) := by
    obtain ⟨r,hr,hm⟩ := m.property.more (d n) (e n)
    exact ⟨⟨r,hr⟩,hm⟩
  choose step hs using next_step
  let u : ℕ → L := Nat.rec ⟨l,h⟩ step
  have hstep n : u (n+1) = step n (u n) := rfl
  have hm : Monotone (fun n => {p | p ∈ (u n).val}) := by
    apply monotone_nat_of_le_succ
    intro n
    rw [hstep]
    exact (hs n (u n)).1
  let R := {p | ∃ n, p ∈ (u n).val}
  refine ⟨R,fun p hp => ⟨0,hp⟩,?_,?_,?_,?_⟩
  · rintro p ⟨n,hn⟩
    simpa using ((u n).property.restrict hn).meas
  · rintro p ⟨n,hn⟩ q ⟨m,hq⟩
    exact (u (n ⊔ m)).property.metric (hm le_sup_left hn) (hm le_sup_right hq)
  · intro x ε hε
    obtain ⟨n,hn⟩ := Metric.denseRange_iff.mp hd x ε hε
    obtain ⟨y,hy⟩ := (hs n (u n)).2.1
    exact ⟨(d n,y),⟨n+1,hy⟩,hn⟩
  intro y ε hε
  obtain ⟨n,hn⟩ := Metric.denseRange_iff.mp he y ε hε
  obtain ⟨x,hx⟩ := (hs n (u n)).2.2
  exact ⟨(x,e n),⟨n+1,hx⟩,hn⟩

end Roots
#print axioms Roots.Aligned.more
#print axioms Roots.Aligned.dense_pairs
end

/- 20. Iso Extension -/
noncomputable section
namespace Roots
open Set Filter Topology
variable {X Y Z : Type} [BooleanAlgebra X] [BooleanAlgebra Y] [BooleanAlgebra Z]
  [Prob X] [Prob Y] [Prob Z]

attribute [local instance] probMetric Standard.complete Standard.separable

variable {R : Set (X × Y)}

def PairLimit (R : Set (X × Y)) (x : X) (y : Y) : Prop :=
  ∃ a : ℕ → X, ∃ b : ℕ → Y, (∀ n, (a n,b n) ∈ R) ∧
       Tendsto a atTop (𝓝 x) ∧ Tendsto b atTop (𝓝 y)

theorem PairLimit.of_mem {x : X} {y : Y} (h : (x,y) ∈ R) : PairLimit R x y :=
  ⟨fun _ => x,fun _ => y,fun _ => h,tendsto_const_nhds,tendsto_const_nhds⟩

theorem PairLimit.transfer [Standard Y]
    (he : ∀ p ∈ R, ∀ q ∈ R, gap p.1 q.1 = gap p.2 q.2)
    (hd : ∀ x : X, ∀ ε : ℝ, 0 < ε → ∃ p ∈ R, gap x p.1 < ε) (x : X) :
    ∃ y : Y, PairLimit R x y := by
  choose p hp hx using fun n : ℕ => hd x (1/((n:ℝ)+1)) (by positivity)
  let a (n : ℕ) := (p n).1
  let b (n : ℕ) := (p n).2
  have ha : Tendsto a atTop (𝓝 x) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually
      (gt_mem_nhds hε)] with n hn
    rw [dist_comm,dist_gap]
    exact (hx n).trans hn
  have hc : CauchySeq b :=
    cauchy_transfer ha.cauchySeq (fun i j => (he _ (hp i) _ (hp j)).symm)
  obtain ⟨y,hy⟩ := cauchySeq_tendsto_of_complete hc
  exact ⟨y,a,b,hp,ha,hy⟩

theorem PairLimit.metric
    (he : ∀ p ∈ R, ∀ q ∈ R, gap p.1 q.1 = gap p.2 q.2)
    {x u : X} {y v : Y} (hxy : PairLimit R x y) (huv : PairLimit R u v) :
    gap x u = gap y v := by
  obtain ⟨a,b,hm,ha,hb⟩ := hxy
  obtain ⟨c,d,hn,hc,hd⟩ := huv
  exact real_limit_eq (ha.dist hc)
    ((hb.dist hd).congr' (Eventually.of_forall fun i => (he _ (hm i) _ (hn i)).symm))

theorem PairLimit.meas (he : ∀ p ∈ R, mass p.1 = mass p.2)
    {x : X} {y : Y} (h : PairLimit R x y) : mass x = mass y := by
  obtain ⟨a,b,hm,ha,hb⟩ := h
  exact real_limit_eq ((continuous_mass.tendsto x).comp ha)
    (((continuous_mass.tendsto y).comp hb).congr'
      (Eventually.of_forall fun i => (he _ (hm i)).symm))

theorem iso_of_pairs [Standard X] [Standard Y]
    (hm : ∀ p ∈ R, mass p.1 = mass p.2)
    (he : ∀ p ∈ R, ∀ q ∈ R, gap p.1 q.1 = gap p.2 q.2)
    (hd : ∀ x : X, ∀ ε : ℝ, 0 < ε → ∃ p ∈ R, gap x p.1 < ε)
    (hd' : ∀ y : Y, ∀ ε : ℝ, 0 < ε → ∃ p ∈ R, gap y p.2 < ε) :
    ∃ e : Iso X Y, ∀ p ∈ R, e p.1 = p.2 := by
  choose f hf using PairLimit.transfer he hd
  have hmeas (x : X) : mass (f x) = mass x := (PairLimit.meas hm (hf x)).symm
  have hgap (x u : X) : gap (f x) (f u) = gap x u :=
    (PairLimit.metric he (hf x) (hf u)).symm
  have hin : Function.Injective f := by
    intro x u h
    apply gap_eq_zero
    rw [← hgap,h,gap_self]
  have heq (x : X) (y : Y) (h : PairLimit R x y) : f x = y := by
    apply gap_eq_zero
    rw [← PairLimit.metric he (hf x) h,gap_self]
  have hon : Function.Surjective f := by
    intro y
    let D : Set (Y × X) := {p | p.swap ∈ R}
    have h₁ : ∀ p ∈ D, ∀ q ∈ D, gap p.1 q.1 = gap p.2 q.2 :=
      fun p hp q hq => (he p.swap hp q.swap hq).symm
    have h₂ : ∀ v : Y, ∀ ε : ℝ, 0 < ε → ∃ p ∈ D, gap v p.1 < ε := by
      intro v ε hε
      obtain ⟨p,hp,hv⟩ := hd' v ε hε
      exact ⟨p.swap,hp,hv⟩
    obtain ⟨x,a,b,hm',ha,hb⟩ := PairLimit.transfer h₁ h₂ y
    exact ⟨x,heq _ _ ⟨b,a,hm',hb,ha⟩⟩
  let e : X ≃o Y := {
    toEquiv := Equiv.ofBijective f ⟨hin,hon⟩
    map_rel_iff' := by
      intro x u
      change f x ≤ f u ↔ x ≤ u
      rw [le_gap,le_gap,hgap,hmeas,hmeas] }
  exact ⟨⟨e,hmeas⟩,fun p hp => heq p.1 p.2 (PairLimit.of_mem hp)⟩

theorem Aligned.extend [Standard X] [Standard Y] {l : List (X × Y)} (h : Aligned l ⊤ ⊤) :
    ∃ e : Iso X Y, ∀ p ∈ l, e p.1 = p.2 := by
  obtain ⟨R,hR,hm,he,hd,hd'⟩ := h.dense_pairs
  obtain ⟨e,hf⟩ := iso_of_pairs hm he hd hd'
  exact ⟨e,fun p hp => hf p (hR p hp)⟩

theorem standard_iso (X Y : Type) [BooleanAlgebra X] [BooleanAlgebra Y] [Prob X] [Prob Y]
    [Standard X] [Standard Y] : Nonempty (Iso X Y) := by
  have h : Aligned ([] : List (X × Y)) ⊤ ⊤ := by simp [Aligned]
  exact ⟨h.extend.choose⟩

end Roots
#print axioms Roots.iso_of_pairs
#print axioms Roots.Aligned.extend
#print axioms Roots.standard_iso
end

/- 21. Same Space -/
noncomputable section
namespace Roots
open Set Filter Topology
variable {X Y Z : Type} [BooleanAlgebra X] [BooleanAlgebra Y] [BooleanAlgebra Z]
  [Prob X] [Prob Y] [Prob Z]

variable {I J : Type} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]

theorem const_mass (x : X) : mass (fun _ : I => x) = mass x := by
  rw [mass_columns,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (by exact_mod_cast Fintype.card_ne_zero)

theorem diagonal_align (l : List X) (x : X) :
    Aligned (l.map fun u => (u,fun _ : I => fun _ : J => u)) x
        (fun _ : I => fun _ : J => x) := by
  induction l generalizing x with
  | nil => exact ((const_mass (I := I) (fun _ : J => x)).trans (const_mass _)).symm
  | cons u l ih => exact ⟨ih (x ⊓ u), ih (x ⊓ uᶜ)⟩

theorem column_identification [Standard X] (D : Finset X) :
    ∃ e : Iso X (I → J → X), ∀ x ∈ D, e x = (fun _ _ => x) := by
  obtain ⟨e,he⟩ := (diagonal_align (I := I) (J := J) D.toList ⊤).extend
  exact ⟨e,fun x hx => he _ (List.mem_map_of_mem (Finset.mem_toList.mpr hx))⟩

variable {k : ℕ} [NeZero k]

/-- The reduction on the original algebra, including the statement
about the measures and number of invariant atoms. -/
theorem global_reduction (X : Type) [BooleanAlgebra X] [Prob X] [Standard X] (hk : 2 ≤ k) :
    ∃ f : Inputs X → G X, Continuous f ∧
      (∀ p, EqualComponents (f p) k) ∧ ∀ p, relation p ↔ f p ∈ powerSet X k := by
  obtain ⟨e⟩ := standard_iso (ZMod k → ZMod k → X) X
  refine ⟨fun p => e.carry (diagonal (code (k := k) p.1.1 p.2.1)),
    (carry_continuous e).comp (map_continuous k),fun p =>
    (diagonal_components _ (code_ergodic p.1.2 p.2.2)).carry e,?_⟩
  intro p
  rw [Iso.power_carry]
  exact code_iff hk p.1.2 p.2.2

omit [Fintype J] [Nonempty J] in
theorem padded_estimate (J : Type) [Fintype J] (W T S : G X) (x : X) :
    gap (padded k J W T S (fun _ _ => x)) (fun _ _ => W x)
      ≤ (k : ℝ) / ((k : ℝ) + Fintype.card J) := by
  rw [gap_columns,Fintype.card_sum,ZMod.card,Nat.cast_add,Fintype.sum_sum_type]
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hz (j : J) :
      gap (padded k J W T S (fun _ _ => x) (Sum.inr j)) (fun _ => W x) = 0 :=
    gap_self _
  simp only [hz,Finset.sum_const_zero,add_zero]
  refine le_trans (Finset.sum_le_sum (fun i _ => gap_le _ _)) ?_
  simp [ZMod.card]

omit [NeZero k] in
theorem choose_padding (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ n : ℕ, (k : ℝ) / ((k : ℝ) + Fintype.card (Fin n)) < ε := by
  obtain ⟨n,hn⟩ := exists_nat_gt ((k:ℝ) / ε)
  have hp : 0 < (n:ℝ) := lt_of_le_of_lt (by positivity) hn
  refine ⟨n,?_⟩
  rw [Fintype.card_fin,div_lt_iff₀ (by positivity),mul_comm]
  exact (div_lt_iff₀ hε).mp (hn.trans_le (le_add_of_nonneg_left (by positivity)))

end Roots
#print axioms Roots.column_identification
#print axioms Roots.global_reduction
#print axioms Roots.padded_estimate
end

/- 22. Local Reduction -/
noncomputable section
namespace Roots
open Set Filter Topology
variable {X Y Z : Type} [BooleanAlgebra X] [BooleanAlgebra Y] [BooleanAlgebra Z]
  [Prob X] [Prob Y] [Prob Z]

variable {k : ℕ} [NeZero k]

/-- In a prescribed finite test neighbourhood, the uniform estimate holds
simultaneously for every pair of inputs, using one fixed isomorphism. -/
theorem neighborhood_reduction [Standard X] (hk : 2 ≤ k) (W : G X) (D : Finset X)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ f : Inputs X → G X, Continuous f ∧ (∀ p, relation p ↔ f p ∈ powerSet X k) ∧
      ∀ p, ∀ x ∈ D, gap (f p x) (W x) < ε := by
  classical
  obtain ⟨n,hn⟩ := choose_padding k hε
  obtain ⟨e,he⟩ := column_identification (I := ZMod k ⊕ Fin n) (J := ZMod k)
    (D ∪ D.image W)
  refine ⟨fun p => e.symm.carry (padded k (Fin n) W p.1.1 p.2.1),
    (carry_continuous e.symm).comp (padded_continuous k (Fin n) W),?_,?_⟩
  · intro p
    rw [Iso.power_carry]
    exact padded_iff hk p.1.2 p.2.2 W
  intro p x hx
  rw [Iso.carry_apply,Iso.symm_symm,← e.gap_apply, Iso.apply_symm_apply,
      he x (Finset.mem_union_left _ hx),
      he (W x) (Finset.mem_union_right _ (Finset.mem_image_of_mem W hx))]
  exact (padded_estimate _ _ _ _ _).trans_lt hn

theorem local_reduction [Standard X] (hk : 2 ≤ k) {V : Set (G X)}
    (hv : IsOpen V) (hn : V.Nonempty) :
    ∃ f : Inputs X → V, Continuous f ∧ ∀ p, relation p ↔ (f p).val ∈ powerSet X k := by
  obtain ⟨W,hW⟩ := hn
  obtain ⟨D,ε,hε,hD⟩ := weak_open_tests hv hW
  obtain ⟨f,hf,he,ht⟩ := neighborhood_reduction hk W D ε hε
  exact ⟨fun p => ⟨f p,hD _ (ht p)⟩,hf.subtype_mk _,he⟩

end Roots
#print axioms Roots.neighborhood_reduction
#print axioms Roots.local_reduction
end

/- 23. Coordinates -/
noncomputable section
namespace Roots
open Set Filter Topology
variable {X Y Z : Type} [BooleanAlgebra X] [BooleanAlgebra Y] [BooleanAlgebra Z]
  [Prob X] [Prob Y] [Prob Z]

attribute [local instance] probMetric Standard.complete Standard.separable

abbrev Coords (X : Type) := (ℕ ⊕ ℕ) → X

def coords (d : ℕ → X) (g : G X) : Coords X :=
  Sum.elim (fun i => g (d i)) (fun i => g⁻¹ (d i))

theorem apply_continuous (x : X) : Continuous (fun g : G X => g x) := by
  apply continuous_iff_continuousAt.mpr
  intro g
  apply tendsto_iff_dist_tendsto_zero.mpr
  exact weak_tendsto.mp (show Tendsto id (𝓝 g) (𝓝 g) from tendsto_id) x

theorem coords_continuous (d : ℕ → X) : Continuous (coords d) := by
  apply continuous_pi
  intro i
  cases i with
  | inl i => exact apply_continuous _
  | inr i => exact (apply_continuous _).comp continuous_inv

variable {d : ℕ → X}

theorem coords_injective (hd : DenseRange d) : Function.Injective (coords d) := by
  intro g h he
  apply Iso.ext
  intro x
  exact hd.equalizer (iso_isometry g).continuous (iso_isometry h).continuous
    (funext fun i => congrFun he (Sum.inl i)) ▸ rfl

theorem coords_inducing (hd : DenseRange d) : IsInducing (coords d) := by
  apply isInducing_iff_nhds.mpr
  intro g
  apply le_antisymm
  · exact map_le_iff_le_comap.mp ((coords_continuous _).tendsto g)
  let L := comap (coords d) (𝓝 (coords d g))
  have hc : Tendsto (coords d) L (𝓝 (coords d g)) := tendsto_comap
  suffices Tendsto id L (𝓝 g) from tendsto_id'.mp this
  apply weak_tendsto.mpr
  intro x
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨n,hn⟩ := Metric.denseRange_iff.mp hd x (ε/3) (by positivity)
  have ht : Tendsto (fun h : G X => h (d n)) L (𝓝 (g (d n))) :=
    tendsto_pi_nhds.mp hc (Sum.inl n)
  filter_upwards [Metric.tendsto_nhds.mp ht (ε/3) (by positivity)] with h hh
  change dist (gap (h x) (g x)) 0 < ε
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (gap_nonneg _ _)]
  rw [dist_gap] at hh hn
  have h₁ := gap_triangle (h x) (h (d n)) (g x)
  have h₂ := gap_triangle (h (d n)) (g (d n)) (g x)
  rw [Iso.gap_apply] at h₁ h₂
  rw [gap_symm (d n) x] at h₂
  linarith

end Roots
#print axioms Roots.coords_injective
#print axioms Roots.coords_inducing
end

/- 24. Polish Group -/
noncomputable section
namespace Roots
open Set Filter Topology
variable {X Y Z : Type} [BooleanAlgebra X] [BooleanAlgebra Y] [BooleanAlgebra Z]
  [Prob X] [Prob Y] [Prob Z]



variable {d : ℕ → X}
section
attribute [local instance] probMetric Standard.complete Standard.separable

def graphPair (d : ℕ → X) (c : Coords X) : ℕ ⊕ ℕ → X × X :=
  Sum.elim (fun i => (d i,c (.inl i))) (fun i => (c (.inr i),d i))

theorem graphPair_continuous (d : ℕ → X) (i : ℕ ⊕ ℕ) :
    Continuous (fun c => graphPair d c i) := by
  cases i with
  | inl i => exact continuous_const.prodMk (continuous_apply _)
  | inr i => exact (continuous_apply _).prodMk continuous_const

theorem graphPair_maps (d : ℕ → X) (g : G X) (i : ℕ ⊕ ℕ) :
    g (graphPair d (coords d g) i).1 = (graphPair d (coords d g) i).2 := by
  cases i with
  | inl _ => rfl
  | inr i => exact apply_inv_apply g (d i)

def Compatible (d : ℕ → X) (c : Coords X) : Prop :=
  (∀ i, mass (graphPair d c i).1 = mass (graphPair d c i).2) ∧
  (∀ i j, gap (graphPair d c i).1 (graphPair d c j).1 =
          gap (graphPair d c i).2 (graphPair d c j).2)

end
theorem closed_paired {A I : Type} [TopologicalSpace A] (f g : I → A → ℝ)
    (hf : ∀ i, Continuous (f i)) (hg : ∀ i, Continuous (g i)) :
    IsClosed {a | ∀ i, f i a = g i a} := by
  rw [Set.ofPred_forall]
  exact isClosed_iInter fun i => isClosed_eq (hf i) (hg i)

theorem closed_paired₂ {A I : Type} [TopologicalSpace A] (f g : I → I → A → ℝ)
    (hf : ∀ i j, Continuous (f i j)) (hg : ∀ i j, Continuous (g i j)) :
    IsClosed {a | ∀ i j, f i j a = g i j a} := by
  rw [Set.ofPred_forall]
  exact isClosed_iInter fun i => closed_paired (f i) (g i) (hf i) (hg i)

attribute [local instance] probMetric Standard.complete Standard.separable

theorem compatible_closed (d : ℕ → X) : IsClosed {c | Compatible d c} := by
  have h₁ := closed_paired (fun i c => mass (graphPair d c i).1)
    (fun i c => mass (graphPair d c i).2)
    (fun i => continuous_mass.comp (graphPair_continuous d i).fst)
    (fun i => continuous_mass.comp (graphPair_continuous d i).snd)
  have h₂ := closed_paired₂ (fun i j c => gap (graphPair d c i).1 (graphPair d c j).1)
    (fun i j c => gap (graphPair d c i).2 (graphPair d c j).2)
    (fun i j => (graphPair_continuous d i).fst.dist (graphPair_continuous d j).fst)
    (fun i j => (graphPair_continuous d i).snd.dist (graphPair_continuous d j).snd)
  exact h₁.inter h₂

theorem coords_range [Standard X] (hd : DenseRange d) :
    range (coords d) = {c | Compatible d c} := by
  ext c
  constructor
  · rintro ⟨g,rfl⟩
    constructor
    · intro i
      rw [← graphPair_maps d g i,Iso.mass_apply]
    intro i j
    rw [← graphPair_maps d g i,← graphPair_maps d g j,Iso.gap_apply]
  intro h
  let R := range (graphPair d c)
  have h₁ : ∀ p ∈ R, mass p.1 = mass p.2 := by
    rintro _ ⟨i,rfl⟩
    exact h.1 i
  have h₂ : ∀ p ∈ R, ∀ q ∈ R, gap p.1 q.1 = gap p.2 q.2 := by
    rintro _ ⟨i,rfl⟩ _ ⟨j,rfl⟩
    exact h.2 i j
  have h₃ : ∀ x : X, ∀ ε : ℝ, 0 < ε → ∃ p ∈ R, gap x p.1 < ε := by
    intro x ε hε
    obtain ⟨i,hi⟩ := Metric.denseRange_iff.mp hd x ε hε
    exact ⟨_,⟨.inl i,rfl⟩,hi⟩
  have h₄ : ∀ y : X, ∀ ε : ℝ, 0 < ε → ∃ p ∈ R, gap y p.2 < ε := by
    intro x ε hε
    obtain ⟨i,hi⟩ := Metric.denseRange_iff.mp hd x ε hε
    exact ⟨_,⟨.inr i,rfl⟩,hi⟩
  obtain ⟨g,hg⟩ := iso_of_pairs h₁ h₂ h₃ h₄
  refine ⟨g,funext fun i => ?_⟩
  cases i with
  | inl i => exact hg _ ⟨.inl i,rfl⟩
  | inr i =>
    apply g.injective
    exact (apply_inv_apply g _).trans (hg _ ⟨.inr i,rfl⟩).symm

theorem coordinates_embedding [Standard X] (hd : DenseRange d) :
    IsClosedEmbedding (coords d) :=
  ⟨⟨coords_inducing hd,coords_injective hd⟩,by rw [coords_range hd]; exact compatible_closed d⟩

instance group_polish [Standard X] : PolishSpace (G X) := by
  obtain ⟨d,hd⟩ := seq_approx (X := X)
  exact (coordinates_embedding hd).polishSpace

end Roots
#print axioms Roots.coordinates_embedding
#print axioms Roots.group_polish
end

/- 25. Diagonal Analytic -/
noncomputable section
namespace Roots
open Set Filter Topology
variable {X Y Z : Type} [BooleanAlgebra X] [BooleanAlgebra Y] [BooleanAlgebra Z]
  [Prob X] [Prob Y] [Prob Z]

open MeasureTheory TopologicalSpace

abbrev Baire := ℕ → ℕ

/-- A closed set with every closed subset as a section. The code records
which members of a countable basis lie inside the complementary open set. -/
theorem universal_closed (A : Type) [TopologicalSpace A] [SecondCountableTopology A] :
    ∃ C : Set (Baire × A), IsClosed C ∧
      ∀ s : Set A, IsClosed s → ∃ p : Baire, ∀ x : A, (p,x) ∈ C ↔ x ∈ s := by
  classical
  let B := countableBasis A
  have hb : IsTopologicalBasis B := isBasis_countableBasis A
  have : Countable B := countable_coe_iff.mpr (countable_countableBasis A)
  obtain ⟨m,hm⟩ := Countable.exists_injective_nat B
  let U (b : B) := {q : Baire × A | q.1 (m b) ≠ 0} ∩ (Prod.snd ⁻¹' b.val)
  have hu (b : B) : IsOpen (U b) :=
    (isOpen_ne_fun ((continuous_apply (m b)).comp continuous_fst) continuous_const).inter
    ((hb.isOpen b.property).preimage continuous_snd)
  refine ⟨(⋃ b, U b)ᶜ,(isOpen_iUnion hu).isClosed_compl,?_⟩
  intro s hs
  let p : Baire := fun n => if ∃ b : B, n = m b ∧ b.val ⊆ sᶜ then 1 else 0
  have hq (b : B) : p (m b) ≠ 0 ↔ b.val ⊆ sᶜ := by
    simp [p,hm.eq_iff]
  refine ⟨p,fun x => ?_⟩
  have h : (p,x) ∈ ⋃ b, U b ↔ x ∈ sᶜ := by
    constructor
    · intro hx
      obtain ⟨b,hs'⟩ := mem_iUnion.mp hx
      exact (hq b).mp hs'.1 hs'.2
    intro hx
    obtain ⟨v,hv,hx',hv'⟩ := hb.exists_subset_of_mem_open hx hs.isOpen_compl
    exact mem_iUnion.mpr ⟨⟨v,hv⟩,(hq _).mpr hv',hx'⟩
  simp only [mem_compl_iff,h,not_not]

theorem closed_projection {s : Set Baire} (hs : AnalyticSet s) :
    ∃ C : Set (Baire × Baire), IsClosed C ∧ ∀ x, x ∈ s ↔ ∃ y, (x,y) ∈ C := by
  rw [AnalyticSet] at hs
  rcases hs with rfl|⟨f,hf,rfl⟩
  · exact ⟨∅,isClosed_empty,by simp⟩
  refine ⟨{z | f z.2 = z.1},isClosed_eq (hf.comp continuous_snd) continuous_fst,?_⟩
  intro x
  exact Iff.rfl

/-- A diagonal projection is analytic, but its complement cannot be analytic. -/
theorem separating_analytic : ∃ s : Set Baire, AnalyticSet s ∧ ¬ AnalyticSet sᶜ := by
  obtain ⟨C,hc,hu⟩ := universal_closed (Baire × Baire)
  let D := {z : Baire × Baire | (z.1,z) ∈ C}
  have hd : IsClosed D := hc.preimage (continuous_fst.prodMk continuous_id)
  let s := Prod.fst '' D
  refine ⟨s,hd.analyticSet.image_of_continuous continuous_fst,?_⟩
  intro ha
  obtain ⟨P,hp,hproj⟩ := closed_projection ha
  obtain ⟨p,hc'⟩ := hu P hp
  have hdia : p ∈ s ↔ p ∈ sᶜ := by
    rw [hproj]
    constructor
    · rintro ⟨⟨x,y⟩,hxy,hx⟩
      change x = p at hx
      subst x
      exact ⟨y,(hc' _).mp hxy⟩
    rintro ⟨y,hy⟩
    exact ⟨(p,y),(hc' _).mpr hy,rfl⟩
  exact iff_not_self hdia

end Roots
#print axioms Roots.universal_closed
#print axioms Roots.separating_analytic
end

/- 26. Complexity -/
noncomputable section
namespace Roots
open Set Filter Topology
variable {X Y Z : Type} [BooleanAlgebra X] [BooleanAlgebra Y] [BooleanAlgebra Z]
  [Prob X] [Prob Y] [Prob Z]

open MeasureTheory

/-- Continuous hardness from all analytic subsets of Baire space. -/
def AnalyticHard {A : Type} [TopologicalSpace A] (s : Set A) : Prop :=
  ∀ D : Set Baire, AnalyticSet D → ∃ f : Baire → A, Continuous f ∧
    ∀ p, p ∈ D ↔ f p ∈ s

def CompleteAnalytic {A : Type} [TopologicalSpace A] (s : Set A) : Prop :=
  AnalyticSet s ∧ AnalyticHard s

def BorelSet {A : Type} [TopologicalSpace A] (s : Set A) : Prop :=
  @MeasurableSet A (borel A) s

theorem BorelSet.analytic {A : Type} [TopologicalSpace A] [PolishSpace A] {s : Set A}
    (h : BorelSet s) : AnalyticSet s := by
  let : MeasurableSpace A := borel A
  have : BorelSpace A := ⟨rfl⟩
  exact MeasurableSet.analyticSet h

theorem AnalyticHard.not_borel {A : Type} [TopologicalSpace A] {s : Set A}
    (h : AnalyticHard s) : ¬ BorelSet s := by
  intro hB
  obtain ⟨D,hD,hc⟩ := separating_analytic
  obtain ⟨f,hf,he⟩ := h D hD
  have hx : D = f ⁻¹' s := Set.ext he
  apply hc
  apply BorelSet.analytic
  rw [hx,← preimage_compl]
  exact hf.borel_measurable (MeasurableSet.compl hB)

theorem AnalyticHard.reduce {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    {s : Set A} {t : Set B} (h : AnalyticHard s) {f : A → B} (hf : Continuous f)
    (he : ∀ x, x ∈ s ↔ f x ∈ t) : AnalyticHard t := by
  intro D hD
  obtain ⟨g,hg,hr⟩ := h D hD
  exact ⟨f ∘ g,hf.comp hg,fun p => (hr p).trans (he _)⟩

theorem relative_range_analytic {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    [PolishSpace A] {V : Set B} (hv : IsOpen V) {f : A → B} (hf : Continuous f) :
    AnalyticSet {x : V | x.val ∈ range f} := by
  let U := f ⁻¹' V
  have : PolishSpace U := (hv.preimage hf).polishSpace
  let g : U → V := fun x => ⟨f x.val,x.property⟩
  have hg : Continuous g := (hf.comp continuous_subtypeVal).subtype_mk _
  have he : {x : V | x.val ∈ range f} = range g := by
    ext x
    constructor
    · rintro ⟨a,ha⟩
      exact ⟨⟨a,show f a ∈ V from ha.symm ▸ x.property⟩,Subtype.ext ha⟩
    rintro ⟨a,rfl⟩
    exact ⟨a.val,rfl⟩
  rw [he]
  exact analyticSet_range_of_polishSpace hg

/-- The external input is exactly the hardness part of the
Foreman–Rudolph–Weiss conjugacy theorem on ergodic transformations. -/
def FRW (X : Type) [BooleanAlgebra X] [Prob X] : Prop :=
  AnalyticHard {p : Inputs X | relation p}

/-- The separate external generic-roots theorem of King. -/
def King (X : Type) [BooleanAlgebra X] [Prob X] : Prop :=
  {g : G X | ∀ k : ℕ, 0 < k → g ∈ powerSet X k} ∈ residual (G X)

theorem power_analytic [Standard X] (k : ℕ) : AnalyticSet (powerSet X k) :=
  analyticSet_range_of_polishSpace (continuous_pow k)

theorem power_complete [Standard X] (h : FRW X) {k : ℕ} (hk : 2 ≤ k) :
    CompleteAnalytic (powerSet X k) ∧ ¬ BorelSet (powerSet X k) := by
  have : NeZero k := ⟨by omega⟩
  obtain ⟨f,hf,_,he⟩ := global_reduction X hk
  have hh : AnalyticHard (powerSet X k) := AnalyticHard.reduce h hf he
  exact ⟨⟨power_analytic k,hh⟩,hh.not_borel⟩

theorem squares [Standard X] (h : FRW X) (hk : King X) :
    ¬ BorelSet (powerSet X 2) ∧ powerSet X 2 ∈ residual (G X) :=
  ⟨(power_complete h le_rfl).2,mem_of_superset hk fun _ hg => hg _ (by decide)⟩

theorem relative_power_complete [Standard X] (h : FRW X) {k : ℕ} (hk : 2 ≤ k)
    {V : Set (G X)} (hv : IsOpen V) (hn : V.Nonempty) :
    CompleteAnalytic {x : V | x.val ∈ powerSet X k} ∧
    ¬ BorelSet {x : V | x.val ∈ powerSet X k} := by
  have : NeZero k := ⟨by omega⟩
  obtain ⟨f,hf,he⟩ := local_reduction hk hv hn
  have hh : AnalyticHard {x : V | x.val ∈ powerSet X k} :=
    AnalyticHard.reduce h hf he
  exact ⟨⟨relative_range_analytic hv (continuous_pow k),hh⟩,hh.not_borel⟩

end Roots
#print axioms Roots.AnalyticHard.not_borel
#print axioms Roots.power_analytic
#print axioms Roots.power_complete
#print axioms Roots.squares
#print axioms Roots.relative_power_complete
end

/- 27. Periods -/
noncomputable section
namespace Roots
open Set Filter Topology
variable {X Y Z : Type} [BooleanAlgebra X] [BooleanAlgebra Y] [BooleanAlgebra Z]
  [Prob X] [Prob Y] [Prob Z]

open Function
variable {A : Type} {f : A → A} {k : ℕ}

def cyclesOf (f : A → A) (x : A) : Set A := range fun n : ℕ => f^[n] x

theorem cyclesOf_step {x : A} (h : IsPeriodicPt f k x) (hk : 0 < k) :
    cyclesOf f (f x) = cyclesOf f x := by
  ext y
  constructor
  · rintro ⟨n,rfl⟩
    exact ⟨n+1,iterate_succ_apply f n x⟩
  rintro ⟨n,rfl⟩
  refine ⟨n+(k-1),?_⟩
  dsimp only
  rw [← iterate_succ_apply,show (n + (k-1)).succ = n+k from by omega,iterate_add_apply]
  exact congrArg (f^[n]) h

theorem cyclesOf_all (h : ∀ x : A, IsPeriodicPt f k x) (hk : 0 < k) (x : A) (n : ℕ) :
    cyclesOf f (f^[n] x) = cyclesOf f x := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply',cyclesOf_step (h _) hk,ih]

theorem cyclesOf_card (h : ∀ x : A, minimalPeriod f x = k) (hk : 0 < k) (x : A) :
    Nat.card {a // rangeFactorization (cyclesOf f) a =
                   rangeFactorization (cyclesOf f) x} = k := by
  have hp (a : A) : IsPeriodicPt f k a := h a ▸ isPeriodicPt_minimalPeriod f a
  let F := {a // rangeFactorization (cyclesOf f) a = rangeFactorization (cyclesOf f) x}
  let u : Fin k → F := fun n => ⟨f^[n.val] x,Subtype.ext (cyclesOf_all hp hk x n.val)⟩
  have hin : Injective u := by
    intro n m hnm
    apply Fin.ext
    apply iterate_injOn_Iio_minimalPeriod (f := f) (x := x)
    · simpa only [mem_Iio,h] using n.isLt
    · simpa only [mem_Iio,h] using m.isLt
    exact congrArg Subtype.val hnm
  have hon : Surjective u := by
    rintro ⟨z,hz⟩
    have he : cyclesOf f z = cyclesOf f x := congrArg Subtype.val hz
    have hz' : z ∈ cyclesOf f x := he ▸ (show z ∈ cyclesOf f z from ⟨0,rfl⟩)
    obtain ⟨n,rfl⟩ := hz'
    exact ⟨⟨n%k,Nat.mod_lt _ hk⟩,Subtype.ext ((hp x).iterate_mod_apply n)⟩
  rw [← Nat.card_congr (Equiv.ofBijective u ⟨hin,hon⟩),Nat.card_eq_fintype_card,Fintype.card_fin]

theorem period_dvd_card [Finite A] (h : ∀ x : A, minimalPeriod f x = k)
    (hk : 0 < k) : k ∣ Nat.card A := by
  classical
  let := Fintype.ofFinite A
  let q := rangeFactorization (cyclesOf f)
  let := Fintype.ofFinite (range (cyclesOf f))
  rw [← Nat.card_congr (Equiv.sigmaFiberEquiv q),Nat.card_sigma]
  apply Finset.dvd_sum
  rintro ⟨s,⟨x,rfl⟩⟩ _
  exact dvd_of_eq (cyclesOf_card h hk x).symm

end Roots
#print axioms Roots.cyclesOf_card
#print axioms Roots.period_dvd_card
end

/- 28. Class Orbits -/
noncomputable section
namespace Roots
open Set Filter Topology
variable {X Y Z : Type} [BooleanAlgebra X] [BooleanAlgebra Y] [BooleanAlgebra Z]
  [Prob X] [Prob Y] [Prob Z]

open Function
variable {I : Type} [Fintype I] [Nonempty I] {k : ℕ} [NeZero k] {T : I → G X}

omit [Fintype I] [Nonempty I] in
def sameClass (T : I → G X) (i : I) : Set I := {j | Conjugate (T i) (T j)}

omit [Fintype I] [Nonempty I] in
theorem sameClass_eq {i j : I} :
    sameClass T i = sameClass T j ↔ Conjugate (T i) (T j) := by
  constructor
  · intro h
    have hj : j ∈ sameClass T j := Conjugate.refl _
    rw [← h] at hj
    exact hj
  intro h
  ext l
  exact ⟨fun hl => h.symm.trans hl,fun hl => h.trans hl⟩

theorem class_divisibility (he : ∀ i, Ergodic (T i))
    (h : diagonal (fun i => tower k (T i)) ∈ powerSet (I → ZMod k → X) k) (i : I) :
    k ∣ Nat.card (sameClass T i) := by
  obtain ⟨R,hr⟩ := h
  change R^k = diagonal (fun i => tower k (T i)) at hr
  let J := ↥(sameClass T i)
  let a (j : J) := cell (ZMod k → X) j.val
  have hj : Injective a := (cell_inj (ZMod k → X)).comp Subtype.val_injective
  have move (j : J) : ∃ l : J, R (a j) = a l := by
    obtain ⟨q,hq,hc⟩ := component_conjugacy (i := j.val)
      (g := fun j => tower k (T j)) (f := fun j => tower k (T j)) (e := R)
      (tower_ergodic (he j.val) k) (power_commute hr)
    have hq' : Conjugate (T i) (T q) :=
      Conjugate.trans j.property ((tower_conjugacy (he j.val) k).mp hc)
    exact ⟨⟨q,hq'⟩,hq⟩
  choose f hf using move
  have hp (j : J) (n : ℕ) : (R^n) (a j) = a (f^[n] j) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [pow_succ',mul_apply,ih,hf,iterate_succ_apply']
  have hk := NeZero.pos k
  apply period_dvd_card (f := f) _ hk
  intro j
  have per : IsPeriodicPt f k j := by
    apply hj
    rw [← hp,hr]
    exact fixed_cell _ j.val
  obtain ⟨d,hd⟩ := per.minimalPeriod_dvd
  let m := minimalPeriod f j
  have heq : (R^m) (a j) = a j := (hp j m).trans (congrArg a (isPeriodicPt_minimalPeriod f j))
  have he' : (R^m)^d = diagonal (fun i => tower k (T i)) := by
    rw [← pow_mul,show m*d = k from hd.symm,hr]
  have hu : tower k (T j.val) ∈ powerSet (ZMod k → X) d := root_component (i := j.val) (g := fun i => tower k (T i)) heq he'
  have hdiv : d ∣ k := ⟨m,hd.trans (Nat.mul_comm _ _)⟩
  have hone := (tower_root_coprime (he j.val) hu).eq_one_of_dvd hdiv
  rw [hone,mul_one] at hd
  exact hd.symm

end Roots
#print axioms Roots.sameClass_eq
#print axioms Roots.class_divisibility
end

/- 29. Class Packing -/
noncomputable section
namespace Roots
open Set Filter Topology
variable {X Y Z : Type} [BooleanAlgebra X] [BooleanAlgebra Y] [BooleanAlgebra Z]
  [Prob X] [Prob Y] [Prob Z]

variable {I A : Type} {k : ℕ} [NeZero k]

theorem fiber_blocks [Finite I] (q : I → A)
    (h : ∀ i, k ∣ Nat.card {j // q j = q i}) :
    ∃ (B : Type) (e : B × ZMod k ≃ I), ∀ b r s, q (e (b,r)) = q (e (b,s)) := by
  classical
  let Q := rangeFactorization q
  let n := fun j : range q => Nat.card {x // Q x = j} / k
  have hm (j : range q) : k ∣ Nat.card {x // Q x = j} := by
    obtain ⟨a,i,rfl⟩ := j
    let e : {x // Q x = (⟨q i,⟨i,rfl⟩⟩ : range q)} ≃ {x // q x = q i} :=
      Equiv.subtypeEquivRight fun _ => Subtype.ext_iff
    rw [Nat.card_congr e]
    exact h i
  have pairs (j : range q) : Nonempty (Fin (n j) × ZMod k ≃ {x // Q x = j}) := by
    let := Fintype.ofFinite I
    refine ⟨Fintype.equivOfCardEq ?_⟩
    rw [Fintype.card_prod,Fintype.card_fin,ZMod.card,Nat.mul_comm]
    unfold n
    rw [Nat.mul_div_cancel' (hm j),Nat.card_eq_fintype_card]
  let e := fun j => Classical.choice (pairs j)
  let a := (Equiv.sigmaProdDistrib (fun j => Fin (n j)) (ZMod k)).trans
    ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv Q))
  refine ⟨Σ j, Fin (n j), a,?_⟩
  rintro ⟨j,i⟩ r s
  exact congrArg Subtype.val ((e j (i,r)).property.trans (e j (i,s)).property.symm)

theorem group_classes [Finite I] (T : I → G X)
    (h : ∀ i, k ∣ Nat.card (sameClass T i)) :
    ∃ (B : Type) (e : B × ZMod k ≃ I),
       ∀ b r s, Conjugate (T (e (b,r))) (T (e (b,s))) := by
  have hq (i : I) : k ∣ Nat.card {j // sameClass T j = sameClass T i} := by
    let e : {j // sameClass T j = sameClass T i} ≃ sameClass T i :=
      Equiv.subtypeEquivRight fun _ => eq_comm.trans sameClass_eq
    rw [Nat.card_congr e]
    exact h i
  obtain ⟨B,e,he⟩ := fiber_blocks (sameClass T) hq
  exact ⟨B,e,fun b r s => sameClass_eq.mp (he b r s)⟩

end Roots
#print axioms Roots.fiber_blocks
#print axioms Roots.group_classes
end

/- 30. Multiplicity -/
noncomputable section
namespace Roots
open Set Filter Topology
variable {X Y Z : Type} [BooleanAlgebra X] [BooleanAlgebra Y] [BooleanAlgebra Z]
  [Prob X] [Prob Y] [Prob Z]

variable {I B J : Type} [Fintype I] [Nonempty I] [Fintype B] [Nonempty B]
    [Fintype J] [Nonempty J] {k : ℕ} [NeZero k]

def ungroup (e : B × J ≃ I) : Iso (B → J → X) (I → X) where
  equiv :=
    { toFun := fun a i => a (e.symm i).1 (e.symm i).2
      invFun := fun b j r => b (e (j,r))
      left_inv := by
        intro a
        funext j r
        simp
      right_inv := by
        intro b
        funext i
        simp
      map_rel_iff' := by
        intro a b
        change (∀ i, a (e.symm i).1 (e.symm i).2 ≤ b (e.symm i).1 (e.symm i).2) ↔
          (∀ j r, a j r ≤ b j r)
        exact ⟨fun h j r => by simpa using h (e (j,r)), fun h i => h _ _⟩ }
  measure a := by
    change mass (fun i => a (e.symm i).1 (e.symm i).2) = mass a
    rw [mass_columns,mass_columns,← Fintype.card_congr e,Fintype.card_prod,Nat.cast_mul]
    rw [show (∑ i : I, mass (a (e.symm i).1 (e.symm i).2)) =
             ∑ p : B × J, mass (a p.1 p.2) from e.symm.sum_comp (fun p => mass (a p.1 p.2))]
    rw [Fintype.sum_prod_type]
    simp only [mass_columns,div_eq_mul_inv,← Finset.sum_mul,mul_inv_rev,mul_assoc]

theorem blocks_to_root (e : B × ZMod k ≃ I) (A : I → G X)
    (hr : ∀ b, diagonal (fun r => A (e (b,r))) ∈ powerSet (ZMod k → X) k) :
    diagonal A ∈ powerSet (I → X) k := by
  unfold powerSet at hr
  choose R hR using hr
  let E : Iso (B → ZMod k → X) (I → X) := ungroup e
  refine ⟨E.carry (diagonal R),?_⟩
  change E.carry (diagonal R) ^ k = diagonal A
  rw [← Iso.carry_pow,diagonal_pow]
  apply Iso.ext
  intro x
  obtain ⟨u,rfl⟩ := E.surjective x
  rw [Iso.carry_apply,Iso.symm_apply_apply]
  funext i
  change diagonal (fun b => R b ^ k) u (e.symm i).1 (e.symm i).2 =
    A i (u (e.symm i).1 (e.symm i).2)
  dsimp only at hR
  rw [diagonal_apply,hR,diagonal_apply,Prod.mk.eta,e.apply_symm_apply]

theorem classes_sufficient (T : I → G X) (h : ∀ i, k ∣ Nat.card (sameClass T i)) :
    diagonal (fun i => tower k (T i)) ∈ powerSet (I → ZMod k → X) k := by
  obtain ⟨C,e,he⟩ := group_classes T h
  have : Nonempty C := ⟨(e.symm (Classical.arbitrary I)).1⟩
  have : Finite C := Finite.of_injective (fun c => e (c,0)) (fun _ _ h' =>
    congrArg Prod.fst (e.injective h'))
  let := Fintype.ofFinite C
  apply blocks_to_root e
  intro b
  apply copies_root _ (tower k (T (e (b,0))))
  intro r
  obtain ⟨g,hg⟩ := he b 0 r
  exact ⟨diagonal (fun _ => g),lift_conjugacy g hg⟩

/-- Proposition 3 for an arbitrary nonempty finite family of equal components. -/
theorem multiplicity_criterion {T : I → G X} (hT : ∀ i, Ergodic (T i)) :
    diagonal (fun i => tower k (T i)) ∈ powerSet (I → ZMod k → X) k ↔
      ∀ i, k ∣ Nat.card (sameClass T i) :=
  ⟨class_divisibility hT,classes_sufficient T⟩

end Roots
#print axioms Roots.blocks_to_root
#print axioms Roots.classes_sufficient
#print axioms Roots.multiplicity_criterion
end

/- 31. Theorems -/
noncomputable section
namespace Roots
open Set Filter Topology
variable {X Y Z : Type} [BooleanAlgebra X] [BooleanAlgebra Y] [BooleanAlgebra Z]
  [Prob X] [Prob Y] [Prob Z]

/-- Theorem 1 in the probability-algebra model. All exponents at least two
are covered in a single theorem. The final comeagreness clause is the
separate application of King's generic-roots theorem. -/
theorem theoremOne [Standard X] (h : FRW X) (k : ℕ) (hk : 2 ≤ k) :
    CompleteAnalytic (powerSet X k) ∧ ¬ BorelSet (powerSet X k) ∧
    (∃ f : Inputs X → G X, Continuous f ∧ (∀ p, EqualComponents (f p) k) ∧
        ∀ p, relation p ↔ f p ∈ powerSet X k) ∧
    (King X → powerSet X 2 ∈ residual (G X)) := by
  have : NeZero k := ⟨by omega⟩
  exact ⟨(power_complete h hk).1,(power_complete h hk).2,global_reduction X hk,
    fun H => (squares h H).2⟩

/-- Theorem 4. Relative complexity is taken in the actual open subspace. -/
theorem theoremFour [Standard X] (h : FRW X) (k : ℕ) (hk : 2 ≤ k)
    {V : Set (G X)} (hv : IsOpen V) (hn : V.Nonempty) :
    CompleteAnalytic {x : V | x.val ∈ powerSet X k} ∧
    ¬ BorelSet {x : V | x.val ∈ powerSet X k} ∧
    ∃ f : Inputs X → V, Continuous f ∧ ∀ p, relation p ↔ (f p).val ∈ powerSet X k := by
  have : NeZero k := ⟨by omega⟩
  exact ⟨(relative_power_complete h hk hv hn).1,(relative_power_complete h hk hv hn).2,
    local_reduction hk hv hn⟩

end Roots
#print axioms Roots.theoremOne
#print axioms Roots.theoremFour
end

/- 32. Tree Coding -/
noncomputable section
namespace Roots
open Set Filter Topology
variable {X Y Z : Type} [BooleanAlgebra X] [BooleanAlgebra Y] [BooleanAlgebra Z]
  [Prob X] [Prob Y] [Prob Z]

open MeasureTheory

/-- Finite strings, indexed by their length. -/
abbrev Node := Σ n : ℕ, Fin n → ℕ

def stem (x : Baire) (n : ℕ) : Node := ⟨n,fun i => x i⟩

/-- The domain Trees of Foreman, Rudolph and Weiss, Section 2.1.
Membership of each node is a discrete coordinate. -/
def TreeLaw (t : Node → Bool) : Prop :=
  (∀ x : Baire, ∀ n m : ℕ, m ≤ n → t (stem x n) = true → t (stem x m) = true) ∧
    ∀ n : ℕ, ∃ x : Baire, t (stem x n) = true

abbrev Trees := {t : Node → Bool // TreeLaw t}

def HasBranch (t : Trees) : Prop := ∃ y : Baire, ∀ n : ℕ, t.val (stem y n) = true

/-- The first alternative adds arbitrarily long finite nodes, but it cannot
account for membership past the first entry of any one branch. -/
def Accept (C : Set (Baire × Baire)) (x : Baire) (s : Node) : Prop :=
  (∀ i : Fin s.1, i.val = 0 → s.1 ≤ s.2 i) ∨
  ∃ z ∈ C, ∀ i : Fin s.1, x i = z.1 i ∧ s.2 i = z.2 i

open Classical in
def treeBits (C : Set (Baire × Baire)) (x : Baire) (s : Node) := decide (Accept C x s)

theorem bits_iff {C : Set (Baire × Baire)} {x : Baire} {s : Node} :
    treeBits C x s = true ↔ Accept C x s := by
  classical
  unfold treeBits
  exact decide_eq_true_iff

def treeMap (C : Set (Baire × Baire)) (x : Baire) : Trees := by
  refine ⟨treeBits C x,?_,?_⟩
  · intro y n m hmn h
    apply bits_iff.mpr
    rcases bits_iff.mp h with h₁|⟨z,hz,he⟩
    · exact Or.inl fun i hi => hmn.trans (h₁ (Fin.castLE hmn i) hi)
    exact Or.inr ⟨z,hz,fun i => he (Fin.castLE hmn i)⟩
  intro n
  exact ⟨fun _ => n,bits_iff.mpr (Or.inl fun _ _ => le_rfl)⟩

theorem treeMap_continuous (C : Set (Baire × Baire)) : Continuous (treeMap C) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro s
  apply continuous_iff_continuousAt.mpr
  intro x
  have hx (i : Fin s.1) : ∀ᶠ y in 𝓝 x, y i = x i := by
    have h : Tendsto (fun y : Baire => y i) (𝓝 x) (𝓝 (x i)) :=
      (continuous_apply i.val).tendsto x
    rwa [nhds_discrete ℕ,tendsto_pure] at h
  apply EventuallyEq.tendsto
  filter_upwards [eventually_all.mpr hx] with y hy
  apply Bool.eq_iff_iff.mpr
  rw [bits_iff,bits_iff]
  unfold Accept
  simp only [hy]

theorem treeMap_branch {C : Set (Baire × Baire)} (hc : IsClosed C) (x : Baire) :
    (∃ y : Baire, (x,y) ∈ C) ↔ HasBranch (treeMap C x) := by
  constructor
  · rintro ⟨y,hy⟩
    exact ⟨y,fun _ => bits_iff.mpr (Or.inr ⟨(x,y),hy,fun _ => ⟨rfl,rfl⟩⟩)⟩
  rintro ⟨y,hy⟩
  have h (n : ℕ) : ∃ z ∈ C, ∀ i : Fin (n+1), x i = z.1 i ∧ y i = z.2 i := by
    rcases bits_iff.mp (hy (n + y 0 + 1)) with h₀|⟨z,hz,he⟩
    · have h' : n + y 0 + 1 ≤ y 0 := h₀ ⟨0,by simp [stem]⟩ rfl
      omega
    exact ⟨z,hz,fun i => he (Fin.castLE (show n+1 ≤ n + y 0 + 1 from by omega) i)⟩
  choose z hz he using h
  have h₁ : Tendsto (fun n => (z n).1) atTop (𝓝 x) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply EventuallyEq.tendsto
    filter_upwards [eventually_ge_atTop i] with n hn using (he n ⟨i,by omega⟩).1.symm
  have h₂ : Tendsto (fun n => (z n).2) atTop (𝓝 y) := by
    apply tendsto_pi_nhds.mpr
    intro i
    apply EventuallyEq.tendsto
    filter_upwards [eventually_ge_atTop i] with n hn using (he n ⟨i,by omega⟩).2.symm
  exact ⟨y,hc.mem_of_tendsto (h₁.prodMk_nhds h₂) (Eventually.of_forall hz)⟩

theorem tree_hard : AnalyticHard {t : Trees | HasBranch t} := by
  intro D ha
  obtain ⟨C,hc,hproj⟩ := closed_projection ha
  exact ⟨treeMap C,treeMap_continuous C,fun x => (hproj x).trans (treeMap_branch hc x)⟩

end Roots
#print axioms Roots.treeMap_continuous
#print axioms Roots.treeMap_branch
#print axioms Roots.tree_hard
end

/- 33. Reference Input -/
noncomputable section
namespace Roots
open Set Filter Topology
variable {X Y Z : Type} [BooleanAlgebra X] [BooleanAlgebra Y] [BooleanAlgebra Z]
  [Prob X] [Prob Y] [Prob Z]

/-- Part A of the unit-interval restatement immediately after Corollary 9
of Foreman, Rudolph and Weiss, expressed in a probability algebra.
We require only the continuous map and the reduction, not its injectivity. -/
def FRWTrees (X : Type) [BooleanAlgebra X] [Prob X] : Prop :=
  ∃ f : Trees → E X, Continuous f ∧
    ∀ t, HasBranch t ↔ Conjugate (f t).val (f t).val⁻¹

theorem Ergodic.inv {T : G X} (h : Ergodic T) : Ergodic T⁻¹ := by
  intro x hx
  apply h
  rw [← hx,apply_inv_apply,hx]

def inversePair (p : E X) : Inputs X := (p,⟨p.val⁻¹,p.property.inv⟩)

theorem inversePair_continuous : Continuous (inversePair (X := X)) :=
  continuous_id.prodMk ((continuous_inv.comp continuous_subtypeVal).subtype_mk _)

theorem FRWTrees.pairs (h : FRWTrees X) : FRW X := by
  obtain ⟨f,hf,he⟩ := h
  exact tree_hard.reduce (inversePair_continuous.comp hf) he

theorem carry_ergodic (e : Iso X Y) {g : G X} (hg : Ergodic g) :
    Ergodic (e.carry g) := hg.transfer e (by intro x; simp)

theorem carry_conjugate (e : Iso X Y) {g h : G X} (hc : Conjugate g h) :
    Conjugate (e.carry g) (e.carry h) := by
  obtain ⟨u,hu⟩ := hc
  refine ⟨e.carry u,fun y => ?_⟩
  simp [hu]

theorem carry_conjugate_iff (e : Iso X Y) (g h : G X) :
    Conjugate (e.carry g) (e.carry h) ↔ Conjugate g h := by
  refine ⟨fun hc => ?_,carry_conjugate e⟩
  simpa using carry_conjugate e.symm hc

theorem FRWTrees.transport (h : FRWTrees X) (e : Iso X Y) : FRWTrees Y := by
  obtain ⟨f,hf,he⟩ := h
  refine ⟨fun t => ⟨e.carry (f t).val,carry_ergodic e (f t).property⟩,
      ((carry_continuous e).comp (continuous_subtypeVal.comp hf)).subtype_mk _,?_⟩
  exact fun t => (he t).trans (carry_conjugate_iff e _ _).symm

/-- A single standard source model of the reference theorem suffices
for both reductions in every standard atomless probability algebra. -/
theorem FRWTrees.standard [Standard X] [Standard Y] (h : FRWTrees X) : FRW Y :=
  (h.transport (Classical.choice (standard_iso X Y))).pairs

theorem global_from_trees [Standard X] [Standard Y] (h : FRWTrees X)
    (k : ℕ) (hk : 2 ≤ k) :
    CompleteAnalytic (powerSet Y k) ∧ ¬ BorelSet (powerSet Y k) ∧
    (∃ f : Inputs Y → G Y, Continuous f ∧ (∀ p, EqualComponents (f p) k) ∧
        ∀ p, relation p ↔ f p ∈ powerSet Y k) ∧
    (King Y → powerSet Y 2 ∈ residual (G Y)) :=
  theoremOne h.standard k hk

theorem local_from_trees [Standard X] [Standard Y] (h : FRWTrees X)
    (k : ℕ) (hk : 2 ≤ k) {V : Set (G Y)} (hv : IsOpen V) (hn : V.Nonempty) :
    CompleteAnalytic {x : V | x.val ∈ powerSet Y k} ∧
    ¬ BorelSet {x : V | x.val ∈ powerSet Y k} ∧
    ∃ f : Inputs Y → V, Continuous f ∧ ∀ p, relation p ↔ (f p).val ∈ powerSet Y k :=
  theoremFour h.standard k hk hv hn

end Roots
#print axioms Roots.FRWTrees.pairs
#print axioms Roots.FRWTrees.standard
#print axioms Roots.global_from_trees
#print axioms Roots.local_from_trees
end

/- 34. Spatial Models -/
noncomputable section
namespace Roots
open Set Filter Topology
variable {X Y Z : Type} [BooleanAlgebra X] [BooleanAlgebra Y] [BooleanAlgebra Z]
  [Prob X] [Prob Y] [Prob Z]

open MeasureTheory
variable {H : Type} [Group H] [TopologicalSpace H]

theorem CompleteAnalytic.transport {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    {s : Set A} {t : Set B} (hs : CompleteAnalytic s) (e : A ≃ₜ B)
    (he : ∀ x, x ∈ s ↔ e x ∈ t) : CompleteAnalytic t := by
  have ht : e '' s = t := by
    ext y
    obtain ⟨x,rfl⟩ := e.surjective y
    rw [e.injective.mem_set_image,he]
  exact ⟨ht ▸ hs.1.image_of_continuous e.continuous,hs.2.reduce e.continuous he⟩

theorem powers_transport (e : G X ≃ₜ* H) (k : ℕ) (x : G X) :
    x ∈ powerSet X k ↔ e x ∈ range (fun a : H => a ^ k) := by
  constructor
  · rintro ⟨a,rfl⟩
    exact ⟨e a,(map_pow e a k).symm⟩
  rintro ⟨b,hb⟩
  obtain ⟨a,rfl⟩ := e.surjective b
  exact ⟨a,e.injective ((map_pow e a k).trans hb)⟩

/-- Transfer to any spatial model through the standard identification of
the automorphism groups as topological groups. The identification is an
explicit input, so the realization theorem is not charged to the proof. -/
theorem spatial_powers [Standard X] (h : FRWTrees X) (e : G X ≃ₜ* H)
    (k : ℕ) (hk : 2 ≤ k) :
    CompleteAnalytic (range (fun a : H => a ^ k)) ∧
    ¬ BorelSet (range (fun a : H => a ^ k)) := by
  have ht := (power_complete h.pairs hk).1.transport e.toHomeomorph (powers_transport e k)
  exact ⟨ht,ht.2.not_borel⟩

theorem spatial_relative_powers [Standard X] (h : FRWTrees X) (e : G X ≃ₜ* H)
    (k : ℕ) (hk : 2 ≤ k) {V : Set H} (hv : IsOpen V) (hn : V.Nonempty) :
    CompleteAnalytic {z : V | z.val ∈ range (fun a : H => a ^ k)} ∧
    ¬ BorelSet {z : V | z.val ∈ range (fun a : H => a ^ k)} := by
  let U := e ⁻¹' V
  have hu : IsOpen U := hv.preimage e.continuous
  have hn' : U.Nonempty := by
    obtain ⟨y,hy⟩ := hn
    obtain ⟨x,rfl⟩ := e.surjective y
    exact ⟨x,hy⟩
  let u : U ≃ₜ V := e.toHomeomorph.subtype fun _ => Iff.rfl
  have ht : CompleteAnalytic {z : V | z.val ∈ range (fun a : H => a ^ k)} :=
    (relative_power_complete h.pairs hk hu hn').1.transport u
      (fun z => powers_transport e k z.val)
  exact ⟨ht,ht.2.not_borel⟩

end Roots
#print axioms Roots.spatial_powers
#print axioms Roots.spatial_relative_powers
end
