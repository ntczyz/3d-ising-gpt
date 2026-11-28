import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Logic.Relation
namespace WallGas130
open scoped BigOperators
noncomputable section
variable {B : Type} [DecidableEq B]
structure Grid (B : Type) [DecidableEq B] where
  faces : Finset (Finset B)

namespace Grid
variable (G : Grid B)
def Touch (x y : B) : Prop := x=y ∨ ∃ f∈G.faces, x∈f ∧ y∈f
def Reach (d : Finset B) (x y : B) :=
  Relation.ReflTransGen (fun a b => a∈d ∧ b∈d ∧ G.Touch a b) x y
def Closed (d : Finset B) := ∀ f∈G.faces, Even (f∩d).card
def Sep (p r : Finset B) := ∀ x∈p,∀ y∈r,¬G.Touch x y
def Connected (a : B) (p : Finset B) := a∈p ∧ ∀ x∈p,G.Reach p a x

def component (d : Finset B) (a : B) : Finset B := by classical exact d.filter (G.Reach d a)
def far (u p : Finset B) : Finset B := by classical exact u.filter (fun y => ∀ x∈p,¬G.Touch x y)
@[simp] theorem in_comp {d : Finset B} {a x : B} :
    x∈G.component d a ↔ x∈d ∧ G.Reach d a x := by classical simp [component]
@[simp] theorem in_far {u p : Finset B} {y : B} :
    y∈G.far u p ↔ y∈u ∧ ∀ x∈p,¬G.Touch x y := by classical simp [far]

theorem separate {p r : Finset B} (h : G.Sep p r) : Disjoint p r := by
  apply Finset.disjoint_left.mpr
  exact fun x hp hr => h x hp x hr (Or.inl rfl)

theorem closed_union {p r : Finset B} (h : G.Sep p r) :
    G.Closed (p∪r) ↔ G.Closed p ∧ G.Closed r := by
  have alt (f : Finset B) (hf : f∈G.faces) : f∩p=∅ ∨ f∩r=∅ := by
    by_contra! bad
    obtain ⟨x,hx⟩ := Finset.nonempty_iff_ne_empty.mpr bad.1
    obtain ⟨y,hy⟩ := Finset.nonempty_iff_ne_empty.mpr bad.2
    rw [Finset.mem_inter] at hx hy
    exact h x hx.2 y hy.2 (Or.inr ⟨f,hf,hx.1,hy.1⟩)
  have loc (f : Finset B) (hf : f∈G.faces) :
      Even (f∩(p∪r)).card ↔ Even (f∩p).card ∧ Even (f∩r).card := by
    rcases alt f hf with hp|hr
    · simp [Finset.inter_union_distrib_left,hp]
    · simp [Finset.inter_union_distrib_left,hr]
  constructor
  · intro c; exact ⟨fun f hf => ((loc f hf).mp (c f hf)).1,fun f hf => ((loc f hf).mp (c f hf)).2⟩
  · intro ⟨hp,hr⟩ f hf
    exact (loc f hf).mpr ⟨hp f hf,hr f hf⟩

theorem grow_path {p d : Finset B} {a v : B} (sub : p⊆d) (path : G.Reach p a v) : G.Reach d a v := by
  induction path with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ e ih => exact Relation.ReflTransGen.tail ih ⟨sub e.1,sub e.2.1,e.2.2⟩

theorem comp_connected (d : Finset B) (a : B) (ha : a∈d) : G.Connected a (G.component d a) := by
  refine ⟨(G.in_comp).mpr ⟨ha,.refl⟩,?_⟩
  intro x hx
  have path := ((G.in_comp).mp hx).2
  induction path with
  | refl => exact Relation.ReflTransGen.refl
  | @tail u v prev e ih =>
    have hu : u∈G.component d a := (G.in_comp).mpr ⟨e.1,prev⟩
    exact Relation.ReflTransGen.tail (ih hu) ⟨hu,hx,e.2.2⟩

theorem comp_sep (d : Finset B) (a : B) :
    G.Sep (G.component d a) (d \ G.component d a) := by
  intro x hx y hy h
  obtain ⟨yd,yn⟩ := Finset.mem_sdiff.mp hy
  obtain ⟨xd,xr⟩ := (G.in_comp).mp hx
  exact yn ((G.in_comp).mpr ⟨yd,Relation.ReflTransGen.tail xr ⟨xd,yd,h⟩⟩)

theorem comp_split (d : Finset B) (a : B) :
    G.component d a ∪ (d \ G.component d a) = d := by
  ext x
  simp only [Finset.mem_union,Finset.mem_sdiff,G.in_comp]
  tauto

theorem recover_comp {p r : Finset B} {a : B} (co : G.Connected a p) (sep : G.Sep p r) :
    G.component (p∪r) a=p := by
  ext x
  constructor
  · intro hx
    have path := ((G.in_comp).mp hx).2
    clear hx
    induction path with
    | refl => exact co.1
    | tail _ e ih => exact (Finset.mem_union.mp e.2.1).resolve_right (fun hr => sep _ ih _ hr e.2.2)
  · intro hp
    exact (G.in_comp).mpr ⟨Finset.mem_union_left _ hp,G.grow_path (Finset.subset_union_left _ _) (co.2 x hp)⟩

def Config (u : Finset B) := {d : Finset B // d⊆u ∧ G.Closed d}
def Rooted (u : Finset B) (a : B) := {p : G.Config u // G.Connected a p.val}
def Branch (u : Finset B) (a : B) :=
  G.Config (u.erase a) ⊕ (Σ p : G.Rooted u a, G.Config (G.far u p.val.val))

theorem far_sep {p r u : Finset B} (sub : r⊆G.far u p) : G.Sep p r :=
  fun x hx _y hy => ((G.in_far).mp (sub hy)).2 x hx

def assemble {u : Finset B} {a : B} : G.Branch u a → G.Config u
  | .inl d => ⟨d.val,fun _x hx => (Finset.mem_erase.mp (d.property.1 hx)).2,d.property.2⟩
  | .inr ⟨p,r⟩ => ⟨p.val.val∪r.val,Finset.union_subset p.val.property.1
      (fun _y hy => ((G.in_far).mp (r.property.1 hy)).1),
      (G.closed_union (G.far_sep r.property.1)).2 ⟨p.val.property.2,r.property.2⟩⟩

theorem unique_split {u : Finset B} {a : B} : Function.Injective (G.assemble (u:=u) (a:=a)) := by
  intro x y heq
  have sets := congrArg Subtype.val heq
  cases x with
  | inl d =>
    cases y with
    | inl e => exact congrArg Sum.inl (Subtype.ext sets)
    | inr y =>
      obtain ⟨p,r⟩ := y
      change d.val=p.val.val∪r.val at sets
      have mem : a∈d.val := sets ▸ Finset.mem_union_left _ p.property.1
      exact False.elim ((Finset.mem_erase.mp (d.property.1 mem)).1 rfl)
  | inr x =>
    obtain ⟨p,r⟩ := x
    cases y with
    | inl d =>
      change p.val.val∪r.val=d.val at sets
      have mem : a∈d.val := sets ▸ Finset.mem_union_left _ p.property.1
      exact False.elim ((Finset.mem_erase.mp (d.property.1 mem)).1 rfl)
    | inr y =>
      obtain ⟨q,s⟩ := y
      change p.val.val∪r.val=q.val.val∪s.val at sets
      have pair := congrArg (fun d => G.component d a) sets
      change G.component (p.val.val∪r.val) a=G.component (q.val.val∪s.val) a at pair
      rw [G.recover_comp p.property (G.far_sep r.property.1),
          G.recover_comp q.property (G.far_sep s.property.1)] at pair
      have eqp : p=q := Subtype.ext (Subtype.ext pair)
      subst q
      have hd := Finset.disjoint_left.mp (G.separate (G.far_sep r.property.1))
      have he := Finset.disjoint_left.mp (G.separate (G.far_sep s.property.1))
      have eqr : r=s := by
        apply Subtype.ext
        ext x
        have same := Finset.ext_iff.mp sets x
        simp only [Finset.mem_union] at same
        by_cases hx : x∈p.val.val
        · exact iff_of_false (hd hx) (he hx)
        · simpa [hx] using same
      subst s
      rfl

theorem exh_split {u : Finset B} {a : B} : Function.Surjective (G.assemble (u:=u) (a:=a)) := by
  intro d
  classical
  by_cases hit : a∈d.val
  · let p := G.component d.val a
    let r := d.val \ p
    have both : p∪r=d.val := G.comp_split d.val a
    have sep : G.Sep p r := G.comp_sep d.val a
    have closed := (G.closed_union sep).1 (both.symm ▸ d.property.2)
    have sub : p⊆u := fun i hi => d.property.1 ((G.in_comp).mp hi).1
    have far : r⊆G.far u p :=
      fun y hy => (G.in_far).mpr ⟨d.property.1 (Finset.mem_sdiff.mp hy).1,fun x hx => sep x hx y hy⟩
    exact ⟨.inr ⟨⟨⟨p,sub,closed.1⟩,G.comp_connected d.val a hit⟩,⟨r,far,closed.2⟩⟩,Subtype.ext both⟩
  · refine ⟨.inl ⟨d.val,?_,d.property.2⟩,rfl⟩
    exact fun x hx => Finset.mem_erase.mpr ⟨fun eqn => hit (eqn ▸ hx),d.property.1 hx⟩

def peel (u : Finset B) (a : B) : G.Branch u a ≃ G.Config u :=
  Equiv.ofBijective G.assemble ⟨G.unique_split,G.exh_split⟩


noncomputable instance cfgFintype (u : Finset B) : Fintype (G.Config u) := by
  classical
  have inject : Function.Injective (fun c : G.Config u =>
      (⟨c.val,Finset.mem_powerset.mpr c.property.1⟩ : ↥u.powerset)) :=
    fun _ _ h => Subtype.ext (congrArg (fun t : ↥u.powerset => t.val) h)
  letI := Finite.of_injective _ inject
  exact Fintype.ofFinite _
noncomputable instance rootFintype (u : Finset B) (a : B) : Fintype (G.Rooted u a) := by
  classical unfold Rooted; exact Fintype.ofFinite _
variable {R : Type} [CommSemiring R]

def Z (w : B → R) (u : Finset B) := ∑ d : G.Config u, ∏ x ∈ d.val, w x

theorem recurrence (w : B → R) (u : Finset B) (a : B) :
    G.Z w u = G.Z w (u.erase a) +
      ∑ p : G.Rooted u a, (∏ x ∈ p.val.val,w x)*G.Z w (G.far u p.val.val) := by
  classical
  letI : Fintype (G.Branch u a) := by unfold Branch; infer_instance
  unfold Z
  calc
    _ = ∑ x : G.Branch u a, ∏ i ∈ (G.assemble x).val, w i := by
      symm
      exact Fintype.sum_equiv (G.peel u a) _ _ (fun _ => rfl)
    _ = _ := by
      unfold Branch
      rw [Fintype.sum_sum_type]
      congr 1
      rw [show (Finset.univ : Finset (Σ p : G.Rooted u a, G.Config (G.far u p.val.val))) = Finset.univ.sigma (fun _ => Finset.univ) from rfl,Finset.sum_sigma]
      apply Finset.sum_congr rfl
      intro p _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro r _
      exact Finset.prod_union (G.separate (G.far_sep r.property.1))

end Grid
end
end WallGas130







