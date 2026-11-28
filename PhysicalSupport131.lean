import CubicSupport131
import CofinalBox130
import Pressure131

namespace PhysicalSupport131
open Sparse57 (Point)
open Incident102 (Edge tip)
open CubicSupport131 RectGas130 RectMono130
open scoped BigOperators
noncomputable section

def region (X Y Z : Nat) : Finset Point := (Finset.Ioo 0 (X:ℤ)) ×ˢ
  ((Finset.Ioo 0 (Y:ℤ)) ×ˢ (Finset.Ioo 0 (Z:ℤ)))
theorem region_spec (X Y Z : Nat) (i j k : ℤ) :
    (i,j,k)∈region X Y Z ↔ (0<i ∧ i<X) ∧ (0<j ∧ j<Y) ∧ (0<k ∧ k<Z) := by
  simp [region]
def xyz (p : C) : Point := ((p.1:ℤ),(p.2.1:ℤ),(p.2.2:ℤ))
def coord {X Y Z : Nat} (v : vertices X Y Z) : Point := xyz (v.1.val,v.2.1.val,v.2.2.val)
theorem coord_point {X Y Z : Nat} {p : C} (hp : InBox X Y Z p) :
    coord (point X Y Z p)=xyz p := by
  rcases p with ⟨i,j,k⟩
  rcases hp with ⟨hi,hj,hk⟩
  simp [coord,point,xyz,hi,hj,hk]

abbrev Sub (X Y Z : Nat) := {s : Finset Point // s∈(region X Y Z).powerset}
abbrev Shell (X Y Z : Nat) := {s : vertices X Y Z → Bool // AllShell false s}
def fill {X Y Z : Nat} (s : Sub X Y Z) (v : vertices X Y Z) : Bool := decide (coord v ∈ s.val)
theorem read_fill {X Y Z : Nat} (s : Sub X Y Z) {p : C} (hp : InBox X Y Z p) :
    spinAt (extend (fill s)) p=decide (xyz p∈s.val) := by
  rw [spinAt,at_point (fill s) _ hp]
  simp only [fill,coord_point hp]
theorem fill_pinned {X Y Z : Nat} (s : Sub X Y Z) : AllShell false (fill s) := by
  intro i j k hi hj hk rim
  change spinAt (extend (fill s)) (i,j,k)=false
  rw [read_fill s (p:=(i,j,k)) ⟨hi,hj,hk⟩,decide_eq_false_iff_not]
  intro mem
  have h := (region_spec X Y Z _ _ _).mp (Finset.mem_powerset.mp s.property mem)
  dsimp only at h
  rcases rim with h'|h'|h'|h'|h'|h' <;> omega

def select {X Y Z : Nat} (s : Shell X Y Z) : Sub X Y Z :=
  ⟨(region X Y Z).filter (fun p => extend s.val p.1.toNat p.2.1.toNat p.2.2.toNat=true),
   Finset.mem_powerset.mpr (Finset.filter_subset _ _)⟩
theorem select_valid {X Y Z : Nat} (s : Shell X Y Z) {p : C} (hp : InBox X Y Z p) :
    xyz p∈(select s).val ↔ spinAt (extend s.val) p=true := by
  rcases p with ⟨i,j,k⟩
  rcases hp with ⟨hi,hj,hk⟩
  dsimp only at hi hj hk
  simp only [select,Finset.mem_filter,xyz,Int.toNat_natCast,spinAt]
  constructor
  · exact And.right
  · intro h
    refine ⟨(region_spec _ _ _ _ _ _).2 ?_,h⟩
    by_contra h'
    have rim : i=0 ∨ i=X ∨ j=0 ∨ j=Y ∨ k=0 ∨ k=Z := by omega
    have bad := s.property i j k hi hj hk rim
    rw [bad] at h
    cases h

def states (X Y Z : Nat) : Sub X Y Z ≃ Shell X Y Z where
  toFun s := ⟨fill s,fill_pinned s⟩
  invFun := select
  left_inv s := by
    apply Subtype.ext
    ext p
    obtain ⟨i,j,k⟩ := p
    by_cases h : (i,j,k)∈region X Y Z
    · obtain ⟨⟨il,iu⟩,⟨jl,ju⟩,kl,ku⟩ := (region_spec _ _ _ _ _ _).mp h
      have ok : InBox X Y Z (i.toNat,j.toNat,k.toNat) := by
        unfold InBox; simp; omega
      have e := read_fill s ok
      change extend (fill s) i.toNat j.toNat k.toNat=_ at e
      simp [select,h,e,xyz,Int.toNat_of_nonneg (Int.le_of_lt il),
        Int.toNat_of_nonneg (Int.le_of_lt jl),Int.toNat_of_nonneg (Int.le_of_lt kl)]
    · have no : (i,j,k)∉s.val := fun m => h (Finset.mem_powerset.mp s.property m)
      simp [select,h,no]
  right_inv s := by
    apply Subtype.ext
    funext v
    let p : C := (v.1.val,v.2.1.val,v.2.2.val)
    have hp : InBox X Y Z p := ⟨Nat.le_of_lt_succ v.1.isLt,Nat.le_of_lt_succ v.2.1.isLt,Nat.le_of_lt_succ v.2.2.isLt⟩
    have eqn : point X Y Z p=v := by
      rcases v with ⟨i,j,k⟩
      simp [point,p,Nat.le_of_lt_succ i.isLt,Nat.le_of_lt_succ j.isLt,Nat.le_of_lt_succ k.isLt]
    have read := select_valid s hp
    change decide (xyz p∈(select s).val)=s.val v
    rw [spinAt,at_point s.val _ hp,eqn] at read
    cases h : s.val v <;> simp_all

abbrev embed := CofinalBox130.emap 0
theorem edge_src (e : Bond) : (embed e).1=xyz (lower e) := by
  simp [embed,CofinalBox130.emap,CofinalBox130.bedge,CofinalBox130.project,xyz]
theorem edge_dst (e : Bond) : tip (embed e)=xyz (upper e) := by
  change tip (CofinalBox130.bedge 0 e)=_
  rw [CofinalBox130.pro_tip]
  simp [CofinalBox130.project,xyz]

theorem occupied_iff {X Y Z : Nat} (s : Sub X Y Z) (e : Bond) (he : e∈sites X Y Z) :
    e∈occupied X Y Z (extend (fill s)) ↔ embed e∈boundary s.val := by
  have hx (p q : Point) : xor (decide (p∈s.val)) (decide (q∈s.val))=true ↔ ¬(p∈s.val ↔ q∈s.val) := by
    by_cases a : p∈s.val <;> by_cases b : q∈s.val <;> simp [a,b]
  simp only [occupied,Finset.mem_filter,he,true_and,read_eq,read_fill _ (valid he).1,read_fill _ (valid he).2,
    mem_boundary,edge_src,edge_dst]
  exact hx _ _

theorem preimage_bond {X Y Z : Nat} (e : Edge) (h : e.1∈region X Y Z ∨ tip e∈region X Y Z) :
    ∃ a∈sites X Y Z, embed a=e := by
  rcases e with ⟨⟨i,j,k⟩,d⟩
  fin_cases d
  · simp [tip,region_spec] at h
    have hi := Int.toNat_of_nonneg (show 0≤i by omega)
    have hj := Int.toNat_of_nonneg (show 0≤j by omega)
    have hk := Int.toNat_of_nonneg (show 0≤k by omega)
    use Bond.x i.toNat j.toNat k.toNat
    exact ⟨(sites_x _ _ _ _ _ _).2 (by omega),by
      simp [embed,CofinalBox130.emap,CofinalBox130.bedge,CofinalBox130.project,CofinalBox130.direction,
        lower,Int.toNat_of_nonneg (show 0≤i by omega),Int.toNat_of_nonneg (show 0≤j by omega),Int.toNat_of_nonneg (show 0≤k by omega)]⟩
  · simp [tip,region_spec] at h
    have hi := Int.toNat_of_nonneg (show 0≤i by omega)
    have hj := Int.toNat_of_nonneg (show 0≤j by omega)
    have hk := Int.toNat_of_nonneg (show 0≤k by omega)
    use Bond.y i.toNat j.toNat k.toNat
    exact ⟨(sites_y _ _ _ _ _ _).2 (by omega),by
      simp [embed,CofinalBox130.emap,CofinalBox130.bedge,CofinalBox130.project,CofinalBox130.direction,
        lower,Int.toNat_of_nonneg (show 0≤i by omega),Int.toNat_of_nonneg (show 0≤j by omega),Int.toNat_of_nonneg (show 0≤k by omega)]⟩
  · simp [tip,region_spec] at h
    have hi := Int.toNat_of_nonneg (show 0≤i by omega)
    have hj := Int.toNat_of_nonneg (show 0≤j by omega)
    have hk := Int.toNat_of_nonneg (show 0≤k by omega)
    use Bond.z i.toNat j.toNat k.toNat
    exact ⟨(sites_z _ _ _ _ _ _).2 (by omega),by
      simp [embed,CofinalBox130.emap,CofinalBox130.bedge,CofinalBox130.project,CofinalBox130.direction,
        lower,Int.toNat_of_nonneg (show 0≤i by omega),Int.toNat_of_nonneg (show 0≤j by omega),Int.toNat_of_nonneg (show 0≤k by omega)]⟩

theorem actual_boundary {X Y Z : Nat} (s : Sub X Y Z) :
    (occupied X Y Z (extend (fill s))).map embed=boundary s.val := by
  ext e
  rw [Finset.mem_map]
  constructor
  · rintro ⟨b,hb,rfl⟩
    exact (occupied_iff s b (Finset.mem_filter.mp hb).1).1 hb
  · intro he
    have inc := (mem_incident _ _).mp (Finset.mem_filter.mp he).1
    have hsub := Finset.mem_powerset.mp s.property
    obtain ⟨b,hb,rfl⟩ := preimage_bond (X:=X) (Y:=Y) (Z:=Z) e (inc.imp (fun h => hsub h) (fun h => hsub h))
    exact ⟨b,(occupied_iff s b hb).2 he,rfl⟩

theorem physical_Q (X Y Z : Nat) :
    Linked131.Q per (region X Y Z)= Pressure131.Q X Y Z (inside X Y Z) := by
  classical
  change _=(grid X Y Z).Z JetDisk130.weights (inside X Y Z)
  rw [←physical_shell X Y Z false,Linked131.Q,←Finset.sum_coe_sort]
  apply Fintype.sum_equiv (states X Y Z)
  intro s
  simp only [states,JetDisk130.weights,Finset.prod_const,per]
  rw [←actual_boundary s,Finset.card_map]
  rfl

theorem physical_F (X Y Z : Nat) :
    Linked131.F per (region X Y Z)= Pressure131.energy X Y Z (inside X Y Z) := by
  have identity (t : Finset Point) :
      Linked131.energyNum per t=2*Pressure131.E (Linked131.Q per t) := by
    unfold Linked131.Q Linked131.energyNum
    rw [Pressure131.E_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    rw [Pressure131.E_pow]
    simp [map_mul,mul_assoc]
  rw [Linked131.F,identity,physical_Q,Pressure131.energy]

end
end PhysicalSupport131
