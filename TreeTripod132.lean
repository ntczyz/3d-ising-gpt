import TreeGluing132
import TripodFamily131

namespace TreeTripod132
open Sparse57 (Point)
open Incident102 (tip Edge)
open FiberSize131 (axis point face)
open TripodFamily131 (arms)
open TreeGluing132
noncomputable section

def ray (d : Fin 3) (n : Nat) := (Finset.Icc (1:ℤ) n).image (fun j => point d j (0,0))
def first (d : Fin 3) := tip ((0:Point),d)

theorem at_one (d : Fin 3) : point d 1 (0,0)=first d := by fin_cases d <;> rfl
theorem axial {d : Fin 3} {n : Nat} {p : Point} (h : p∈ray d n) :
    1≤axis d p ∧ axis d p≤n ∧ p=point d (axis d p) (0,0) := by
  obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
  rw [FiberSize131.ax]
  exact ⟨(Finset.mem_Icc.mp hi).1,(Finset.mem_Icc.mp hi).2,rfl⟩

theorem member (d : Fin 3) (n : Nat) (p : Point) :
    p∈ray d n ↔ 1≤axis d p ∧ axis d p≤n ∧ p=point d (axis d p) (0,0) := by
  refine ⟨axial,?_⟩
  rintro ⟨lo,hi,eqn⟩
  exact Finset.mem_image.mpr ⟨_,Finset.mem_Icc.mpr ⟨lo,hi⟩,eqn.symm⟩

theorem cut (s : Finset Point) (d : Fin 3) (n : Nat) (flat : ∀ p∈s,axis d p=0) :
    Nonempty (Bond s (ray d n) 0 (first d)) := by
  have zero : axis d 0=0 := by fin_cases d <;> rfl
  have dis : Disjoint s (ray d n) := Finset.disjoint_left.mpr (fun p hp h => by
    have a := (axial h).1; rw [flat p hp] at a; omega)
  refine ⟨⟨dis,fun hr => by have b := (axial hr).1; omega,(0,d),Or.inl ⟨rfl,rfl⟩,?_⟩⟩
  rintro ⟨p,i⟩ bridge
  have step := TripodFamily131.tip_axis d (p,i)
  change axis d (tip (p,i))=axis d p+(if i=d then 1 else 0) at step
  rcases bridge with ⟨hp,hq⟩|⟨hp,hq⟩
  · have data := axial hq
    rw [flat p hp] at step
    by_cases same : i=d
    · subst i
      rw [if_pos rfl,zero_add] at step
      have upper : tip (p,d)=tip ((0:Point),d) := by rw [data.2.2,step,at_one,first]
      have lower := congrArg (fun z => CubicSupport131.back z d) upper
      dsimp only at lower
      rw [CubicSupport131.back_tip,CubicSupport131.back_tip] at lower
      rw [lower]
    · rw [if_neg same] at step
      omega
  · rw [flat _ hq] at step
    have above := (axial hp).1
    change 1≤axis d p at above
    split_ifs at step <;> omega

def stem : Finset Point := {0}
theorem xflat : ∀ p∈stem,axis 0 p=0 := by intro p hp; rw [Finset.mem_singleton.mp hp]; rfl
theorem yflat (a : Nat) : ∀ p∈stem∪ray 0 a,axis 1 p=0 := by
  intro p hp
  rcases Finset.mem_union.mp hp with h|h
  · rw [Finset.mem_singleton.mp h]; rfl
  · exact congrArg (axis 1) (axial h).2.2
theorem zflat (a b : Nat) : ∀ p∈stem∪ray 0 a∪ray 1 b,axis 2 p=0 := by
  intro p hp
  rcases Finset.mem_union.mp hp with h|h
  · rcases Finset.mem_union.mp h with h|h
    · rw [Finset.mem_singleton.mp h]; rfl
    · exact congrArg (axis 2) (axial h).2.2
  · exact congrArg (axis 2) (axial h).2.2

theorem generated (a b c : Nat) : stem∪ray 0 a∪ray 1 b∪ray 2 c=arms a b c := by
  ext ⟨x,y,z⟩
  simp only [Finset.mem_union,stem,Finset.mem_singleton,member,TripodFamily131.mem]
  change ((((x,y,z)=(0,0,0) ∨ 1≤x ∧ x≤a ∧ (x,y,z)=(x,0,0)) ∨
      (1≤y ∧ y≤b ∧ (x,y,z)=(0,y,0))) ∨ 1≤z ∧ z≤c ∧ (x,y,z)=(0,0,z)) ↔ _
  by_cases xm : x=0 <;> by_cases ym : y=0 <;> by_cases zm : z=0 <;>
    simp [Prod.mk.injEq,xm,ym,zm] <;> omega

variable {R : Type} [CommSemiring R]

theorem single (w : R) : off w stem 0=1 ∧ occupied w stem 0=w^6 := by
  have ps : stem.powerset={∅,{0}} := by decide
  have diff : (∅ : Finset Point)∉({{0}}:Finset (Finset Point)) := by decide
  simp [off,occupied,Linked131.zeta,ps,Finset.sum_insert diff,offWeight,onWeight,(CubicSupport131.ground ∅).mpr rfl,
    RodTransfer131.single_per]

theorem translate (w : R) (o r : Point) (s : Finset Point) :
    off w (Orbit131.shift o s) (o+r)=off w s r ∧ occupied w (Orbit131.shift o s) (o+r)=occupied w s r := by
  simp only [off,occupied,Linked131.zeta,Orbit131.shift_sum,offWeight,onWeight,Orbit131.per_shift,
    Orbit131.shift_mem,and_self]

theorem successor (d : Fin 3) (n : Nat) : Orbit131.shift (first d) (stem∪ray d n)=ray d (n+1) := by
  ext ⟨x,y,z⟩
  have position (p : Point) : p∈Orbit131.shift (first d) (stem∪ray d n) ↔
      p-first d∈stem∪ray d n := by
    have idn := Orbit131.shift_mem (first d) (p-first d) (stem∪ray d n)
    simpa only [add_sub_cancel] using idn
  rw [position,Finset.mem_union,stem,Finset.mem_singleton,member,member]
  fin_cases d <;> simp [axis,point,first,tip,Prod.mk_sub_mk,Prod.mk.injEq] <;> omega

def row (w : R) : Nat → R×R
  | 0 => (1,0)
  | n+1 =>
    let v := row w n
    (v.1+v.2,w^6*v.1+w^4*v.2)

variable [IsDomain R]

theorem ray_states (w : R) (hw : w≠0) (d : Fin 3) (n : Nat) :
    off w (ray d n) (first d)=(row w n).1 ∧ occupied w (ray d n) (first d)=(row w n).2 := by
  induction n with
  | zero =>
    have emp : ray d 0=∅ := by fin_cases d <;> decide
    simp [emp,off,occupied,Linked131.zeta,offWeight,onWeight,row,(CubicSupport131.ground ∅).mpr rfl]
  | succ n ih =>
    have flat : ∀ p∈stem,axis d p=0 := by
      intro p hp; rw [Finset.mem_singleton.mp hp]; fin_cases d <;> rfl
    obtain ⟨h⟩ := cut stem d n flat
    have place := translate w (first d) 0 (stem∪ray d n)
    rw [successor,add_zero] at place
    rw [place.1,place.2,attach_off h w,(single w).1,one_mul,ih.1,ih.2]
    refine ⟨rfl,mul_left_cancel₀ (pow_ne_zero 2 hw) ?_⟩
    rw [attach_on h w,(single w).2,ih.1,ih.2]
    change _=w^2*(w^6*(row w n).1+w^4*(row w n).2)
    ring

theorem tripod (w : R) (hw : w≠0) (a b c : Nat) :
    part w (arms a b c)=
    ((row w a).1+(row w a).2)*((row w b).1+(row w b).2)*((row w c).1+(row w c).2)+
      (w^2*(row w a).1+(row w a).2)*(w^2*(row w b).1+(row w b).2)*(w^2*(row w c).1+(row w c).2) := by
  obtain ⟨ax⟩ := cut stem 0 a xflat
  obtain ⟨ay⟩ := cut _ 1 b (yflat a)
  obtain ⟨az⟩ := cut _ 2 c (zflat a b)
  have low := attach_off az w
  rw [attach_off ay,attach_off ax,(single w).1,one_mul] at low
  have rx := ray_states w hw 0 a
  have ry := ray_states w hw 1 b
  have rz := ray_states w hw 2 c
  simp only [rx.1,rx.2,ry.1,ry.2,rz.1,rz.2] at low
  have highX := attach_on ax w
  have highY := attach_on ay w
  have highZ := attach_on az w
  simp only [(single w).2,rx.1,rx.2,ry.1,ry.2,rz.1,rz.2] at highX highY highZ
  have high : occupied w (stem∪ray 0 a∪ray 1 b∪ray 2 c) 0=
      (w^2*(row w a).1+(row w a).2)*(w^2*(row w b).1+(row w b).2)*(w^2*(row w c).1+(row w c).2) := by
    apply mul_left_cancel₀ (pow_ne_zero 6 hw)
    calc
      _ = w^2*(w^2*(w^2*occupied w (stem∪ray 0 a∪ray 1 b∪ray 2 c) 0)) := by ring
      _ = w^2*((w^2*occupied w (stem∪ray 0 a∪ray 1 b) 0)*(w^2*(row w c).1+(row w c).2)) := by
        rw [highZ]; ring
      _ = (w^2*occupied w (stem∪ray 0 a) 0)*(w^2*(row w b).1+(row w b).2)*(w^2*(row w c).1+(row w c).2) := by
        rw [highY]; ring
      _ = _ := by rw [highX]; ring
  rw [←generated,states w _ 0,low,high]

theorem formal_Q (a b c : Nat) :
    Linked131.Q CubicSupport131.per (arms a b c)=
    let w : PowerSeries ℝ := PowerSeries.X
    ((row w a).1+(row w a).2)*((row w b).1+(row w b).2)*((row w c).1+(row w c).2)+
      (w^2*(row w a).1+(row w a).2)*(w^2*(row w b).1+(row w b).2)*(w^2*(row w c).1+(row w c).2) :=
  tripod _ PowerSeries.X_ne_zero a b c

#print axioms formal_Q

end
end TreeTripod132
