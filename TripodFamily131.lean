import RodTransfer131
import AnimalSize131

namespace TripodFamily131
open Sparse57 (Point)
open Incident102 (Edge tip)
open CubicSupport131 Place131 AnimalSize131 FiberSize131
noncomputable section

theorem tip_axis (d : Fin 3) (e : Edge) :
    axis d (tip e)=axis d e.1+(if e.2=d then 1 else 0) := by
  rcases e with ⟨⟨x,y,z⟩,j⟩
  fin_cases d <;> fin_cases j <;> simp [axis,tip]

/-- When a new site extends the extreme coordinate of a body, only the incoming
edge lies in both boundaries. -/
theorem extreme_shared (s : Finset Point) (p : Point) (d : Fin 3) (hp : p∈s)
    (maximal : ∀ v∈s,axis d v≤axis d p) :
    boundary s∩boundary {tip (p,d)} = {(p,d)} := by
  let q := tip (p,d)
  have hq : axis d q=axis d p+1 := by simp [q,tip_axis]
  have off : q∉s := fun h => by have := maximal q h; omega
  have diff : p≠q := fun eqn => by rw [←eqn] at hq; omega
  ext e
  change e∈boundary s∩boundary {q} ↔ _
  simp only [Finset.mem_inter,mem_boundary,Finset.mem_singleton]
  constructor
  · rintro ⟨cut,star⟩
    have first : e.1≠q := by
      intro eqn
      have at_end := tip_axis d e
      have head : tip e∉s := fun h => by
        have hmax := maximal _ h
        rw [eqn,hq] at at_end
        split_ifs at at_end <;> omega
      exact cut (iff_of_false (eqn ▸ off) head)
    have last : tip e=q := by tauto
    have inward : e.1∈s := by
      by_contra notin
      exact cut (iff_of_false notin (last ▸ off))
    have dir : e.2=d := by
      by_contra neq
      have step := tip_axis d e
      simp only [last,hq,if_neg neq,add_zero] at step
      have bound := maximal e.1 inward
      omega
    obtain ⟨v,j⟩ := e
    dsimp only at dir
    subst j
    have z := congrArg (fun h => back h d) last
    change back (tip (v,d)) d=back (tip (p,d)) d at z
    simp only [back_tip] at z
    simp [z]
  · rintro rfl
    change (¬(p∈s ↔ q∈s)) ∧ ¬(p=q ↔ q=q)
    simp [hp,off,diff]

theorem leaf (s : Finset Point) (p : Point) (d : Fin 3) (hp : p∈s)
    (maximal : ∀ v∈s,axis d v≤axis d p) :
    per (insert (tip (p,d)) s)=per s+4 := by
  have off : tip (p,d)∉s := fun h => by have := maximal _ h; simp [tip_axis] at this
  have tog := RodTransfer131.toggling off
  rw [extreme_shared s p d hp maximal,RodTransfer131.single_per] at tog
  simp only [Finset.card_singleton] at tog
  omega

def arms (a b c : ℕ) : Finset Point :=
  (Finset.Icc (0:ℤ) a).image (fun i => (i,0,0)) ∪
  (Finset.Icc (0:ℤ) b).image (fun j => (0,j,0)) ∪
  (Finset.Icc (0:ℤ) c).image (fun k => (0,0,k))
theorem mem (a b c : ℕ) (x y z : ℤ) :
    (x,y,z)∈arms a b c ↔ (0≤x ∧ x≤a ∧ y=0 ∧ z=0) ∨
      (x=0 ∧ 0≤y ∧ y≤b ∧ z=0) ∨ (x=0 ∧ y=0 ∧ 0≤z ∧ z≤c) := by
  simp only [arms,Finset.mem_union,Finset.mem_image,Finset.mem_Icc,Prod.mk.injEq]
  aesop

def Valid (a b c : ℕ) := Grow (arms a b c) ∧ per (arms a b c)=4*(a+b+c)+6
theorem advance (s t : Finset Point) (p : Point) (d : Fin 3) (m : ℕ)
    (ht : t=insert (tip (p,d)) s) (hp : p∈s) (hm : ∀ v∈s,axis d v≤axis d p)
    (old : Grow s ∧ per s=m) : Grow t ∧ per t=m+4 := by
  rw [ht,leaf s p d hp hm,old.2]
  exact ⟨.add old.1 p _ hp ⟨(p,d),Or.inl ⟨rfl,rfl⟩⟩,rfl⟩

theorem build (a b c : ℕ) : Valid a b c := by
  have nextX (u v w : ℕ) (old : Valid u v w) : Valid (u+1) v w := by
    have step : arms (u+1) v w=insert (tip (((u:ℤ),0,0),0)) (arms u v w) := by
      ext ⟨x,y,z⟩
      simp only [mem,Finset.mem_insert,tip,Nat.cast_add,Nat.cast_one]
      norm_num
      omega
    have new := advance _ _ ((u:ℤ),0,0) 0 _ step ((mem _ _ _ _ _ _).2 (by omega))
      (by rintro ⟨x,y,z⟩ h; rw [mem] at h; simp [axis]; omega) old
    exact ⟨new.1,by rw [new.2]; omega⟩
  have nextY (u v w : ℕ) (old : Valid u v w) : Valid u (v+1) w := by
    have step : arms u (v+1) w=insert (tip ((0,(v:ℤ),0),1)) (arms u v w) := by
      ext ⟨x,y,z⟩
      simp only [mem,Finset.mem_insert,tip,Nat.cast_add,Nat.cast_one]
      norm_num
      omega
    have new := advance _ _ (0,(v:ℤ),0) 1 _ step ((mem _ _ _ _ _ _).2 (by omega))
      (by rintro ⟨x,y,z⟩ h; rw [mem] at h; simp [axis]; omega) old
    exact ⟨new.1,by rw [new.2]; omega⟩
  have nextZ (u v w : ℕ) (old : Valid u v w) : Valid u v (w+1) := by
    have step : arms u v (w+1)=insert (tip ((0,0,(w:ℤ)),2)) (arms u v w) := by
      ext ⟨x,y,z⟩
      simp only [mem,Finset.mem_insert,tip,Nat.cast_add,Nat.cast_one]
      norm_num
      simp only [if_neg (by decide : (2:Fin 3)≠0),if_neg (by decide : (2:Fin 3)≠1),Prod.mk.injEq]
      omega
    have new := advance _ _ (0,0,(w:ℤ)) 2 _ step ((mem _ _ _ _ _ _).2 (by omega))
      (by rintro ⟨x,y,z⟩ h; rw [mem] at h; simp [axis]; omega) old
    exact ⟨new.1,by rw [new.2]; omega⟩
  induction c with
  | succ c ih => exact nextZ a b c ih
  | zero =>
    induction b with
    | succ b ih => exact nextY a b 0 ih
    | zero =>
      induction a with
      | succ a ih => exact nextX a 0 0 ih
      | zero =>
        have singleton : arms 0 0 0={0} := by decide
        exact ⟨singleton ▸ Grow.one _,by rw [singleton,RodTransfer131.single_per]⟩

def T (r : ℕ) := arms r r r
theorem grows (r : ℕ) : Grow (T r) := (build r r r).1
theorem perimeter (r : ℕ) : per (T r)=12*r+6 := by
  have h := (build r r r).2
  change per (arms r r r)=_
  omega
theorem nonempty (r : ℕ) : (T r).Nonempty := inhabited (grows r)

theorem extrema (r : ℕ) (d : Fin 3) :
    lo (T r) (nonempty r) (axis d)=0 ∧ hi (T r) (nonempty r) (axis d)=r := by
  have range (v : Point) (hv : v∈T r) : 0≤axis d v ∧ axis d v≤r := by
    rcases v with ⟨x,y,z⟩
    rw [T,mem] at hv
    fin_cases d <;> simp [axis] <;> omega
  have zero : (0:Point)∈T r := (mem _ _ _ _ _ _).2 (by omega)
  have endpt : point d (r:ℤ) (0,0)∈T r := by
    fin_cases d <;> simp [T,point,mem]
  obtain ⟨l,hl,leqn⟩ := lo_hit (T r) (nonempty r) (axis d)
  obtain ⟨u,hu,ueqn⟩ := hi_hit (T r) (nonempty r) (axis d)
  have lrange := (range l hl).1
  have urange := (range u hu).2
  have bound0 := below zero (axis d)
  have boundr := above endpt (axis d)
  rw [ax] at boundr
  have axis0 : axis d 0=0 := by fin_cases d <;> rfl
  rw [axis0] at bound0
  exact ⟨le_antisymm bound0 (leqn ▸ lrange),le_antisymm (ueqn ▸ urange) boundr⟩

theorem normalized (r : ℕ) : corner (T r) (nonempty r)=0 := by
  change (lo _ _ (axis 0),lo _ _ (axis 1),lo _ _ (axis 2))=(0,0,0)
  rw [(extrema r 0).1,(extrema r 1).1,(extrema r 2).1]

theorem span_axis (r : ℕ) (d : Fin 3) : span (T r) (nonempty r) (axis d)=r+1 := by
  rw [span,(extrema r d).1,(extrema r d).2]
  simp

theorem spans (r : ℕ) : span (T r) (nonempty r) X=r+1 ∧
    span (T r) (nonempty r) Y=r+1 ∧ span (T r) (nonempty r) Z=r+1 :=
  ⟨span_axis r 0,span_axis r 1,span_axis r 2⟩

end
end TripodFamily131
