import SlabFailure131

namespace DirectedFamily131
open Sparse57 (Point)
open Incident102 (tip)
open CubicSupport131 AnimalSize131 FiberSize131 Place131
noncomputable section
abbrev Dir := Fin 3

-- Directions are stored newest first.
def finish : List Dir → Point
  | [] => 0
  | d::w => tip (finish w,d)
def path : List Dir → Finset Point
  | [] => {0}
  | d::w => insert (finish (d::w)) (path w)

theorem live (w : List Dir) : finish w∈path w ∧ (0:Point)∈path w := by
  induction w with
  | nil => simp [finish,path]
  | cons d w ih => simp [path,ih.2]

theorem box (w : List Dir) (j : Dir) (v : Point) (hv : v∈path w) :
    0≤axis j v ∧ axis j v≤axis j (finish w) := by
  induction w generalizing v with
  | nil =>
    have hv' : v=0 := by simpa [path] using hv
    subst v; fin_cases j <;> simp [axis,finish]
  | cons d w ih =>
    rw [path,Finset.mem_insert] at hv
    have top := ih (finish w) (live w).1
    have step := TripodFamily131.tip_axis j (finish w,d)
    change axis j (tip (finish w,d))=axis j (finish w)+(if d=j then 1 else 0) at step
    rcases hv with rfl|old
    · simp only [finish]; split_ifs at step <;> omega
    · have h:=ih v old
      simp only [finish]; split_ifs at step <;> omega

theorem valid (w : List Dir) : Grow (path w) ∧ per (path w)=4*w.length+6 := by
  induction w with
  | nil => exact ⟨Grow.one _,RodTransfer131.single_per _⟩
  | cons d w ih =>
    have next := TripodFamily131.advance (path w) (path (d::w)) (finish w) d _ rfl
      (live w).1 (fun v hv => (box w d v hv).2) ih
    exact ⟨next.1,by rw [next.2,List.length_cons]; omega⟩

def grade (v : Point) := v.1+v.2.1+v.2.2
theorem graded (w : List Dir) : grade (finish w)=(w.length:ℤ) := by
  induction w with
  | nil => rfl
  | cons d w ih =>
    have step (p : Point) : grade (tip (p,d))=grade p+1 := by
      rcases p with ⟨x,y,z⟩; fin_cases d <;> simp [grade,tip] <;> omega
    simp [finish,step,ih]

theorem grade_max (w : List Dir) (v : Point) (h : v∈path w) :
    grade v≤(w.length:ℤ) ∧ (grade v=(w.length:ℤ) → v=finish w) := by
  induction w with
  | nil =>
    have hv : v=0 := by simpa [path] using h
    subst v; decide
  | cons d w ih =>
    rw [path,Finset.mem_insert] at h
    rcases h with rfl|old
    · simp [graded]
    · have lo := (ih old).1
      simp only [List.length_cons,Nat.cast_add,Nat.cast_one]
      exact ⟨by omega,fun bad => by omega⟩

theorem not_old (d : Dir) (w : List Dir) : finish (d::w)∉path w := by
  intro h
  have lim := (grade_max _ _ h).1
  rw [graded] at lim
  simp at lim

theorem direction (p : Point) (d e : Dir) (h : tip (p,d)=tip (p,e)) : d=e := by
  rcases p with ⟨x,y,z⟩
  fin_cases d <;> fin_cases e <;> simp [tip] at *

theorem path_injective : Function.Injective path := by
  intro w v eqn
  have lenEq : w.length=v.length := by
    have a := (valid w).2; have b := (valid v).2; rw [eqn] at a; omega
  induction w generalizing v with
  | nil => cases v <;> simp_all
  | cons d w ih =>
    cases v with
    | nil => simp at lenEq
    | cons e v =>
      have inOther : finish (d::w)∈path (e::v) := eqn ▸ (live (d::w)).1
      have top := (grade_max _ _ inOther).2 ((graded _).trans (congrArg (fun n : Nat => (n:ℤ)) lenEq))
      have rem := congrArg (fun s => s.erase (finish (e::v))) eqn
      change (insert (finish (d::w)) (path w)).erase _=(insert (finish (e::v)) (path v)).erase _ at rem
      rw [top,Finset.erase_insert (top ▸ not_old d w),Finset.erase_insert (not_old e v)] at rem
      obtain rfl := ih rem (by simpa using lenEq)
      have de := direction (finish w) d e top
      simp [de]

def block (i : Fin 6) : List Dir := ![[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]] i
theorem block_length (i : Fin 6) : (block i).length=3 := by fin_cases i <;> rfl

theorem read_block (i j : Fin 6) (u v : List Dir) :
    block i++u=block j++v ↔ i=j ∧ u=v := by
  have last : (![[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]] : Fin 6 → List Dir) 5=[2,1,0] := rfl
  fin_cases i <;> fin_cases j <;> simp [block,last]

def words : (r : Nat) → (Fin r → Fin 6) → List Dir
  | 0,_ => []
  | r+1,f => block (f 0)++words r (Fin.tail f)

theorem words_length (r : Nat) (f : Fin r → Fin 6) : (words r f).length=3*r := by
  induction r with
  | zero => rfl
  | succ r ih => simp [words,block_length,ih]; omega

theorem words_inj (r : Nat) : Function.Injective (words r) := by
  induction r with
  | zero => intro f g _; funext i; exact i.elim0
  | succ r ih =>
    intro f g e
    have v := (read_block _ _ _ _).1 e
    have t := ih v.2
    funext i
    exact Fin.cases v.1 (fun j => congrFun t j) i

theorem block_end (i : Fin 6) (w : List Dir) :
    finish (block i++w)=((finish w).1+1,(finish w).2.1+1,(finish w).2.2+1) := by
  fin_cases i <;> simp [block,finish,tip]

theorem endpoint (r : Nat) (f : Fin r → Fin 6) : finish (words r f)=((r:ℤ),(r:ℤ),(r:ℤ)) := by
  induction r with
  | zero => rfl
  | succ r ih => simp [words,block_end,ih]

def shapes (r : Nat) := Finset.univ.image (path ∘ words r)
theorem exactly (r : Nat) : (shapes r).card=6^r := by
  rw [shapes,Finset.card_image_of_injective _ (path_injective.comp (words_inj r))]
  simp

theorem shape_data (r : Nat) {s : Finset Point} (h : s∈shapes r) :
    Grow s ∧ per s=12*r+6 ∧ (0:Point)∈s ∧ ((r:ℤ),(r:ℤ),(r:ℤ))∈s ∧
    ∀ j : Dir, ∀ v∈s,0≤axis j v ∧ axis j v≤r := by
  obtain ⟨f,_,rfl⟩ := Finset.mem_image.mp h
  dsimp only [Function.comp_apply]
  have vals := valid (words r f)
  rw [words_length] at vals
  refine ⟨vals.1,by omega,(live _).2,endpoint r f ▸ (live _).1,?_⟩
  intro j v hv
  have bound := box (words r f) j v hv
  rw [endpoint] at bound
  fin_cases j <;> simpa [axis] using bound

theorem normalized {r : Nat} {s : Finset Point} (h : s∈shapes r) :
    ∃ ne : s.Nonempty, corner s ne=0 ∧ ∀ j : Dir, span s ne (axis j)=r+1 := by
  obtain ⟨_,_,zero,far,ranges⟩ := shape_data _ h
  have ne : s.Nonempty := ⟨_,zero⟩
  have ends (j : Dir) : lo s ne (axis j)=0 ∧ hi s ne (axis j)=r := by
    obtain ⟨v,hv,lower⟩ := lo_hit s ne (axis j)
    obtain ⟨u,hu,upper⟩ := hi_hit s ne (axis j)
    have at0 := below zero (axis j)
    have atR := above far (axis j)
    have e0 : axis j (0:Point)=0 := by fin_cases j <;> rfl
    have eR : axis j ((r:ℤ),(r:ℤ),(r:ℤ))=r := by fin_cases j <;> rfl
    rw [e0] at at0
    rw [eR] at atR
    exact ⟨le_antisymm at0 (lower ▸ (ranges j v hv).1),le_antisymm (upper ▸ (ranges j u hu).2) atR⟩
  refine ⟨ne,?_,?_⟩
  · change (lo _ _ (axis 0),lo _ _ (axis 1),lo _ _ (axis 2))=(0,0,0)
    rw [(ends 0).1,(ends 1).1,(ends 2).1]
  · intro j; rw [span,(ends j).1,(ends j).2]; simp

open SlabFailure131 SlabOrder131 CatalogValue131 Catalogue131

theorem all_missing (r : Nat) : shapes r⊆firstShapes r := by
  classical
  intro s h
  obtain ⟨ne,loc,spans⟩ := normalized h
  obtain ⟨g,p,_,_,_⟩ := shape_data _ h
  have a : span s ne X=r+1 := spans 0
  have b : span s ne Y=r+1 := spans 1
  have c : span s ne Z=r+1 := spans 2
  have cat : s∈catalog (order r) := mem_catalog.mpr
    ⟨ne,loc,by rw [a,b,c]; unfold order; omega⟩
  rw [firstShapes,Finset.mem_filter]
  refine ⟨cat,?_,g,p⟩
  simp only [wide,dim,dif_pos ne,a,b,c]
  omega

theorem exponential (r : Nat) :
    (6:ℝ)^r*(2*(order r:ℝ))≤missing r (order r) := by
  have h := Finset.card_le_card (all_missing r)
  rw [exactly] at h
  have bound : (6:ℝ)^r≤(firstShapes r).card := by exact_mod_cast h
  rw [first_count]
  exact mul_le_mul_of_nonneg_right bound (by positivity)

theorem slab_gap (r n : Nat) (hr : 0<r) (room : order r<4*n+10) :
    (6:ℝ)^r*(2*(order r:ℝ))/3 ≤ (CubicBranch130.coeff (order r):ℝ)-
      slabs r n (LowerDim131.project (RodCorrection131.energy (order r)))/3 := by
  have eqn := split_all r (order r) n hr room
  linarith only [eqn,exponential r]

end
end DirectedFamily131
