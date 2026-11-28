import DirectedFamily131
import GraphWeight131

namespace DirectedRod131
open Sparse57 (Point)
open Incident102 (Edge tip)
open DirectedFamily131 AnimalSize131

def encode (p : Point) : Point := (grade p+1,1,1)

theorem step_grade (p : Point) (d : Dir) : grade (tip (p,d))=grade p+1 := by
  obtain ⟨x,y,z⟩ := p
  fin_cases d <;> simp [grade,tip] <;> omega

theorem injective_grade (w : List Dir) : Set.InjOn grade (path w : Set Point) := by
  induction w with
  | nil => intros p hp q hq; simp [path] at hp hq; simp [hp,hq]
  | cons d w ih =>
    intro p hp q hq eg
    change p∈insert (finish (d::w)) (path w) at hp
    change q∈insert (finish (d::w)) (path w) at hq
    rcases Finset.mem_insert.mp hp with rfl|hp <;> rcases Finset.mem_insert.mp hq with rfl|hq
    · rfl
    · have b := (grade_max _ _ hq).1
      rw [graded,List.length_cons,Nat.cast_succ] at eg
      omega
    · have b := (grade_max _ _ hp).1
      rw [graded,List.length_cons,Nat.cast_succ] at eg
      omega
    · exact ih hp hq eg

theorem injective (w : List Dir) : Set.InjOn encode (path w : Set Point) := by
  intro p hp q hq eqn
  exact injective_grade w hp hq (add_right_cancel (congrArg Prod.fst eqn))

theorem consecutive (w : List Dir) {p q : Point} (hp : p∈path w) (hq : q∈path w) :
    (∃ d : Dir,tip (p,d)=q) ↔ grade q=grade p+1 := by
  constructor
  · rintro ⟨d,rfl⟩
    exact step_grade p d
  · intro eqn
    induction w with
    | nil =>
      simp only [path,Finset.mem_singleton] at hp hq
      rw [hp,hq] at eqn
      omega
    | cons d w ih =>
      rcases Finset.mem_insert.mp hq with rfl|hq
      · have eqp : grade p=(w.length:ℤ) := by
          rw [graded,List.length_cons,Nat.cast_succ] at eqn
          omega
        have hit : p∈path w := by
          rcases Finset.mem_insert.mp hp with top|old
          · rw [top,graded,List.length_cons,Nat.cast_succ] at eqp
            omega
          · exact old
        exact ⟨d,by rw [(grade_max _ _ hit).2 eqp]; rfl⟩
      · rcases Finset.mem_insert.mp hp with top|hp
        · have b := (grade_max _ _ hq).1
          rw [top,graded,List.length_cons,Nat.cast_succ] at eqn
          omega
        · exact ih hp hq

theorem code_step (p q : Point) :
    (∃ d : Dir,tip (encode p,d)=encode q) ↔ grade q=grade p+1 := by
  constructor
  · rintro ⟨d,eqn⟩
    fin_cases d <;> simp [encode,tip] at eqn
    omega
  · intro e
    exact ⟨0,by simp [encode,tip,e]⟩

theorem oriented (w : List Dir) {p q : Point} (hp : p∈path w) (hq : q∈path w) :
    (∃ d : Dir,tip (encode p,d)=encode q) ↔ ∃ d : Dir,tip (p,d)=q :=
  (code_step p q).trans (consecutive w hp hq).symm

theorem adj_spec (p q : Point) :
    Adj p q ↔ (∃ d : Dir,tip (p,d)=q) ∨ (∃ d : Dir,tip (q,d)=p) := by
  constructor
  · rintro ⟨⟨v,d⟩,⟨rfl,e⟩|⟨rfl,e⟩⟩
    · exact Or.inl ⟨d,e⟩
    · exact Or.inr ⟨d,e⟩
  · rintro (⟨d,e⟩|⟨d,e⟩)
    · exact ⟨(p,d),Or.inl ⟨rfl,e⟩⟩
    · exact ⟨(q,d),Or.inr ⟨rfl,e⟩⟩

theorem adjacent (w : List Dir) {p q : Point} (hp : p∈path w) (hq : q∈path w) :
    Adj (encode p) (encode q) ↔ Adj p q := by
  rw [adj_spec,adj_spec,oriented w hp hq,oriented w hq hp]

theorem rod_image (w : List Dir) : (path w).image encode=RodTransfer131.rod (w.length+1) := by
  induction w with
  | nil =>
    ext ⟨x,y,z⟩
    simp only [path,Finset.image_singleton,Finset.mem_singleton,List.length_nil,
      RodTransfer131.rod_mem,encode,grade]
    change (x,y,z)=(1,1,1) ↔ 1≤x ∧ x≤(1:ℤ) ∧ y=1 ∧ z=1
    simp only [Prod.mk.injEq]
    omega
  | cons d w ih =>
    rw [path,Finset.image_insert,ih,List.length_cons,RodTransfer131.rod_step (w.length+1)]
    have ends : encode (finish (d::w))=RodTransfer131.p (w.length+1+1) := by
      simp only [encode,graded,List.length_cons,RodTransfer131.p,Nat.cast_succ,Nat.cast_add,Nat.cast_one]
    rw [ends,Finset.union_comm]; ext v; simp

theorem edges_equal (w : List Dir) {t : Finset Point} (sub : t⊆path w) :
    (CutCount131.edges (t.image encode)).card=(CutCount131.edges t).card :=
  GraphWeight131.adj_count encode t ((injective w).mono sub)
    (fun _ hp _ hq => adjacent w (sub hp) (sub hq))

theorem weight (w : List Dir) (k : Nat) :
    Orbit131.weight k (path w)=Orbit131.weight k (RodTransfer131.rod (w.length+1)) := by
  rw [←rod_image]
  exact (GraphWeight131.invariant encode _ (injective w) (fun _ hp _ hq => adjacent w hp hq) k).symm

#print axioms weight

end DirectedRod131
