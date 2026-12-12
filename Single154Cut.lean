import Single154Schur
open Tile148 Pauli149 Mirror150 Channel154 IsingPair150 Finset
open scoped Matrix BigOperators
noncomputable section
namespace Single154
variable {J : Type*} [Fintype J] [DecidableEq J]
local notation "S" => Config (Unit⊕J)

def row (L : Mat (Unit⊕J)) (a b : Bit) : Mat J :=
  fun i j => L (Sum.elim a i) (Sum.elim b j)
def take (x : S → ℝ) (b : Bit) (i : Config J) := x (Sum.elim b i)
def merge (u v : Config J → ℝ) (x : S) := stack u v (split x)

theorem take_pos {x : S → ℝ} : (∀ i,0<x i) ↔
    (∀ i,0<take x plus i) ∧ (∀ i,0<take x minus i) := by
  constructor
  · exact fun h => ⟨fun _ => h _,fun _ => h _⟩
  rintro ⟨p,q⟩ i
  obtain ⟨⟨a,j⟩,rfl⟩ := (split (I:=Unit) (J:=J)).symm.surjective i
  rcases casesBit a with rfl|rfl
  · exact p j
  exact q j

theorem take_eq {x y : S → ℝ} : x=y ↔
    take x plus=take y plus ∧ take x minus=take y minus := by
  constructor
  · rintro rfl; exact ⟨rfl,rfl⟩
  rintro ⟨p,q⟩
  funext i
  obtain ⟨⟨a,j⟩,rfl⟩ := (split (I:=Unit) (J:=J)).symm.surjective i
  rcases casesBit a with rfl|rfl
  · exact congrFun p j
  exact congrFun q j

theorem row_act (L : Mat (Unit⊕J)) (x : S → ℝ) (a : Bit) :
    take (L *ᵥ x) a=row L a plus *ᵥ take x plus + row L a minus *ᵥ take x minus := by
  funext i
  change (∑ y,L (Sum.elim a i) y*x y)=_
  rw [←Equiv.sum_comp (split (I:=Unit) (J:=J)).symm,Fintype.sum_prod_type,bits]
  rfl

theorem gap_blocks (L : Mat (Unit⊕J)) (z : ℝ) (x u : S → ℝ) :
    gap L z u=x ↔
    gap (row L plus plus) z (take u plus)=take x plus+row L plus minus *ᵥ take u minus ∧
    gap (row L minus minus) z (take u minus)=take x minus+row L minus plus *ᵥ take u plus := by
  rw [take_eq]
  have p (a : Bit) : take (gap L z u) a=z • take u a-take (L *ᵥ u) a := rfl
  rw [p,p,row_act,row_act,add_comm (row L minus plus *ᵥ take u plus),←sub_sub,←sub_sub]
  exact and_congr sub_eq_iff_eq_add sub_eq_iff_eq_add

def small (L : Mat (Unit⊕J)) (z : ℝ) :=
  schur z (row L plus plus) (row L plus minus) (row L minus plus) (row L minus minus)

variable {L : Mat (Unit⊕J)} {z : ℝ}

theorem cut_safe (h : ∀ i j,0<L i j) (hz : 0<z) :
    Safe L z ↔ Safe (row L plus plus) z ∧ Safe (small L z) z := by
  have p (a b : Bit) (i j) : 0<row L a b i j := h _ _
  let e := fun _ : S => (1:ℝ)
  constructor
  · intro s
    obtain ⟨g,r⟩ := (test_safe h hz).mp s
    have ⟨u,v⟩ := take_pos.mp r
    have f := (gap_blocks _ _ _ _).mp g
    have a : Safe (row L plus plus) z := by
      refine ⟨_,u,fun i => sub_pos.mp ?_⟩
      change 0<gap (row L plus plus) z _ i
      rw [f.1]
      exact add_pos one_pos (act_pos (p _ _) v i)
    have q := (schur_reduce a (p _ _) _ _ _ _ _ _ _).mp f
    have b := a.positive (p _ _) hz (x:=take e plus) (fun _ => one_pos)
    refine ⟨a,_,v,fun i => sub_pos.mp ?_⟩
    change 0<gap (small L z) z _ i
    unfold small
    rw [q.2]
    exact add_pos one_pos (act_pos (p _ _) b i)
  rintro ⟨a,c⟩
  have ap := a.positive (p _ _) hz (x:=take e plus) (fun _ => one_pos)
  let v := solve (small L z) z (take e minus+row L minus plus *ᵥ solve (row L plus plus) z (take e plus))
  let u := solve (row L plus plus) z (take e plus)+response z (row L plus plus) (row L plus minus) *ᵥ v
  have d : gap L z (merge u v)=e := by
    rw [gap_blocks]
    exact (schur_solve hz a c (p _ _) (p _ _) (p _ _) (p _ _) _ _ _ _).mpr ⟨rfl,rfl⟩
  have b : ∀ i,0<v i := c.positive (schur_positive hz a (p _ _) (p _ _) (p _ _) (p _ _)) hz
    (fun i => add_pos one_pos (act_pos (p _ _) ap i))
  have rp (i j) : 0<response z (row L plus plus) (row L plus minus) i j :=
    a.positive (p _ _) hz (fun k => p _ _ k j) i
  have up : ∀ i,0<u i := fun i => add_pos (ap i) (act_pos rp b i)
  refine ⟨merge u v,take_pos.mpr ⟨up,b⟩,fun i => sub_pos.mp ?_⟩
  exact lt_of_lt_of_eq one_pos (congrFun d i).symm

theorem cut_solve (h : ∀ i j,0<L i j) (hz : 0<z) (s : Safe L z) (x : S → ℝ) :
    let a := solve (row L plus plus) z (take x plus)
    let v := solve (small L z) z (take x minus+row L minus plus *ᵥ a)
    solve L z x = merge (a+response z (row L plus plus) (row L plus minus) *ᵥ v) v := by
  have p (a b : Bit) (i j) : 0<row L a b i j := h _ _
  obtain ⟨a,c⟩ := (cut_safe h hz).mp s
  dsimp only
  apply (s.bij h).1
  rw [s.right h,eq_comm,gap_blocks]
  exact (schur_solve hz a c (p _ _) (p _ _) (p _ _) (p _ _) _ _ _ _).mpr ⟨rfl,rfl⟩

#print axioms gap_blocks
#print axioms cut_safe
#print axioms cut_solve
end Single154
