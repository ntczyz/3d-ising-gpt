import Channel154Residue
import Mirror150Physical
open Finset Tile148 Pauli149 Mirror150
open scoped Matrix BigOperators
noncomputable section
namespace Channel154
variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable {t : ℝ}

theorem edge_move (t : ℝ) (i : I) (x y : Config I) :
    V t x y * edge t (x i) (!(y i)) =
    V t x (changeAt i y) * edge t (x i) (y i) := by
  have e : ∏ j ∈ univ.erase i, edge t (x j) (changeAt i y j) =
      ∏ j ∈ univ.erase i, edge t (x j) (y j) := by
    apply prod_congr rfl
    intro j hj
    have h := (mem_erase.mp hj).1
    simp [changeAt,Tile148.flip,mask,h]
  simp only [V,Matrix.of_apply]
  rw [←mul_prod_erase _ (fun j => edge t (x j) (y j)) (mem_univ i),
    ←mul_prod_erase _ (fun j => edge t (x j) (changeAt i y j)) (mem_univ i),e]
  rw [show changeAt i y i= !(y i) by simp [changeAt,Tile148.flip,mask]]
  ring

theorem different (ht : 0<t) (lt : t<1) (n : 1<Fintype.card I) :
    DistinctRows (V (I:=I) t) plus := by
  haveI : Nontrivial I := Fintype.one_lt_card_iff_nontrivial.mp n
  intro x hx r hr s
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  have yi : x i=true := by
    unfold plus at hi
    simpa using hi
  obtain ⟨k,hk⟩ := exists_ne i
  let y := mask ({k} : Finset I)
  let z := changeAt i y
  have y0 : y i=false := by simp [y,mask,Ne.symm hk]
  have ny : y≠plus := by
    intro e
    have p := congrFun e k
    simp [y,mask,plus] at p
  have nz : z≠plus := by
    intro e
    have p := congrFun e i
    simp [z,changeAt,Tile148.flip,mask,y0,plus] at p
  by_cases f : r*V t x y-s*V t plus y=0
  · refine ⟨z,nz,?_⟩
    intro g
    have p := edge_move t i x y
    have q := edge_move t i plus y
    rw [yi,y0] at p
    rw [y0] at q
    change V t x y*edge t true true=V t x z*edge t true false at p
    change V t plus y*edge t false true=V t plus z*edge t false false at q
    norm_num [edge,spin] at p q
    have a : r * V t x y * (1+t) = r * V t x z * (1-t) := by
      linarith only [congrArg (fun b : ℝ => r*b) p]
    have b : s * V t plus y * (1-t) = s * V t plus z * (1+t) := by
      linarith only [congrArg (fun b : ℝ => s*b) q]
    rw [←sub_eq_zero.mp f,←sub_eq_zero.mp g] at b
    have no : r*V t x y*t=0 := by
      linarith only [congrArg (fun b : ℝ => b*(1+t)) a,
        congrArg (fun b : ℝ => b*(1-t)) b]
    exact mul_ne_zero (mul_ne_zero hr (vertical_pos _ ht lt _ _).ne') ht.ne' no
  · exact ⟨y,ny,f⟩

theorem initial (ht : 0<t) (lt : t<1) (n : 1<Fintype.card I) :
    ∃ i : Config I, i≠plus ∧ V t plus i≠0 := by
  haveI : Nontrivial I := Fintype.one_lt_card_iff_nontrivial.mp n
  let k := Classical.arbitrary I
  refine ⟨mask {k},?_,(vertical_pos t ht lt _ _).ne'⟩
  intro e
  have p := congrFun e k
  simp [mask,plus] at p

theorem impossible (ht : 0<t) (lt : t<1) (size : 1<Fintype.card I)
    {A : Config I → Sq J} {n : ℕ} (free : Free A (n+1)) :
    ¬∃ c : List (Config I) → ℝ, ∀ B : Config I → Sq J,
      walk (V t) A B (n+1) plus = ∑ d ∈ range (n+1),
        poly A c (d+1) * walk (V t) A B (n-d) plus :=
  no_rule (different ht lt size) (initial ht lt size) n free

#print axioms edge_move
#print axioms different
#print axioms initial
#print axioms impossible
end Channel154

