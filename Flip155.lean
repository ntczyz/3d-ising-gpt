import Pauli149H
open Tile148 Pauli149 Finset
open scoped Matrix BigOperators
noncomputable section
namespace Flip155
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem plane_pair (t : ℝ) (F : Finset (I×I)) (b : Config I)
    (hb : ∀ e∈F,b e.1≠b e.2) (x : Config I) :
    plane t F x*plane t F (Tile148.flip b x)=(1-t^2)^F.card := by
  rw [plane,plane,←prod_mul_distrib,←prod_const]
  apply prod_congr rfl
  intro e he
  rw [flip_pair,if_pos (hb e he)]
  have h := pair_sq x e
  linarith only [congrArg (fun v => t^2*v) h]

theorem vertical_pair (t : ℝ) (b x y : Config I) :
    V t x y*V t (Tile148.flip b x) (Tile148.flip (fun i => !(b i)) y) =
      ((1-t^2)/4)^Fintype.card I := by
  simp only [V,Matrix.of_apply,←prod_mul_distrib]
  rw [←card_univ,←prod_const]
  apply prod_congr rfl
  intro i _
  cases e : b i <;> cases f : x i <;> cases g : y i <;>
    simp [Tile148.flip,edge,spin,e,f,g] <;> ring

theorem vertical_same (t : ℝ) (b x y : Config I) :
    V t x y=V t (Tile148.flip b x) (Tile148.flip b y) := by
  apply prod_congr rfl
  intro i _
  cases e : b i <;> cases f : x i <;> cases g : y i <;>
    simp [Tile148.flip,edge,spin,e,f,g]

theorem edge_parity (t : ℝ) (x z : Bool) :
    (∑ y : Bool,edge t x y*spin y*edge t y z)=
      t*spin x*(if x=z then 1 else 0) := by
  cases x <;> cases z <;> norm_num [Fintype.sum_bool,edge,spin] <;> ring

theorem vertical_parity (t : ℝ) (x z : Config I) :
    (∑ y,V t x y*parity y*V t y z) =
      t^Fintype.card I*parity x*(if x=z then 1 else 0) := by
  simp only [V,Matrix.of_apply,parity,←prod_mul_distrib]
  have h := Finset.prod_univ_sum (fun _ : I => (univ : Finset Bool))
    (fun i y => edge t (x i) y * spin y * edge t y (z i))
  rw [Fintype.piFinset_univ] at h
  rw [←h]
  simp only [edge_parity,prod_mul_distrib,prod_const,card_univ]
  by_cases e : x=z
  · simp [e]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp e
  have p : (∏ j, if x j=z j then (1:ℝ) else 0)=0 := prod_eq_zero (mem_univ i) (if_neg hi)
  rw [if_neg e,p]

#print axioms plane_pair
#print axioms vertical_pair
#print axioms vertical_same
#print axioms vertical_parity
end Flip155
