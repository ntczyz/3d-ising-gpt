import Edge213
import Path215
namespace Colors215
open Finset Sparse213
noncomputable section
variable {V E : Type}

def out (x : ℝ) (a b : Bool) := x^(outBit a b)
def clash (a b c d : Bool) := (a != b) && (c != d)

theorem edge_pair (x : ℝ) (a b c d : Bool) :
    out x a c*out x b d = out x (a && b) (c && d)*out x (a || b) (c || d)*
      (if clash a b c d then (if a=c then 1 else x) else 1) := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp [out,outBit,clash]

def cutprod (L R : E→V) (D : Finset E) (s : V→Bool) (x : ℝ) :=
  ∏ e∈D,out x (s (L e)) (s (R e))

theorem pairprod (L R : E→V) (D : Finset E) (s t : V→Bool) (x : ℝ) :
    cutprod L R D s x * cutprod L R D t x =
      cutprod L R D (fun i => s i && t i) x * cutprod L R D (fun i => s i || t i) x *
      (∏ e ∈ D.filter (fun e => clash (s (L e)) (t (L e)) (s (R e)) (t (R e))),
        if s (L e)=s (R e) then 1 else x) := by
  simp only [cutprod,prod_filter,←prod_mul_distrib]
  apply prod_congr rfl
  intro e _
  exact edge_pair x _ _ _ _

def liftOne (u h c : Bool) := (if h then c else u, if h then !c else u)

theorem oneInverse (a b : Bool) : liftOne (a && b) (a != b) (a && !b) = (a,b) := by
  cases a <;> cases b <;> rfl

theorem pin_pair (p q a b : Bool) (h : p=true → q=true) :
    ((p=true → a=false) ∧ (q=true → b=false)) ↔
      ((q=true → (a && b)=false) ∧ (p=true → (a != b)=false) ∧
       (q=true → (a != b)=true → a=true)) := by
  cases p <;> cases q <;> cases a <;> cases b <;> simp_all

theorem mass_pair [Fintype V] (s t : V → Bool) :
    active s + active t =
    2*active (fun i => s i && t i)+active (fun i => s i != t i) := by
  simp only [active,mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  cases s i <;> cases t i <;> rfl

theorem signed (d e : Bool) :
    (sign e:ℝ)-(sign d:ℝ) = if d != e then 2*sgn d else 0 := by
  cases d <;> cases e <;> norm_num [sign,sgn]

theorem stepEnergy (d : ℕ) (x : ℝ) :
    x^(3*(d+1)-d) * cluster Fin.castSucc Fin.succ {Fin.last d} univ 0 x =
      x^(2*d+3)*(1-x)^d := by
  rw [pathSum,show 3*(d+1)-d=2*d+3 by omega]

theorem ratioDiff (a b c d : ℝ) (x : a≠0) (y : b≠0) :
    (2*d/b-1)-(2*c/a-1)=2*(d*a-c*b)/(a*b) := by
  field_simp
  ring

theorem recoverHead (d : ℕ) (u v : ℕ → ℝ) (h : u 0=1)
    (small : ∀ j < d, (∑ i ∈ range (j+1), v i *u (j-i))=0) :
    (∀ j<d, v j=0) ∧ (∑ i ∈ range (d+1),v i*u (d-i))=v d := by
  have pick (n : ℕ) (g : ∀ j<n, v j=0) : (∑ i ∈ range (n+1),v i*u (n-i))=v n := by
    rw [sum_range_succ,sum_eq_zero (fun i hi => by rw [g i (mem_range.mp hi),zero_mul])]
    simp [h]
  have o (j : ℕ) (hj : j<d) : v j=0 := by
    induction j using Nat.strong_induction_on with
    | h j ih => exact (pick j (fun i hi => ih i hi (by omega))).symm.trans (small j hj)
  exact ⟨o,pick d o⟩

#print axioms edge_pair
#print axioms pairprod
#print axioms oneInverse
#print axioms pin_pair
#print axioms mass_pair
#print axioms signed
#print axioms stepEnergy
#print axioms ratioDiff
#print axioms recoverHead
end
end Colors215
