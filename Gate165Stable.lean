import Gate165Ends
open Finset Classical
open scoped BigOperators
noncomputable section
namespace Gate165
variable {I : Type} [Fintype I] [LinearOrder I] {a b : I}

theorem mixed (h : a<b) (c : Bool) (f : Tensor I) (x y : State I) :
    ∑ i,residue a b c f x y i=0 := by
  rw [←sum_subset (subset_univ ({a,b} : Finset I)) (fun i _ z => offsite h c f x y i
    (fun u => z (by simp [u])) (fun v => z (by simp [v])))]
  rw [sum_insert (by simp [h.ne]),sum_singleton,ends h]

theorem expand (a b : I) (c : Bool) (t : ℝ) (f : Tensor I) (x y : State I) (i : I) :
    term (gate a b c t f) (gate a b c t f) x y i =
    term f f x y i + t * (residue a b c f x y i +
      (mark a b c x * term f f (jump a b x) y i + mark a b c y * term f f x (jump a b y) i)) +
      t^2 * (mark a b c x * mark a b c y * term f f (jump a b x) (jump a b y) i) := by
  rw [residue,sub_add_cancel,←double]
  simp only [term,gate]
  split <;> ring

theorem preserve {f : Tensor I} (hf : matchgate f) (h : a<b) (c : Bool) (t : ℝ) :
    matchgate (gate a b c t f) := by
  intro x y
  simp only [expand,sum_add_distrib,←mul_sum,hf x y,hf (jump a b x) y,hf x (jump a b y),
    hf (jump a b x) (jump a b y),mixed h,mul_zero,add_zero]

def vacuum (I : Type) [Fintype I] : Tensor I := fun x => if ∀ i,x i=false then 1 else 0

theorem ground : matchgate (vacuum I) := by
  intro x y
  apply sum_eq_zero
  intro i _
  rw [term,vacuum,vacuum]
  split
  · rfl
  rename_i h
  split
  · rename_i a
    split
    · rename_i b
      have k := a i
      have u := b i
      cases v : x i <;> cases w : y i <;> simp [turn,v,w] at k u h
    · ring
  · ring

theorem first (i j : I) (h : i<j) (t : ℝ) :
    matchgate (gate i j false t (vacuum I)) := preserve ground h false t

#print axioms mixed
#print axioms preserve
#print axioms ground
end Gate165
