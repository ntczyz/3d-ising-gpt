import Gate165Frame
open Finset Classical
open scoped BigOperators
noncomputable section
namespace Grid165
open Gate165
variable {B V : Type} [Fintype B] [Fintype V] [DecidableEq V]
abbrev Film (B V : Type) := Bool → (B × Port ≃ V)
variable (g : Film B V)

def place : Layout (Bool × B) V := fun u i => g u.1 (u.2,i)
def side (p : Messages (Bool × B)) (d : Bool) (v : V) :=
  let a := (g d).symm v
  p (d,a.1) a.2
def transmit (z : State V) : Messages (Bool × B) := fun b i => z (place g b i)

theorem side_read (p : Messages (Bool × B)) (d : Bool) (b : B) (i : Port) :
    side g p d (g d (b,i))=p (d,b) i := by simp [side]

theorem back_read (z : State V) (d : Bool) : side g (transmit g z) d=z := by
  funext v
  simp [side,transmit,place]

theorem layer (p : Messages (Bool × B)) (d : Bool) (x : State V) :
    ∏ b,chi (p (d,b)) (x ∘ place g (d,b))=chi (side g p d) x := by
  simp only [chi,sign,occupied,prod_filter]
  rw [←Equiv.prod_comp (g d),Fintype.prod_prod_type]
  simp only [side_read,place,Function.comp_apply]

theorem same_side (p : Messages (Bool × B)) :
    consistent (place g) p ↔ side g p true=side g p false := by
  have h (x : State V) : boundary (place g) p x =
      chi (side g p true) x*chi (side g p false) x := by
    rw [boundary,Fintype.prod_prod_type,Fintype.prod_bool,layer,layer]
  constructor
  · intro q
    funext v
    let z : State V := fun i => decide (i=v)
    have t : occupied z={v} := by ext i; simp [occupied,z]
    have k := q z
    rw [h,chi,chi,t,sign,sign,prod_singleton,prod_singleton] at k
    cases u : side g p true v <;> cases w : side g p false v <;> norm_num [u,w,spin] at k ⊢
  · intro u x
    rw [h,u,chi,sign_sq]

theorem recover {p : Messages (Bool × B)} (q : consistent (place g) p) :
    transmit g (side g p false)=p := by
  funext u i
  obtain ⟨d,b⟩ := u
  cases d
  · exact side_read g p false b i
  · rw [←(same_side g p).mp q]
    exact side_read g p true b i

theorem glue (f : Bool × B → Cube) :
    contract (place g) f = ∑ z : State V,∏ b,f b (z ∘ place g b) := by
  rw [contract,←sum_filter]
  refine sum_bij' (fun p _ => side g p false) (fun z _ => transmit g z) ?_ ?_ ?_ ?_ ?_
  · exact fun _ _ => mem_univ _
  · intro z _
    simp only [mem_filter,mem_univ,true_and]
    exact (same_side g (transmit g z)).mpr ((back_read g z true).trans (back_read g z false).symm)
  · exact fun _ j => recover g (mem_filter.mp j).2
  · exact fun z _ => back_read g z false
  · intro p j
    have k := recover g (mem_filter.mp j).2
    change (∏ b,f b (p b))=∏ b,f b (transmit g (side g p false) b)
    rw [k]

#print axioms same_side
#print axioms glue
end Grid165
