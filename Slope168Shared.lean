import Slope168Sparse
open Gate165 Grid165 Grid166 Grid167 Hyper167 Finset Real Classical
open scoped BigOperators
noncomputable section
namespace Slope168

theorem shift_back (r : Tag) (a : Shift) : shift (code (r,a)) = a :=
  congrArg Prod.snd ((Equiv.ofBijective _ code_bij).symm_apply_apply (r,a))

theorem xbit : ∀ a : Shift,
    xor (code ((false,1),a) 0) (code ((false,1),a) 1) = a.2.2.2 := by decide

theorem active_x (x : State Port) (q : tag x = (false,1)) :
    charge (tag x) (shift x) = 4 * spin (xor (x 0) (x 1)) := by
  have e : code ((false,1),shift x)=x := by rw [←q,write_back]
  have d := xbit (shift x)
  rw [e] at d
  rw [q,d]
  simp (config := {decide := true}) [charge,h,mul_comm]

theorem silent (x : State Port) (q : tag x = (false,6)) :
    charge (tag x) (shift x) = 0 := by
  rw [q]
  simp (config := {decide := true}) [charge,h]

variable {B V : Type} [Fintype B] [Fintype V] [DecidableEq V]

def preimages (L : Layout B V) (r : B → Tag) :=
  univ.filter (fun x => read L x = r)

def shifts (L : Layout B V) (x : State V) := fun b => shift (x ∘ L b)
def state (g : Film B V) (r : Bool × B → Tag) (a : Bool × B → Shift) :=
  side g (lift r a) false

theorem inverse_side (g : Film B V) (r : Bool × B → Tag) {a : Bool × B → Shift}
    (ha : a ∈ matching (place g) r) :
    read (place g) (state g r a) = r ∧ shifts (place g) (state g r a) = a := by
  have e (b : Bool × B) : state g r a ∘ place g b = code (r b,a b) :=
    congrFun (recover g (mem_filter.mp ha).2) b
  constructor
  · exact funext (fun b => by rw [Grid167.read,e,read_back])
  · exact funext (fun b => by rw [shifts,e,shift_back])

theorem inverse_read (g : Film B V) (r : Bool × B → Tag) {x : State V}
    (hx : x ∈ preimages (place g) r) :
    shifts (place g) x ∈ matching (place g) r ∧ state g r (shifts (place g) x) = x := by
  have p : read (place g) x = r := (mem_filter.mp hx).2
  have e : lift r (shifts (place g) x) = transmit g x := by
    rw [←p]
    exact funext (fun b => write_back (x ∘ place g b))
  rw [state,matching,mem_filter,e,back_read]
  exact ⟨⟨by simp,(same_side g _).mpr ((back_read g x true).trans (back_read g x false).symm)⟩,rfl⟩

theorem shared (g : Film B V) (r : Bool × B → Tag) (K : ℝ) :
    columnZ K (place g) r =
      ∑ x ∈ preimages (place g) r,exp (K * ∑ b,charge (r b) (shifts (place g) x b)) := by
  apply sum_bij' (fun a _ => state g r a) (fun x _ => shifts (place g) x)
  · exact fun _ h => mem_filter.mpr ⟨mem_univ _,(inverse_side g r h).1⟩
  · exact fun _ h => (inverse_read g r h).1
  · exact fun _ h => (inverse_side g r h).2
  · exact fun _ h => (inverse_read g r h).2
  · intro a h
    rw [(inverse_side g r h).2]

def thin (A : Finset B) (b : B) : Tag := if b ∈ A then (false,1) else (false,6)

theorem thin_column (g : Film B V) (A : Finset (Bool × B)) (K : ℝ) :
    columnZ K (place g) (thin A) =
      ∑ x ∈ preimages (place g) (thin A),
        exp (4*K * ∑ b ∈ A,spin (xor (x (place g b 0)) (x (place g b 1)))) := by
  rw [shared]
  refine sum_congr rfl (fun x hx => ?_)
  have q (b : Bool × B) : tag (x ∘ place g b) = thin A b := congrFun (mem_filter.mp hx).2 b
  have e (b : Bool × B) : charge (thin A b) (shifts (place g) x b) =
      if b ∈ A then 4 * spin (xor (x (place g b 0)) (x (place g b 1))) else 0 := by
    rw [←q,shifts]
    split
    · rename_i hb
      exact active_x _ ((q b).trans (if_pos hb))
    · rename_i hb
      exact silent _ ((q b).trans (if_neg hb))
  simp only [e,←sum_filter,filter_mem_eq_inter,univ_inter,←mul_sum]
  congr 1
  ring

#print axioms active_x
#print axioms silent
#print axioms shared
#print axioms thin_column
end Slope168
