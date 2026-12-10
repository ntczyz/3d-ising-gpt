import Mathlib.Data.Matrix.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp

namespace BranchCheck144

/-- Exact coefficient of z² in the product of the physical layer
factors 1+z*spin, with no double selection of a layer. -/
def second : List ℤ → ℤ
  | [] => 0
  | s::ss => s*ss.sum+second ss

theorem two_inserts (ss : List ℤ) (spin : ∀ s∈ss, s^2=1) :
    ss.sum^2=(ss.length:ℤ)+2*second ss := by
  induction ss with
  | nil => simp [second]
  | cons s ss ih =>
    have one := spin s (by simp)
    have tail := ih (fun v hv => spin v (by simp [hv]))
    simp only [List.sum_cons,List.length_cons,Nat.cast_succ,second]
    nlinarith only [one,tail]

section Kernels
variable {I R : Type*} [Fintype I] [CommRing R]

def outer (a b : I → R) : Matrix I I R := fun i j => a i*b j
def bilinear (l : I → R) (a : Matrix I I R) (r : I → R) :=
  ∑ i, ∑ j, l i*a i j*r j

theorem split_rank_one (l a b r : I → R) :
    bilinear l (outer a b) r = (∑ i, l i*a i)*(∑ j, b j*r j) := by
  unfold bilinear outer
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun j _ => by ring)

structure Block (I R : Type*) where
  joint : Matrix I I R
  left : I → R
  right : I → R

def cov (b : Block I R) := b.joint-outer b.left b.right

variable [DecidableEq I]
def joint : List (Block I R) → Matrix I I R
  | [] => 1
  | b::bs => b.joint*joint bs
def connected : List (Block I R) → Matrix I I R
  | [] => 1
  | b::bs => cov b*connected bs

/-- Enumerate all positions of the first disconnected cut. Every earlier
block is centred; the suffix is the uncentred physical moment. -/
def cuts : List (Block I R) → Matrix I I R
  | [] => 0
  | b::bs => outer b.left b.right*joint bs + cov b*cuts bs

theorem all_lengths (bs : List (Block I R)) : joint bs=connected bs+cuts bs := by
  induction bs with
  | nil => simp [joint,connected,cuts]
  | cons b bs ih =>
    change b.joint*joint bs=cov b*connected bs+
      (outer b.left b.right*joint bs+cov b*cuts bs)
    calc
      _ = cov b*joint bs + outer b.left b.right*joint bs := by unfold cov; rw [sub_mul,sub_add_cancel]
      _ = _ := by
        have split : cov b*joint bs=cov b*connected bs+cov b*cuts bs := by
          rw [←mul_add,←ih]
        rw [split]
        abel

end Kernels

/-- Overlap on the time bonds of intervals (0,d) and (h,h+e). -/
def overlap (d e : ℕ) (h : ℤ) := max 0 (min (d:ℤ) (h+e)-max 0 h)

theorem enough_overlap (d e r : ℕ) (hr : 0<r) (hd : r≤d) (he : r≤e) (h : ℤ) :
    (r:ℤ)≤overlap d e h ↔ (r:ℤ)-e≤h ∧ h≤(d:ℤ)-r := by
  unfold overlap
  simp only [max_def,min_def]
  split_ifs <;> omega

theorem count_offsets (d e r : ℕ) (hd : r≤d) (he : r≤e) :
    (Finset.Icc ((r:ℤ)-e) ((d:ℤ)-r)).card = d+e-2*r+1 := by
  simp only [Int.card_Icc]
  have hlow : 2*r≤d+e := by omega
  have h : (d:ℤ)-r+1-(r-e) = ((d+e-2*r+1:ℕ):ℤ) := by
    push_cast [Nat.cast_sub hlow]
    omega
  rw [h]
  simp

theorem geometric_factor {R : Type*} [Field R] (x y : R)
    (hx : 1-x≠0) (hy : 1-y≠0) :
    1/((1-x)*(1-y))+x/((1-x)^2*(1-y))+y/((1-x)*(1-y)^2)
       =(1-x*y)/((1-x)^2*(1-y)^2) := by
  field_simp [hx,hy]
  ring

theorem touching_count (d e : ℕ) :
    (Finset.Icc (-(e:ℤ)) (d:ℤ)).card=d+e+1 := by
  simp only [Int.card_Icc]
  have h : (d:ℤ)+1-(-e) = ((d+e+1:ℕ):ℤ) := by push_cast; omega
  rw [h]
  exact Int.toNat_ofNat _

inductive Event | left | right | both
  deriving DecidableEq

def leftStep : Event → ℕ | .right => 0 | _ => 1
def rightStep : Event → ℕ | .left => 0 | _ => 1
def legal (es : List Event) :=
  (es.map leftStep).sum==2 && (es.map rightStep).sum==2

def sequences : ℕ → List (List Event)
  | 0 => [[]]
  | n+1 => let ss := sequences n
           ss.map (Event.left::·) ++ ss.map (Event.right::·) ++ ss.map (Event.both::·)

theorem enumerated (es : List Event) : es∈sequences es.length := by
  induction es with
  | nil => simp [sequences]
  | cons e es ih => cases e <;> simp [sequences,ih]

def weakOrders := ((List.range 5).bind sequences).filter legal

theorem all_weak_orders (es : List Event) (valid : legal es=true) : es∈weakOrders := by
  have bound (ss : List Event) : ss.length≤(ss.map leftStep).sum+(ss.map rightStep).sum := by
    induction ss with
    | nil => simp
    | cons e ss ih => cases e <;> simp [leftStep,rightStep] <;> omega
  have hx := bound es
  have hv := valid
  simp [legal] at hv
  apply List.mem_filter.mpr
  refine ⟨List.mem_bind.mpr ⟨es.length,?_,enumerated es⟩,valid⟩
  apply List.mem_range.mpr; omega

/-- The gaps between consecutive groups of coincident endpoints,
labelled by which two-point intervals are currently open. -/
def gaps (a b : ℕ) : List Event → List (Bool × Bool)
  | [] => []
  | [_] => []
  | e::t::rest =>
    let x:=a+leftStep e
    let y:=b+rightStep e
    (x==1,y==1)::gaps x y (t::rest)

def gapBounds (xs : List Event) := let g:=gaps 0 0 xs
  g.count (true,true)≤1 ∧ g.count (true,false)≤2 ∧
  g.count (false,true)≤2 ∧ g.count (false,false)≤1

instance (xs : List Event) : Decidable (gapBounds xs) := by unfold gapBounds; infer_instance

theorem thirteen : weakOrders.length=13 := by decide

theorem moving_line_simple (xs : List Event) (hx : legal xs=true) : gapBounds xs := by
  have h : weakOrders.all (fun es => decide (gapBounds es))=true := by decide
  exact of_decide_eq_true ((List.all_eq_true.mp h) xs (all_weak_orders xs hx))

#print axioms two_inserts
#print axioms split_rank_one
#print axioms all_lengths
#print axioms enough_overlap
#print axioms count_offsets
#print axioms geometric_factor
#print axioms moving_line_simple
end BranchCheck144
