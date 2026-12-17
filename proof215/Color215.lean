import Kernel202
namespace Colors215
open Finset
open scoped Classical
noncomputable section
variable {V E : Type*}

def lock (pins : Finset V) (c : V→Bool) := ∀ i∈pins,c i=true
def tie (L R : E→V) (F : Finset E) (c : V→Bool) := ∀ e∈F,c (L e)=c (R e)
def good (L R : E→V) (pins : Finset V) (F : Finset E) (c : V→Bool) :=
  lock pins c ∧ tie L R F c
def sgn (b : Bool) : ℝ := if b then 1 else -1
def flip (s c : V→Bool) := fun v => if s v then c v else !(c v)
def wired (L R : E→V) (pins : Finset V) (F : Finset E) (i : V) :=
  ∀ c,good L R pins F c → c i=true

theorem flip_flip (s c : V→Bool) : flip s (flip s c) = c := by
  funext i
  cases h : s i <;> simp [flip,h]

variable (L R : E→V) (pins : Finset V) (F : Finset E)
theorem flip_allowed (s c : V→Bool) (e : good L R pins F s) :
    good L R pins F (flip s c) ↔ good L R pins F c := by
  have f (b : V→Bool) (h : good L R pins F b) : good L R pins F (flip s b) := by
    constructor
    · intro i hi
      simp [flip,e.1 i hi,h.1 i hi]
    · intro j hj
      simp only [flip,e.2 j hj,h.2 j hj]
  exact ⟨fun h => by simpa only [flip_flip] using f _ h, f _⟩

variable [Fintype V] [DecidableEq V]
def bias (i : V) : ℝ := ∑ c : V→Bool, if good L R pins F c then sgn (c i) else 0

theorem free_cancel (i : V) (s : V→Bool) (e : good L R pins F s) (h : s i = false) :
    bias L R pins F i = 0 := by
  let f := fun c : V→Bool => if good L R pins F c then sgn (c i) else 0
  let w : Equiv.Perm (V→Bool) := Function.Involutive.toPerm (flip s) (flip_flip s)
  have m (c : V→Bool) : f (w c) = -f c := by
    change f (flip s c) = -f c
    dsimp only [f]
    rw [flip_allowed L R pins F s c e]
    by_cases v : good L R pins F c
    · rw [if_pos v,if_pos v]
      cases t : c i <;> simp [sgn,flip,h,t]
    · simp [v]
  have g := Equiv.sum_comp w f
  simp_rw [m,sum_neg_distrib] at g
  change (∑ c,f c) = 0
  linarith

theorem bias_value (i : V) :
    bias L R pins F i = if wired L R pins F i then
      (∑ c : V→Bool,if good L R pins F c then (1:ℝ) else 0) else 0 := by
  by_cases a : wired L R pins F i
  · rw [if_pos a,bias]
    apply sum_congr rfl
    intro c _
    by_cases b : good L R pins F c
    · simp [b,a c b,sgn]
    · simp [b]
  · rw [if_neg a]
    unfold wired at a
    push_neg at a
    obtain ⟨s,e,h⟩ := a
    exact free_cancel L R pins F i s e (by cases v : s i <;> simp_all)

#print axioms flip_flip
#print axioms flip_allowed
#print axioms free_cancel
#print axioms bias_value
end
end Colors215
