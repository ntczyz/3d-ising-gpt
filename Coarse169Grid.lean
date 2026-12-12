import Gate165Grid
open Grid165 Finset Classical
open scoped BigOperators
namespace Coarse169
variable {I J H : Type}

def A (v : Site I J H) := v.1
def B (e : Motion I J H) (v : Site I J H) := translated e true v.2 v.1
def odd (i : Axis) (v : Site I J H) : Bool :=
  match i with
  | .x => v.2.1
  | .y => v.2.2.1
  | .z => v.2.2.2

def step (e : Motion I J H) (i : Axis) : Cell I J H → Cell I J H :=
  match i with
  | .x => fun a => (e.u a.1,a.2)
  | .y => fun a => (a.1,e.v a.2.1,a.2.2)
  | .z => fun a => (a.1,a.2.1,e.w a.2.2)

theorem changeA (e : Motion I J H) (i : Axis) (v : Site I J H) :
    A (advance e i v) = if odd i v then step e i (A v) else A v := by
  obtain ⟨r,x,y,z⟩ := v
  cases i <;> cases x <;> cases y <;> cases z <;> rfl

theorem changeB (e : Motion I J H) (i : Axis) (v : Site I J H) :
    B e (advance e i v) = if odd i v then B e v else step e i (B e v) := by
  obtain ⟨r,x,y,z⟩ := v
  cases i <;> cases x <;> cases y <;> cases z <;> rfl

def transverse (i : Axis) (v : Site I J H) : Side :=
  match i with
  | .x => v.2.2
  | .y => (v.2.1,v.2.2.2)
  | .z => (v.2.1,v.2.2.1)

/-- The second coordinate is the coarse cell whose outgoing edge is traversed.
    True indexes A steps and false indexes B steps. -/
def starts (e : Motion I J H) (i : Axis) : (Bool × Cell I J H × Side) ≃ Site I J H where
  toFun p :=
    let w := atFace i p.1 p.2.2
    (if p.1 then p.2.1 else translated (unshift e) true w p.2.1,w)
  invFun v := (odd i v,if odd i v then A v else B e v,transverse i v)
  left_inv := by
    rintro ⟨d,a,s⟩
    cases d <;> cases i <;>
      simp [A,B,odd,transverse,atFace,translated,unshift,lift_inv']
  right_inv := by
    rintro ⟨r,x,y,z⟩
    cases i <;> cases x <;> cases y <;> cases z <;>
      simp [A,B,odd,transverse,atFace,translated,unshift,lift_inv]

theorem startsOdd (e : Motion I J H) (i : Axis) (d : Bool) (a : Cell I J H) (s : Side) :
    odd i (starts e i (d,a,s)) = d := by
  cases i <;> rfl

theorem startsA (e : Motion I J H) (i : Axis) (a : Cell I J H) (s : Side) :
    A (starts e i (true,a,s)) = a := rfl

theorem startsB (e : Motion I J H) (i : Axis) (a : Cell I J H) (s : Side) :
    B e (starts e i (false,a,s)) = a := by
  simp [B,starts,translated,unshift,lift_inv']

def four (e : Motion I J H) (i : Axis) (d : Bool) (a : Cell I J H) :
    Side ≃ {v : Site I J H // odd i v=d ∧ (if d then A v else B e v)=a} where
  toFun s := ⟨starts e i (d,a,s),startsOdd e i d a s,by
    cases d
    · exact startsB e i a s
    · exact startsA e i a s⟩
  invFun v := ((starts e i).symm v.1).2.2
  left_inv s := congrArg (fun p : Bool × Cell I J H × Side => p.2.2)
    ((starts e i).symm_apply_apply (d,a,s))
  right_inv := by
    rintro ⟨v,q,g⟩
    apply Subtype.ext
    subst d
    subst a
    exact (starts e i).apply_symm_apply v

variable [Fintype I] [Fintype J] [Fintype H]

theorem four_card (e : Motion I J H) (i : Axis) (d : Bool) (a : Cell I J H) :
    Fintype.card {v : Site I J H // odd i v=d ∧ (if d then A v else B e v)=a} = 4 := by
  rw [←Fintype.card_congr (four e i d a)]
  simp [Side]

theorem prod_starts (e : Motion I J H) (i : Axis) (f : Site I J H → ℝ) :
    (∏ v,f v) =
      (∏ a,∏ s,f (starts e i (true,a,s))) * (∏ a,∏ s,f (starts e i (false,a,s))) := by
  rw [←Equiv.prod_comp (starts e i),Fintype.prod_prod_type,Fintype.prod_bool]
  simp only [Fintype.prod_prod_type]

#print axioms changeA
#print axioms changeB
#print axioms starts
#print axioms four_card
#print axioms prod_starts
end Coarse169
