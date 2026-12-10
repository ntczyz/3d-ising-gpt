import Mathlib.Data.List.Basic
import Mathlib.Algebra.BigOperators.Group.List
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

namespace EightStar140

abbrev Site := ℤ × ℤ
abbrev Support := List Site

def directions : List Site := [(1,0),(-1,0),(0,1),(0,-1)]
def plus (p d : Site) : Site := (p.1+d.1,p.2+d.2)
def nbr (p : Site) := directions.map (plus p)
def origin : Site := (0,0)
def cap (missing : Site) : Support := origin :: directions.erase missing
def isCenter (s : Support) (p : Site) : Bool :=
  ((nbr p).filter (fun v => s.contains v)).length == 3
def center (s : Support) := s.find? (isCenter s)
def horizontalArms (s : Support) (p : Site) : ℕ :=
  (([(1,0),(-1,0)] : List Site).filter (fun d => s.contains (plus p d))).length

/-- Exactly one of the four labeled occupied sites hops to an empty nearest neighbor.
The value attached to the move records whether the physical bond is horizontal. -/
def hops (s : Support) : List (Support × ℕ) := s.bind fun p =>
  (directions.filter (fun d => !(s.contains (plus p d)))).map fun d =>
    ((plus p d) :: s.erase p, if d.2 == 0 then 1 else 0)

/-- Entries (same original cap, same original centre, horizontal bond count).
The count includes both three-bond end caps as well as the two walks. -/
def endings (s : Support) : List (Bool × Bool × ℕ) :=
  (hops s).bind fun m => (hops m.1).filterMap fun f =>
    (center f.1).map fun p =>
      (f.1.all (fun v => s.contains v), p == origin,
       horizontalArms s origin + m.2 + f.2 + horizontalArms f.1 p)

def summary (d : Site) : List ℕ :=
  let events := endings (cap d)
  [events.length, (events.filter (fun e => e.1)).length,
   (events.filter (fun e => !e.1 && e.2.1)).length,
   (events.filter (fun e => !e.2.1)).length]

set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

theorem rooted_classes :
    directions.map summary = List.replicate 4 [17,10,5,2] := by decide

def firstHopReturns (d : Site) : List ℕ :=
  let counts := (hops (cap d)).map fun m =>
    ((hops m.1).filter (fun f => (center f.1).isSome)).length
  (List.range 5).map (fun n => counts.count n)

theorem midpoint_multiplicity :
    directions.map firstHopReturns = List.replicate 4 [0,5,4,0,1] := by decide

def axisCounts : List ℕ :=
  let events := directions.bind fun d => endings (cap d)
  (List.range 9).map fun k => (events.filter (fun e => e.2.2 == k)).length

theorem axis_table : axisCounts = [0,0,8,0,52,0,8,0,0] := by decide

theorem colored_principal_part (x y : ℚ) :
    (-1/2:ℚ)^2*(8*x^2*y^6+52*x^4*y^4+8*x^6*y^2) =
      2*x^2*y^6+13*x^4*y^4+2*x^6*y^2 := by ring

theorem normalized_coefficients :
    (4:ℚ)*(-1/2)^2*17=17 ∧ (17:ℚ)/((1-(-1))^3)=17/8 := by norm_num

/-- The actual second-order vacuum equation has a regular matching solution. -/
theorem matching_dressing {R : Type*} [Field R] (u : R) (h : 1-u ≠ 0) :
    (1-u^2)*(u/(1-u))^2 = u^2*(1+2*(u/(1-u))) := by
  field_simp
  ring

/-- At cubic order the final edge is singled out. Among the three choices,
    m leave two disjoint edges; the others leave a two-edge path. -/
def source {R : Type*} [Field R] (u m : R) : R :=
  let a := u/(1-u)
  u^2*(1+3*a+m*a^2+(3-m)*a*(1+2*a))

theorem cubic_weights {R : Type*} [Field R] (u : R) (h : 1-u ≠ 0) :
    source u 0 = u^2*(1+4*u+u^2)/(1-u)^2 ∧
    source u 2 = u^2*(1+u)^2/(1-u)^2 := by
  constructor <;> unfold source <;> field_simp <;> ring

theorem cubic_at_resonance :
    source (-1:ℚ) 0 = -1/2 ∧ source (-1:ℚ) 2 = 0 := by norm_num [source]

/-- For an interior insertion write (transverse degree, possible pole order).
Each insertion also introduces a single additional simple resolvent. -/
theorem insertion_budget (xs : List (ℕ × ℕ))
    (h : ∀ x ∈ xs, 1 ≤ x.1 ∧ x.2 ≤ x.1 - 5) :
    (xs.map (fun x => x.2+1)).sum ≤ (xs.map Prod.fst).sum ∧
    ((xs.map (fun x => x.2+1)).sum = (xs.map Prod.fst).sum →
      ∀ x ∈ xs, x.1 = 1) := by
  induction xs with
  | nil => simp
  | cons a tail ih =>
    have ha := h a (by simp)
    have ht : ∀ x ∈ tail, 1 ≤ x.1 ∧ x.2 ≤ x.1-5 := by
      intro x hx
      exact h x (List.mem_cons_of_mem a hx)
    obtain ⟨le, eq⟩ := ih ht
    have term : a.2+1 ≤ a.1 := by omega
    simp only [List.map_cons, List.sum_cons]
    constructor
    · omega
    · intro sat x hx
      rcases List.mem_cons.mp hx with hx | hx
      · subst x
        omega
      · exact eq (by omega) x hx

theorem log_product_strict (a b : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b)
    (h : 6 ≤ a+b) : (a-5)+(b-5) < a+b-5 := by omega

#print axioms rooted_classes
#print axioms midpoint_multiplicity
#print axioms axis_table
#print axioms colored_principal_part
#print axioms normalized_coefficients
#print axioms matching_dressing
#print axioms cubic_weights
#print axioms cubic_at_resonance
#print axioms insertion_budget
#print axioms log_product_strict
end EightStar140
