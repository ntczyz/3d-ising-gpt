import Mathlib.Algebra.Group.Basic
import Mathlib.Data.List.Basic
import Mathlib.Algebra.BigOperators.Group.List

namespace StarExchange139

/-- The centre is 0. The three leaves are 1, 2, 3. -/
abbrev Site := Fin 4
abbrev State := Site × Site
abbrev Move := Site × Site

def sites : List Site := [0,1,2,3]
def adjacent (x y : Site) : Bool := (x == 0) != (y == 0)

/-- The two labels are retained, and the destination must be unoccupied. -/
def steps (s : State) : List (State × Move) :=
  ((sites.filter (fun x => adjacent s.1 x && x != s.2)).map
    (fun x => ((x,s.2),(s.1,x)))) ++
  ((sites.filter (fun y => adjacent s.2 y && y != s.1)).map
    (fun y => ((s.1,y),(s.2,y))))

def walks : ℕ → State → List (State × List Move)
  | 0, s => [(s,[])]
  | n+1, s => (steps s).bind fun step =>
      (walks n step.1).map fun tail => (tail.1, step.2 :: tail.2)

/-- Start from the centre and a marked leaf. Count paths with exchanged labels. -/
def exchanges (n : ℕ) (a : Site) : List (List Move) :=
  (((walks n (0,a)).filter fun x => x.1 == (a,0)).map Prod.snd)

def orientations (a b c : Site) : List (List Move) :=
  [[(0,b),(a,0),(0,c),(b,0),(0,a),(c,0)],
   [(0,c),(a,0),(0,b),(c,0),(0,a),(b,0)]]

/-- The full labeled walk enumeration yields precisely these two orders
for each of the three possible initial (centre, leaf) edges. -/
theorem all_exchanges :
    exchanges 6 1 = orientations 1 2 3 ∧
    exchanges 6 2 = orientations 2 1 3 ∧
    exchanges 6 3 = orientations 3 1 2 := by decide

theorem before_six :
    ((List.range 6).all fun n => ([1,2,3] : List Site).all
      fun a => (exchanges n a).isEmpty) = true := by decide

/-- Each undirected edge is used in each direction exactly once. -/
def balanced (moves : List Move) : Bool :=
  ([1,2,3] : List Site).all fun x =>
    (moves.count (0,x) == 1) && (moves.count (x,0) == 1)

theorem count_and_balance :
    let paths := ([1,2,3] : List Site).bind (exchanges 6)
    paths.length = 6 ∧ paths.all balanced = true := by decide

/-- A reciprocal edge phase is a group element on a forward edge and its
inverse on the oppositely oriented edge. The unsigned exchange holonomy is 1. -/
theorem exchange_phase {G : Type*} [CommGroup G] (a b c : G) :
    b*a⁻¹*c*b⁻¹*a*c⁻¹ = 1 := by
  calc
    _ = (a*a⁻¹)*(b*b⁻¹)*(c*c⁻¹) := by ac_rfl
    _ = 1 := by simp

def phase {G : Type*} [CommGroup G] (p : Site → G) (moves : List Move) : G :=
  (moves.map (fun e => if e.1 = 0 then p e.2 else (p e.1)⁻¹)).prod

/-- The sign of the unique relabeling when the initial unordered pair is
recovered; 0 marks an open path. -/
def labelSign (s e : State) : ℤ :=
  if s = e then 1 else if (s.2,s.1) = e then -1 else 0

theorem exchange_signs :
    ([1,2,3] : List Site).all (fun a => labelSign (0,a) (a,0) == -1) = true := by
  decide

theorem phase_of_orientation {G : Type*} [CommGroup G] (p : Site → G)
    (a b c : Site) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    ((orientations a b c).map (phase p)) = [1,1] := by
  simp only [orientations, phase, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, if_pos rfl, if_neg ha, if_neg hb, if_neg hc, mul_one]
  simpa only [← mul_assoc] using
    congrArg₂ List.cons (exchange_phase (p a) (p b) (p c))
      (congrArg (fun x : G => [x]) (exchange_phase (p a) (p c) (p b)))

#print axioms all_exchanges
#print axioms before_six
#print axioms count_and_balance
#print axioms exchange_signs
#print axioms phase_of_orientation

end StarExchange139
