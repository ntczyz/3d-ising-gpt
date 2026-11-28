import Width34
import Mathlib.Tactic.NormNum
namespace Ports35
-- Column label: kind=false for parallel spins; ori=true denotes a simultaneous flip.
structure Col where
  kind : Bool
  ori : Bool
deriving DecidableEq, Repr
def sign (b : Bool) : ℝ := if b then -1 else 1
def chi (marked ori : Bool) : ℝ := if marked then sign ori else 1
def dist (a b : Col) : Nat :=
  if a.kind != b.kind then 1 else if a.ori == b.ori then 0 else 2
def V (q : ℝ) (a b : Bool) (m : Bool) :=
  if a==b then (1+sign m*q^2) else if m then 0 else 2*q
theorem longitudinal (q : ℝ) (a b y m : Bool) :
    q^(dist ⟨a,false⟩ ⟨b,y⟩)*chi m false +
    q^(dist ⟨a,true⟩ ⟨b,y⟩)*chi m true = V q a b m * chi m y := by
  cases a <;> cases b <;> cases y <;> cases m <;> norm_num [dist, V, chi,sign] <;> ring
theorem same_seam (q : ℝ) (a x y m n : Bool) :
    q^(dist ⟨a,x⟩ ⟨a,y⟩) * chi m x * chi n y =
    ((1+q^2)/2) * chi m x * chi n y + ((1-q^2)/2)*chi (!m) x * chi (!n) y := by
  cases a <;> cases x <;> cases y <;> cases m <;> cases n <;> norm_num [dist,chi,sign] <;> ring
theorem other_seam (q : ℝ) (a x y : Bool) : q^(dist ⟨a,x⟩ ⟨!a,y⟩)=q := by
  cases a <;> simp [dist]
def step (a : Bool) (n : ℤ) : ℤ := if n % 2 = (if a then 1 else 0) then n+1 else n-1
theorem twice (a : Bool) (n : ℤ) : step a (step a n)=n := by
  cases a <;> simp only [step, Bool.false_eq_true, if_false, if_true] <;> split <;> split <;> omega
def act (n : ℤ) (a : Col) := if a.ori then step a.kind n else n
def walk (s : List Col) (n : ℤ) := s.foldl act n
theorem marker_pair (a m k : Bool) (n : ℤ) :
    act (act n ⟨a,m⟩) ⟨a,k⟩ = act (act n ⟨a,!m⟩) ⟨a,!k⟩ := by
  cases m <;> cases k <;> simp [act,twice]
theorem seam_anywhere (p s : List Col) (a m k : Bool) (n : ℤ) :
    walk (p++[⟨a,m⟩,⟨a,k⟩]++s) n = walk (p++[⟨a,!m⟩,⟨a,!k⟩]++s) n := by
  simp only [walk,List.foldl_append,List.foldl_cons,List.foldl_nil,marker_pair a m k]
theorem unmarked_anywhere (p s : List Col) (a b : Bool) (n : ℤ) :
    walk (p++[⟨a,false⟩]++s) n = walk (p++[⟨b,false⟩]++s) n := by
  simp [walk,act,List.foldl_append]
theorem swapped (a : Bool) (n : ℤ) : step (!a) (-n) = -(step a n) := by
  cases a <;> simp only [step,Bool.not_false,Bool.not_true,Bool.false_eq_true,if_false,if_true] <;> split <;> split <;> omega
theorem checker (s : List Col) (n : ℤ) :
    walk (s.map (fun a => ⟨!a.kind,a.ori⟩)) (-n) = -(walk s n) := by
  induction s generalizing n with
  | nil => simp [walk]
  | cons a s ih =>
    simp only [walk,List.map_cons,List.foldl_cons]
    cases a with
    | mk k m =>
      cases m
      · exact ih n
      · change walk _ (step (!k) (-n)) = -(walk s (step k n))
        rw [swapped,ih]
-- Finite Fourier check on the actual prior four-tuples. For a given column
-- type pattern and set of marked positions, take its freely symmetrized character.
def kind5 (x j : Nat) := x.testBit (2*j) != x.testBit (2*j+1)
def empty5 (t m : Nat) := (walk ((List.range 5).map (fun j => ⟨t.testBit j,m.testBit j⟩)) 0 == 0)
def raw5 (t m x : Nat) : Int :=
  if (List.range 5).all (fun j => kind5 x j == t.testBit j) then
    if ((List.range 5).filter (fun j => m.testBit j && x.testBit (2*j))).length%2==0 then 1 else -1
  else 0
def sym5 (t m x : Nat) : Int := ([false,true].bind fun a => [false,true].bind fun b =>
  let y := Pair32.transf 5 x a b
  [raw5 t m y,raw5 t m (1023-y)]).sum
def allTen := (List.range 32).all fun t => (List.range 32).all fun m =>
  !empty5 t m || Width34.rows.all (fun r => sym5 t m r[0]! - sym5 t m r[1]! -
    sym5 t m r[2]! + sym5 t m r[3]! == 0)
theorem all_ten : allTen=true := by native_decide
end Ports35

