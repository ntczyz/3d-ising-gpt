import Mathlib.Data.Nat.Bitwise
/-! Direct kernel reductions on the 8^3 torus. The six entries of a stencil
use index x+8*y+64*z. The missing pair is in coordinate class 111.
A^3 at one point consists of all ±1 steps followed by ±2 steps. -/
namespace OctetCheck193
set_option maxHeartbeats 8000000
set_option maxRecDepth 8192

def inc (a i k : Nat) := i - (i/a%8)*a + ((i/a+k)%8)*a
def jumps (i k : Nat) : List Nat :=
  [inc 1 i k,inc 1 i (8-k),inc 8 i k,inc 8 i (8-k),inc 64 i k,inc 64 i (8-k)]
def mask (w : List Nat) := w.foldl (fun s i => s ^^^ (1 <<< i)) 0
def syn (v : Nat) := mask ((jumps v 1).bind (fun t => jumps t 2))
def syndrome (s : List Nat) := s.foldl (fun t i => t ^^^ syn i) 0
def at111 (i : Nat) := 73+2*(i%4)+16*(i/4%4)+128*(i/16)
def cols := (List.range 64).map fun i => syn (at111 i)
def pairs : List Nat → List Nat
  | [] => []
  | h::t => (t.map fun a => h ^^^ a) ++ pairs t

def marks : List (List Nat) := [
  [64,192,320,8,392,464],[64,192,8,264,80,208],[64,192,8,264,336,464],
  [64,192,136,184,129,135],[64,192,136,184,131,133],[64,192,136,129,190,183],
  [64,192,392,440,387,389],[64,192,392,385,446,439],[64,192,408,424,387,389],
  [64,192,145,138,190,183],[64,192,401,394,446,439],[64,8,136,17,145,82],
  [64,8,208,145,158,167],[64,8,129,17,138,82],[64,8,273,210,158,167],
  [64,264,392,368,322,326]]
def hits (i : Nat) :=
  let t := syndrome (marks.get! i)
  (pairs cols).count t

theorem table : (List.range 16).map hits =
    [0,0,0,0,0,1,0,0,0,0,0,1,0,0,0,0] := by decide

theorem positives :
    syndrome ((marks.get! 5) ++ [127,255])=0 ∧
    syndrome ((marks.get! 11) ++ [89,79])=0 := by decide

def line (y z : Nat) := [0,2,4,6].map (fun x => x+8*y+64*z)
def odds : List Nat := [1,3,5,7]
theorem lines : (odds.all fun y => odds.all fun z =>
    syndrome (line 0 0 ++ line y z) != 0) = true := by decide

#print axioms table
#print axioms positives
#print axioms lines
end OctetCheck193
