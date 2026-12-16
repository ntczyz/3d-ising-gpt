import Mathlib.Data.Nat.Bitwise
/-! Local cubic paths. A path is represented by the mask of its unoriented
bonds together with n_x + 16*n_y + 256*n_z. Concatenation rejects an edge
used twice. Repeated pair decompositions are identified by the same mask. -/
namespace Paths193
set_option maxHeartbeats 38000000
set_option maxRecDepth 32000
abbrev Trace := Nat × Nat
def O : Nat := 3+8*3+64*3
def near (u : Nat) : List Nat := [u+1,u-1,u+8,u-8,u+64,u-64]
def arms := near O
def edge (u v : Nat) : Trace :=
  let d := max u v - min u v
  let i := if d=1 then 0 else if d=8 then 1 else 2
  (1 <<< (3*min u v+i), 1 <<< (4*i))
def link (xs ys : List Trace) : List Trace :=
   xs.bind (fun a => (ys.filter (fun b => (a.1 &&& b.1) == 0)).map
      (fun b => (a.1+b.1,a.2+b.2)))

def path : Nat → Nat → Nat → List Trace
  | 0,u,v => if u=v then [(0,0)] else []
  | 1,u,v => if (near u).contains v then [edge u v] else []
  | k+2,u,v => (near u).bind (fun w => link [edge u w] (path (k+1) w v))

def pick : List Nat → List (Nat × List Nat)
  | [] => []
  | h::t => (h,t)::(pick t).map (fun p => (p.1,h::p.2))
def pair : List Nat → List (Nat × Nat × List Nat)
  | [] => []
  | h::t => (pick t).map (fun p => (h,p.1,p.2)) ++
     (pair t).map (fun p => (p.1,p.2.1,h::p.2.2))

def four : List Nat → List Trace
  | [a,b,c,d] => link (path 2 a b) (path 2 c d) ++
                 link (path 2 a c) (path 2 b d) ++
                 link (path 2 a d) (path 2 b c)
  | _ => []

def single : List Trace :=
  (pair arms).bind (fun p => link (path 4 p.1 p.2.1) (four p.2.2))
def direct : List Nat → List Nat → List Trace
  | [],v => if v.isEmpty then [(0,0)] else []
  | h::t,v => (pick v).bind (fun p => if (near h).contains p.1 then
       link [edge h p.1] (direct t p.2) else [])
def cross (s t : List Nat) : List Trace :=
  (pick s).bind (fun p => (pick t).bind (fun q =>
    let M := direct p.2 q.2
    if M.isEmpty then [] else link M (path 3 p.1 q.1)))
def internal (s t : List Nat) : List Trace :=
  (pair s).bind (fun p => (pair t).bind (fun q =>
    let M := direct p.2.2 q.2.2
    if M.isEmpty then [] else link M (link (path 2 p.1 p.2.1) (path 2 q.1 q.2.1))))
def double := cross arms (near (O+1)) ++ internal arms (near (O+1))
def radial := cross arms [O+2,O-2,O+16,O-16,O+128,O-128]

-- Splitting by a hash only accelerates deduplication; equality still
-- compares the full graph, even in the presence of a collision.
def dedup : Nat → List Trace → List Trace
  | 0,xs => xs.eraseDups
  | k+1,xs =>
    if xs.isEmpty then [] else
    dedup k (xs.filter fun x => !((x.1%1021).testBit k)) ++
    dedup k (xs.filter fun x => (x.1%1021).testBit k)

def label (x y z : Nat) := x+16*y+256*z
def two := (double.eraseDups.map Prod.snd)
def one := (dedup 8 single).map Prod.snd
def rays := radial.eraseDups.map Prod.snd
def mix := [label 4 2 2,label 2 4 2,label 2 2 4]

theorem long_radial : rays.length=24 ∧ mix.map (fun x => rays.count x) =
    [8,8,8] := by decide

theorem double_star : two.length=118 ∧
    [label 4 0 4,label 4 4 0,label 4 2 2,label 6 0 2,label 6 2 0].map
    (fun x => two.count x)=[9,9,64,18,18] := by decide

theorem single_star : one.length=948 ∧ mix.map (fun x => one.count x) =
   [316,316,316] := by decide

#print axioms long_radial
#print axioms double_star
#print axioms single_star
end Paths193
