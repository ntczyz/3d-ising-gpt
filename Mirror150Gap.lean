import Mathlib.Tactic.NormNum

/-! Exact traces on P_n × C_m. Each aligned bond contributes 3,
each opposite bond 1, so K = (log 3)/2. Horizontal weights are assigned
to the arrival layer. All entries and traces are integers. -/
namespace Mirror150Gap
abbrev Table := Array ℤ

def same (x i y j : ℕ) : ℕ :=
  if (x >>> i) % 2 = (y >>> j) % 2 then 1 else 0

def weight (n x y : ℕ) : ℤ :=
  3 ^ (((List.range n).map fun i => same x i y i).foldl (· + ·) 0 +
       ((List.range (n-1)).map fun i => same y i y (i+1)).foldl (· + ·) 0)

def tab (s : ℕ) (f : ℕ → ℕ → ℤ) : Table :=
  ((List.range s).bind fun x => (List.range s).map (f x)).toArray

def mul (s : ℕ) (A B : Table) : Table :=
  tab s fun x y => (List.range s).foldl
    (fun a z => a + A[x*s+z]! * B[z*s+y]!) 0

def powers (s m : ℕ) (C : Table) : Array Table :=
  (List.range m).foldl (fun P i => P.push (mul s P[i]! C))
    #[tab s fun i j => if i=j then 1 else 0]

def mark (a : List ℕ) (x : ℕ) : ℤ :=
  (a.map fun i => if (x >>> i)%2 = 0 then (1 : ℤ) else -1).foldl (· * ·) 1

def trace (s : ℕ) (A B : Table) (a b : List ℕ) : ℤ :=
  (List.range s).foldl (fun v x =>
    v + (List.range s).foldl (fun u y =>
      u + mark b x * A[x*s+y]! * mark a y * B[y*s+x]!) 0) 0

def triplet (n m d : ℕ) (a b : List ℕ) : List ℤ :=
  let s := 2^n
  let P := powers s m (tab s (weight n))
  [d,d+2,d+4].map fun k => trace s P[k]! P[m-k]! a b

def decreasingConcave : List ℤ → Bool
  | [u,v,w] => decide (0<w ∧ w<v ∧ v<u ∧ u+w<2*v)
  | _ => false

theorem endpoints : decreasingConcave (triplet 3 12 0 [0] [2]) = true := by
  native_decide
theorem separated : decreasingConcave (triplet 4 24 1 [0] [3]) = true := by
  native_decide
theorem endBonds : decreasingConcave (triplet 6 14 0 [0,1] [4,5]) = true := by
  native_decide

#print axioms endpoints
#print axioms separated
#print axioms endBonds
#eval triplet 3 12 0 [0] [2]
#eval triplet 4 24 1 [0] [3]
#eval triplet 6 14 0 [0,1] [4,5]

end Mirror150Gap
