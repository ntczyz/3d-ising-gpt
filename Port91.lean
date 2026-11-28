import Count59
namespace Port91

def tripleIndex (N i j k : Nat) : Nat :=
  let lo := min i (min j k)
  let hi := max i (max j k)
  (lo*N + (i+j+k-lo-hi))*N+hi

-- On the plane x+y+z=h a vertex is encoded by i=x*(d+1)+y.
def neighbors (d h i : Nat) : List Nat :=
  let B := d+1
  let x := i/B
  let y := i%B
  (if x<d then [i+B] else []) ++ (if y<d then [i+1] else []) ++
    (if h-x-y<d then [i] else [])

def step (d h : Nat) (old : Array Nat) : Array Nat := Id.run do
  let N := (d+1)^2
  let mut fresh := Array.mkArray (N^3) 0
  for ix in [:old.size] do
    let n := old[ix]!
    if n>0 then
      let i := ix/(N*N)
      let j := (ix/N)%N
      let k := ix%N
      for p in neighbors d h i do
        for q in neighbors d h j do
          for r in neighbors d h k do
            if p != q && q != r && p != r then
              let key := tripleIndex N p q r
              fresh := fresh.set! key (fresh[key]!+n)
  return fresh

def count (d : Nat) : Nat := Id.run do
  let B := d+1
  let N := B^2
  let mut table := (Array.mkArray (N^3) 0).set! (tripleIndex N 0 1 B) 1
  for k in [:3*d-2] do
    table := step d (k+1) table
  return table[tripleIndex N (d*B+d) (d*B+d-1) ((d-1)*B+d)]!

theorem counts : (List.range 4).map (fun i => count (i+1)) =
    [2,1440,5039744,30456915312] := by native_decide

-- The diagonal and off-diagonal single-path counts for d=1,2,3,4.
-- In the first case the diagonal port difference has a negative coordinate.
def off (d : Nat) :=
  (3*d-2).factorial/(d.factorial*(d-1).factorial^2)
def diag (d : Nat) :=
  if d<2 then 0 else (3*d-2).factorial/((d-2).factorial*d.factorial^2)

theorem port_entries : (List.range 4).map (fun i => (diag (i+1),off (i+1))) =
    [(0,1),(6,12),(140,210),(3150,4200)] := by native_decide

theorem endpoint_obstruction (A B C : ℝ) :
    ¬ (∀ d : Nat, 1≤d → d≤4 →
      A*(diag d:ℝ)^3+B*(diag d:ℝ)*(off d:ℝ)^2+C*(off d:ℝ)^3=(count d:ℝ)) := by
  intro hyp
  have h1 := hyp 1 (by decide) (by decide)
  have h2 := hyp 2 (by decide) (by decide)
  have h3 := hyp 3 (by decide) (by decide)
  have h4 := hyp 4 (by decide) (by decide)
  have h : count 1 = 2 ∧ count 2 = 1440 ∧ count 3 = 5039744 ∧ count 4 = 30456915312 := by native_decide
  rcases h with ⟨p,q,r,s⟩
  rw [p] at h1
  rw [q] at h2
  rw [r] at h3
  rw [s] at h4
  norm_num [diag,off,Nat.factorial] at h1 h2 h3 h4
  linarith
end Port91

namespace Port91
-- Here base 8 encodes an actual (x,y,z) vertex as 64x+8y+z.
def stride : Nat → Nat
  | 0 => 64
  | 1 => 8
  | _ => 1
def vertices (p : Nat) : List Nat → List Nat
  | [] => [p]
  | i::is => p :: vertices (p+stride i) is
def edges (p : Nat) : List Nat → List Nat
  | [] => []
  | i::is => (3*p+i) :: edges (p+stride i) is
def systems : List (List (List Nat)) := [
  [[1,1,2,2],[2,0,2,0],[0,0,1,1]],
  [[1,1,2,2],[2,2,0,0],[0,0,1,1]],
  [[1,1,2,2],[2,2,0,0],[0,1,0,1]],
  [[2,1,2,1],[0,0,2,2],[1,1,0,0]],
  [[2,2,1,1],[0,0,2,2],[1,1,0,0]],
  [[1,1,2,2],[2,0,0,1],[0,2,1,0]]]
def paths (w : List (List Nat)) := List.zipWith vertices [64,8,1] w
def allEdges (i : Nat) :=
  (List.zipWith edges [64,8,1] (systems.get! i)).join

theorem disjoint_witness :
    systems.all (fun w => (paths w).join.eraseDups.length == 15) = true ∧
    systems.map (fun w => (paths w).map List.getLast!) =
      [[82,138,145],[82,138,145],[82,138,145],[82,138,145],[82,138,145],[82,145,138]] := by
  native_decide

theorem balanced :
    ([0,2,4].bind allEdges).mergeSort (· ≤ ·) =
      ([1,3,5].bind allEdges).mergeSort (· ≤ ·) := by native_decide

theorem parity_incompatible {F : Type*} [Field F] [CharZero F] (t : F)
    (h : t≠0) : t*t*t ≠ t*t*(-t) := by
  intro eq
  have doubled : (2:F)*(t*t*t)=0 := by linear_combination eq
  exact (mul_ne_zero (by norm_num) (mul_ne_zero (mul_ne_zero h h) h)) doubled
end Port91
