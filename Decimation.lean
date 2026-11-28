import Lean

namespace Decimation

def bit (s i : Nat) := s / 2^i % 2
def ones (s : Nat) (indices : List Nat) :=
  (indices.map (bit s)).foldl (· + ·) 0
def prodN (xs : List Nat) := xs.foldl (· * ·) 1
def sumN (xs : List Nat) := xs.foldl (· + ·) 0

-- Walsh inversion for a six-neighbor star. Coordinates in a row are
-- the coefficients of F(0),...,F(3), with F(k)=F(6-k).
def coeff : Nat → List Int
  | 0 => [2,12,30,20]
  | 2 => [2,4,-2,-4]
  | 4 => [2,-4,-2,4]
  | 6 => [2,-12,30,-20]
  | _ => [0,0,0,0]

def sign (s mask : Nat) : Int :=
  if (ones s ((List.range 6).filter (fun i => bit mask i == 1))) % 2 == 0
  then 1 else -1

def inverseComponent (s k : Nat) : Int :=
  ((List.range 64).map fun mask =>
    sign s mask * ((coeff (ones mask (List.range 6))).getD k 0)).foldl (· + ·) 0

set_option maxRecDepth 20000
set_option maxHeartbeats 0

theorem walsh_reconstruct : (List.range 64).all (fun s =>
    (List.range 4).all fun k =>
      inverseComponent s k == (if min (ones s (List.range 6))
        (6 - ones s (List.range 6)) == k then 64 else 0)) = true := by decide

-- Open 3 by 3 by 3 box with heights -1,0,+1.
-- The mid-plane keeps corners and center, indexed lexicographically.
-- The two outer planes keep edge midpoints, indexed lexicographically.
def corners : List (Nat × Nat) := [(0,0),(0,2),(1,1),(2,0),(2,2)]
def sides : List (Nat × Nat) := [(0,1),(1,0),(1,2),(2,1)]
def dist (a b : Nat) := a-b + (b-a)
def adj (p : Nat × Nat) (ps : List (Nat × Nat)) :=
  (List.range ps.length).filter fun i =>
    let q := ps.getD i (0,0)
    dist p.1 q.1 + dist p.2 q.2 == 1

-- After summing one spin, with k of d neighbors positive; aligned bonds
-- have weight 2 and opposite bonds weight 1. Overall constants cancel.
def star (d k : Nat) := 2^k + 2^(d-k)

def outer (u m : Nat) := prodN ((List.range 5).map fun i =>
  let ns := adj (corners.getD i (0,0)) sides
  star (1 + ns.length) (bit m i + ones u ns))

def middle (u v m : Nat) := prodN ((List.range 4).map fun i =>
  let ns := adj (sides.getD i (0,0)) corners
  star (2 + ns.length) (bit u i + bit v i + ones m ns))

def boundaryWeight (u v : Nat) := sumN ((List.range 32).map fun m =>
  outer u m * middle u v m * outer v m)

-- Row certificates keep the largest individual kernel calculation small.
private def row (u : Nat) := (List.range 16).map fun v => boundaryWeight u v % 101
private def allRows := [row 0, row 1, row 2, row 3, row 4, row 5, row 6, row 7, row 8, row 9, row 10, row 11, row 12, row 13, row 14, row 15]
private theorem row0 : row 0 = [97, 52, 52, 6, 52, 6, 31, 63, 52, 31, 6, 63, 6, 63, 63, 10] := by decide
private theorem row1 : row 1 = [52, 35, 20, 11, 20, 11, 72, 27, 10, 3, 7, 4, 7, 4, 21, 63] := by decide
private theorem row2 : row 2 = [52, 20, 35, 11, 10, 7, 3, 4, 20, 72, 11, 27, 7, 21, 4, 63] := by decide
private theorem row3 : row 3 = [6, 11, 11, 76, 7, 18, 13, 11, 7, 13, 18, 11, 14, 7, 7, 6] := by decide
private theorem row4 : row 4 = [52, 20, 10, 7, 35, 11, 3, 4, 20, 72, 7, 21, 11, 27, 4, 63] := by decide
private theorem row5 : row 5 = [6, 11, 7, 18, 11, 76, 13, 11, 7, 13, 14, 7, 18, 11, 7, 6] := by decide
private theorem row6 : row 6 = [31, 72, 3, 13, 3, 13, 34, 3, 72, 96, 13, 72, 13, 72, 3, 31] := by decide
private theorem row7 : row 7 = [63, 27, 4, 11, 4, 11, 3, 35, 21, 72, 7, 20, 7, 20, 10, 52] := by decide
private theorem row8 : row 8 = [52, 10, 20, 7, 20, 7, 72, 21, 35, 3, 11, 4, 11, 4, 27, 63] := by decide
private theorem row9 : row 9 = [31, 3, 72, 13, 72, 13, 96, 72, 3, 34, 13, 3, 13, 3, 72, 31] := by decide
private theorem row10 : row 10 = [6, 7, 11, 18, 7, 14, 13, 7, 11, 13, 76, 11, 18, 7, 11, 6] := by decide
private theorem row11 : row 11 = [63, 4, 27, 11, 21, 7, 72, 20, 4, 3, 11, 35, 7, 10, 20, 52] := by decide
private theorem row12 : row 12 = [6, 7, 7, 14, 11, 18, 13, 7, 11, 13, 18, 7, 76, 11, 11, 6] := by decide
private theorem row13 : row 13 = [63, 4, 21, 7, 27, 11, 72, 20, 4, 3, 7, 10, 11, 35, 20, 52] := by decide
private theorem row14 : row 14 = [63, 21, 4, 7, 4, 7, 3, 10, 27, 72, 11, 20, 11, 20, 35, 52] := by decide
private theorem row15 : row 15 = [10, 63, 63, 6, 63, 6, 31, 52, 63, 31, 6, 52, 6, 52, 52, 97] := by decide

def parityProduct (r p : Nat) :=
  ((List.range 256).filter (fun s => ones s (List.range r) % 2 == p)).foldl
    (fun a s => (a * ((allRows.getD (s/16) []).getD (s%16) 0)) % 101) 1

theorem even_order_witnesses :
    ([2,4,6,8] : List Nat).map (fun r => (parityProduct r 0, parityProduct r 1)) =
      [(70,49), (54,71), (30,47), (25,16)] := by
  simp only [parityProduct, allRows, row0, row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11, row12, row13, row14, row15]
  decide

-- A tilted 2x2 strip with x,y in {0,1}: lower neighbors project to
-- p, p-e_x, p-e_y; upper neighbors to p, p+e_x, p+e_y.
def stripEntry (u v : Nat) : Nat :=
  prodN ((List.range 4).map fun i =>
    let lo := [i] ++ (if i/2 == 1 then [i-2] else []) ++
                      (if i%2 == 1 then [i-1] else [])
    let hi := [i] ++ (if i/2 == 0 then [i+2] else []) ++
                      (if i%2 == 0 then [i+1] else [])
    star (lo.length + hi.length) (ones u lo + ones v hi))

def seed := (List.range 16).map fun u => sumN ((List.range 16).map (stripEntry u)) - 1296
def moment : Nat → List Nat
  | 0 => seed
  | n+1 =>
    let last := moment n
    (List.range 16).map fun u => sumN ((List.range 16).map fun v =>
      stripEntry u v * last.getD v 0)

-- The strictly positive Krylov seed (B - 1296 I)1 obeys P(B)seed = 0.
theorem seed_positive : seed.all (fun n => 0 < n) = true := by decide
theorem strip_quartic : (List.range 16).all (fun i =>
    (moment 4).getD i 0 + 1475700768*(moment 2).getD i 0 + 2821109907456*(moment 0).getD i 0 ==
    210625*(moment 3).getD i 0 + 353769120000*(moment 1).getD i 0) = true := by decide

section Slab
variable {R : Type} [OfNat R 0] [Add R] [Mul R]

-- Only these semiring laws enter. In particular the theorem applies
-- to positive Boltzmann weights in the nonnegative reals (with zero).
class WeightLaws (R : Type) [OfNat R 0] [Add R] [Mul R] : Prop where
  az (a : R) : a + 0 = a
  ac (a b : R) : a+b = b+a
  aa (a b c : R) : a+b+c = a+(b+c)
  zm (a : R) : 0*a = 0
  mc (a b : R) : a*b = b*a
  ma (a b c : R) : a*b*c = a*(b*c)
  distrib (a b c : R) : (a+b)*c = a*c+b*c

def total (n : Nat) (f : Nat → R) : R :=
  match n with
  | 0 => 0
  | n+1 => total n f + f n

variable [WeightLaws R]
open WeightLaws

private theorem total_add (n : Nat) (f g : Nat → R) :
    total n (fun i => f i + g i) = total n f + total n g := by
  induction n with
  | zero => simp [total, az]
  | succ n ih =>
    simp only [total, ih, aa]
    rw [← aa (total n g), ac (total n g) (f n), aa]

private theorem total_mul (n : Nat) (f : Nat → R) (a : R) :
    total n (fun i => f i * a) = total n f * a := by
  induction n with
  | zero => simp [total, zm]
  | succ n ih => simp [total, ih, distrib]

private theorem total_swap (n m : Nat) (f : Nat → Nat → R) :
    total n (fun i => total m (f i)) = total m (fun j => total n (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [total]
    induction n with
    | zero => rfl
    | succ n ih => simpa [total, az] using ih
  | succ m ih => simp only [total, total_add, ih]

def glue (d : Nat) (A B : Nat → Nat → R) (x y : Nat) :=
  total d (fun z => A x z * B z y)

theorem glue_assoc (d : Nat) (A B C : Nat → Nat → R) (x y : Nat) :
    glue d (glue d A B) C x y = glue d A (glue d B C) x y := by
  simp only [glue, ← total_mul, ma]
  rw [total_swap]
  simp only [mc (A x _), total_mul]

-- n counts additional unit slabs, so slab 0 contains one unit.
def slab (d : Nat) (T : Nat → Nat → R) : Nat → Nat → Nat → R
  | 0 => T
  | n+1 => glue d (slab d T n) T

theorem slab_join (d : Nat) (T : Nat → Nat → R) (a b : Nat) :
    glue d (slab d T a) (slab d T b) = slab d T (a+b+1) := by
  induction b with
  | zero => rfl
  | succ b ih =>
    funext x y
    change glue d (slab d T a) (glue d (slab d T b) T) x y = _
    rw [← glue_assoc, ih]
    rfl
-- A hidden spin has two weights fixed by its visible neighbors.
-- Starting with acc, sum over every independent hidden-spin choice.
def spinChoices : List (R × R) → R → R
  | [], acc => acc
  | (a,b) :: ws, acc => spinChoices ws (a*acc) + spinChoices ws (b*acc)

def starProduct : List (R × R) → R → R
  | [], acc => acc
  | (a,b) :: ws, acc => (a+b) * starProduct ws acc

private theorem star_scale (ws : List (R × R)) (a acc : R) :
    starProduct ws (a*acc) = a * starProduct ws acc := by
  induction ws with
  | nil => rfl
  | cons pair ws ih =>
    rcases pair with ⟨p,q⟩
    simp only [starProduct, ih, ← ma]
    rw [mc (p+q) a]

theorem independent_stars (ws : List (R × R)) (acc : R) :
    spinChoices ws acc = starProduct ws acc := by
  induction ws generalizing acc with
  | nil => rfl
  | cons pair ws ih =>
    rcases pair with ⟨a,b⟩
    simp only [spinChoices, ih, star_scale, starProduct, distrib]
end Slab
#print axioms walsh_reconstruct
#print axioms even_order_witnesses
#print axioms glue_assoc
#print axioms slab_join
#print axioms strip_quartic
#print axioms independent_stars
end Decimation






