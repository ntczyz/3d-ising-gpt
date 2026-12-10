import Mathlib.Tactic.NormNum

namespace FirstPoleTail

abbrev Site := ℤ × ℤ
def adjacent (a b : Site) : Prop :=
  (a.1 = b.1 ∧ (a.2+1 = b.2 ∨ b.2+1 = a.2)) ∨
  (a.2 = b.2 ∧ (a.1+1 = b.1 ∨ b.1+1 = a.1))

def spine (i : ℤ) : Site := (0,3+i)
def tooth (i : ℤ) : Site := (if i%2 = 0 then -1 else 1,3+i)

theorem spine_spine (i j : ℤ) :
    adjacent (spine i) (spine j) ↔ i+1=j ∨ j+1=i := by
  simp [adjacent,spine]
  omega

theorem tooth_spine (i j : ℤ) :
    adjacent (tooth i) (spine j) ↔ i=j := by
  by_cases hi : i%2=0 <;> simp [adjacent,tooth,spine,hi]

theorem tooth_tooth (i j : ℤ) : ¬ adjacent (tooth i) (tooth j) := by
  by_cases hi : i%2=0 <;> by_cases hj : j%2=0 <;> simp [adjacent,tooth,hi,hj] <;> omega

theorem square_to_spine (x y i : ℤ) (hy : y≤2) (hi : 0≤i) :
    adjacent (x,y) (spine i) ↔ x=0 ∧ y=2 ∧ i=0 := by
  simp only [adjacent,spine]
  omega

theorem square_to_tooth (x y i : ℤ) (hx : 0≤x) (hy : y≤2) (hi : 0≤i) :
    ¬ adjacent (x,y) (tooth i) := by
  by_cases h : i%2=0 <;> simp [adjacent,tooth,h] <;> omega

#print axioms spine_spine
#print axioms tooth_spine
#print axioms tooth_tooth
#print axioms square_to_spine
#print axioms square_to_tooth

abbrev Edges := List (Nat × Nat)
def sites : List Nat := [0,1,2,3,4,5,6,8,9,10]
def firstTree : Edges := [(0,1),(1,2),(1,5),(2,3),(2,6),(5,4),(5,9),(9,8),(9,10)]
def secondTree : Edges := [(0,4),(4,5),(4,8),(5,6),(5,9),(6,10),(6,2),(2,1),(2,3)]
def coord (p : Nat) : Site := ((p/4 : Nat), (p%4 : Nat))
instance (a b : Site) : Decidable (adjacent a b) := by unfold adjacent; infer_instance

-- The construction starts rooted at 0 and adds a fresh vertex by one grid
-- edge at every step. At the last step it checks coverage of the ten sites.
def buildsTree (seen : List Nat) : Edges → Bool
  | [] => sites.all (fun p => seen.contains p) && seen.all (fun p => sites.contains p)
  | (a,b)::tail =>
    seen.contains a && !seen.contains b && decide (adjacent (coord a) (coord b)) &&
      buildsTree (b::seen) tail

def degree (v : Nat) (t : Edges) : Nat :=
  (t.filter (fun e => e.1 == v || e.2 == v)).length
def gadgetCheck (t : Edges) : Bool :=
  buildsTree [0] t && sites.all (fun p => degree p t % 2 == 1) &&
    (degree 3 t == 1) && (degree 8 t == 1)

theorem doubleGadget :
    gadgetCheck firstTree = true ∧ gadgetCheck secondTree = true ∧
    firstTree.any (fun e => e == (0,1) || e == (1,0)) = true ∧
    secondTree.any (fun e => e == (0,1) || e == (1,0)) = false := by decide

theorem disjointBands (i j y z : ℤ) (ij : i < j)
    (hy : y ≤ 3) (hz : 0 ≤ z) : 4*i+y < 4*j+z := by omega

theorem blockSize (r : Nat) (hr : 5 ≤ r) :
    let m := (r+1)/6
    1 ≤ m ∧ 6*m-1 ≤ r ∧ r-(6*m-1) ≤ 5 ∧
      10*m + 2*(m-1) + 2*(r-(6*m-1)) = 2*r := by
  dsimp
  omega

#print axioms doubleGadget
#print axioms disjointBands
#print axioms blockSize
end FirstPoleTail
