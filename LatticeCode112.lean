import Lean

namespace LatticeCode112

abbrev SiteField := Nat → Nat → Nat → Bool

def gradX (s : SiteField) : SiteField := fun i j k => xor (s i j k) (s (i+1) j k)
def gradY (s : SiteField) : SiteField := fun i j k => xor (s i j k) (s i (j+1) k)
def gradZ (s : SiteField) : SiteField := fun i j k => xor (s i j k) (s i j (k+1))

def Flat (x y z : SiteField) : Prop :=
  (∀ i j k, xor (x i j k) (y (i+1) j k) = xor (y i j k) (x i (j+1) k)) ∧
  (∀ i j k, xor (x i j k) (z (i+1) j k) = xor (z i j k) (x i j (k+1))) ∧
  (∀ i j k, xor (y i j k) (z i (j+1) k) = xor (z i j k) (y i j (k+1)))

private theorem square (a b c d : Bool) :
    xor (xor a b) (xor b d) = xor (xor a c) (xor c d) := by revert a b c d; decide

theorem grad_flat (s : SiteField) : Flat (gradX s) (gradY s) (gradZ s) :=
  ⟨fun _ _ _ => square _ _ _ _, fun _ _ _ => square _ _ _ _, fun _ _ _ => square _ _ _ _⟩

def walk (seed : Bool) (e : Nat → Bool) : Nat → Bool
  | 0 => seed
  | n+1 => xor (walk seed e n) (e n)

def reconstruct (b : Bool) (x y z : SiteField) : SiteField := fun i j k =>
  walk (walk (walk b (fun n => x n 0 0) i) (fun n => y i n 0) j) (fun n => z i j n) k

private theorem liftStep (a b c d p q : Bool) (h : xor a b = p)
    (f : xor p d = xor c q) : xor (xor a c) (xor b d) = q := by revert a b c d p q; decide
private theorem cancel (a b : Bool) : xor a (xor a b) = b := by revert a b; decide

theorem complete (b : Bool) (x y z : SiteField) (h : Flat x y z) :
    gradX (reconstruct b x y z) = x ∧ gradY (reconstruct b x y z) = y ∧
    gradZ (reconstruct b x y z) = z := by
  refine ⟨?_, ?_, ?_⟩
  · funext i j k
    induction k with
    | zero =>
      induction j with
      | zero => exact cancel _ _
      | succ j ih => exact liftStep _ _ _ _ _ _ ih (h.1 i j 0)
    | succ k ih => exact liftStep _ _ _ _ _ _ ih (h.2.1 i j k)
  · funext i j k
    induction k with
    | zero => exact cancel _ _
    | succ k ih => exact liftStep _ _ _ _ _ _ ih (h.2.2 i j k)
  · funext i j k
    exact cancel _ _

theorem recover (s : SiteField) :
    reconstruct (s 0 0 0) (gradX s) (gradY s) (gradZ s) = s := by
  funext i j k
  induction k with
  | zero =>
    induction j with
    | zero =>
      induction i with
      | zero => rfl
      | succ i ih =>
        change xor _ (xor _ _) = _
        simp only [reconstruct, walk] at ih
        rw [ih]
        exact cancel _ _
    | succ j ih =>
      change xor _ (xor _ _) = _
      simp only [reconstruct, walk] at ih
      rw [ih]
      exact cancel _ _
  | succ k ih =>
    change xor _ (xor _ _) = _
    simp only [reconstruct, walk] at ih
    rw [ih]
    exact cancel _ _

private theorem changeEdge (a b p q : Bool) :
    xor (xor a p) (xor b q) = xor (xor a b) (xor p q) := by
  revert a b p q
  decide

theorem seam (s u : Nat → Nat → Bool) (i j : Nat) :
    let next := fun i j => xor (s i j) (u i j)
    (xor (next i j) (next (i+1) j) =
      xor (xor (s i j) (s (i+1) j)) (xor (u i j) (u (i+1) j))) ∧
    (xor (next i j) (next i (j+1)) =
      xor (xor (s i j) (s i (j+1))) (xor (u i j) (u i (j+1)))) :=
  ⟨changeEdge _ _ _ _, changeEdge _ _ _ _⟩

#print axioms grad_flat
#print axioms complete
#print axioms recover
#print axioms seam
end LatticeCode112



