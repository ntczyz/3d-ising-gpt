import Mathlib.Algebra.BigOperators.Group.Finset
import Mathlib.Algebra.Field.Basic
open scoped BigOperators
namespace SourceKW99

-- Toggling a fixed joining chain turns an even edge set into a source
-- edge set. This identity accounts for the weight of every toggled edge.
def wt {F : Type*} [Field F] (x : F) (selected : Bool) := if selected then x else 1
theorem edge_flip {F : Type*} [Field F] (x : F) (hx : x ≠ 0) (c a : Bool) :
    wt x (xor c a) = wt x c * wt (if c then x⁻¹ else x) a := by
  cases c <;> cases a <;> simp [wt,hx]
theorem chain_weight {F E : Type*} [Field F] (edges : Finset E) (x : E → F)
    (hx : ∀ e ∈ edges, x e ≠ 0) (c a : E → Bool) :
    (∏ e ∈ edges, wt (x e) (xor (c e) (a e))) =
    (∏ e ∈ edges, wt (x e) (c e)) *
      ∏ e ∈ edges, wt (if c e then (x e)⁻¹ else x e) (a e) := by
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl (fun e he => edge_flip _ (hx e he) _ _)

-- Column labels on the 2x3 graph are (0,3), (1,4), (2,5).
def edges : List (Nat × Nat × Bool) :=
  [(0,1,false),(1,2,false),(3,4,false),(4,5,false),
   (0,3,true),(1,4,true),(2,5,true)]
def sector (m : Nat) := (edges.enum.foldl (fun (a : Nat × Nat × Nat) e =>
  if m.testBit e.1 then
    (a.1 ^^^ (2^e.2.1 + 2^e.2.2.1),
     a.2.1 + (if e.2.2.2 then 0 else 1),a.2.2 + (if e.2.2.2 then 1 else 0))
  else a) (0,0,0))
def count (b i j : Nat) :=
  ((List.range 128).filter (fun m => sector m == (b,i,j))).length
def coeffs (b : Nat) := (List.range 5).map fun i => (List.range 4).map fun j => count b i j
theorem source_polys :
    coeffs 0 = [[1,0,0,0],[0,0,0,0],[0,0,2,0],[0,0,0,0],[0,0,1,0]] ∧
    coeffs 63 = [[0,0,0,1],[0,0,0,0],[0,2,0,0],[0,0,0,0],[0,1,0,0]] := by
  native_decide
end SourceKW99
