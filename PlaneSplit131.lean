import LowerDim131

namespace PlaneSplit131
open scoped BigOperators
open Catalogue131 Place131 LowerDim131 RodCorrection131 CatalogValue131
noncomputable section

/-- Three plane families with their common axial and single-site contributions removed. -/
def planes (n : ℕ) (p : ℕ → ℕ → ℕ → ℝ) :=
  p 0 n n+p n 0 n+p n n 0-(p n 0 0+p 0 n 0+p 0 0 n)+p 0 0 0

def included (x y z a b c : ℕ) (w : ℝ) :=
  if x≤a+1 ∧ y≤b+1 ∧ z≤c+1 then w else 0

theorem count_once (n x y z : ℕ) (w : ℝ) (hx : x≤n+1) (hy : y≤n+1) (hz : z≤n+1) :
    planes n (fun a b c => included x y z a b c w)+
      (if 2≤x ∧ 2≤y ∧ 2≤z then w else 0)=w := by
  simp only [planes,included,hx,hy,hz,zero_add,true_and,and_true]
  by_cases a : x≤1 <;> by_cases b : y≤1 <;> by_cases c : z≤1 <;>
    simp [a,b,c,show (2≤x ↔ ¬x≤1) by omega,show (2≤y ↔ ¬y≤1) by omega,
      show (2≤z ↔ ¬z≤1) by omega]

theorem split_all (k n : ℕ) (order : k<4*n+10) :
    planes n (project (energy k))+spatial k = 3*(CubicBranch130.coeff k:ℝ) := by
  rw [←ShapeLimit131.bulk]
  let inc := fun (s : Finset Sparse57.Point) (a b c : ℕ) =>
    included (dim X s) (dim Y s) (dim Z s) a b c (Orbit131.weight k s)
  have distributive : planes n (project (energy k))=
      ∑ s∈catalog k,planes n (inc s) := by
    simp only [planes,project_shapes,inc,included,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  rw [distributive,spatial,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s hs
  obtain ⟨ne,_,limit⟩ := mem_catalog.mp hs
  have hx := dim_pos s ne X
  have hy := dim_pos s ne Y
  have hz := dim_pos s ne Z
  have cap : 4*(dim X s+dim Y s+dim Z s)≤k+6 := by simpa only [dim,dif_pos ne] using limit
  exact count_once _ _ _ _ _ (by omega) (by omega) (by omega)

theorem exact_below (k n : ℕ) (room : k<4*n+10) (small : k<18) :
    planes n (project (energy k))=3*(CubicBranch130.coeff k:ℝ) := by
  simpa only [before_eighteen k small,add_zero] using split_all k n room
end
end PlaneSplit131
