import CatalogValue131

namespace Stencil20_131
open Catalogue131 CatalogValue131
open scoped BigOperators
noncomputable section

def three (f : ℕ → ℕ → ℕ → ℝ) (a b : ℕ) := f a b b+f b a b+f b b a
def six (f : ℕ → ℕ → ℕ → ℝ) (a b c : ℕ) :=
  f a b c+f b c a+f c a b+f c b a+f b a c+f a c b

def combine (f : ℕ → ℕ → ℕ → ℝ) :=
  -10*f 1 1 1+10*three f 2 1-5*(three f 3 1+three f 1 2)
    +(three f 4 1+six f 3 2 1+f 2 2 2)

theorem unit (x y z : ℕ) (hx : 0<x) (hy : 0<y) (hz : 0<z) (cut : x+y+z≤6) :
    combine (Fourteen131.multiplicity x y z)=1 := by
  have ax : x≤4 := by omega
  have ay : y≤4 := by omega
  have az : z≤4 := by omega
  interval_cases x <;> interval_cases y <;> interval_cases z <;>
    first | omega | norm_num [combine,three,six,Fourteen131.multiplicity]

theorem congr_small {f g : ℕ → ℕ → ℕ → ℝ}
    (h : ∀ a b c,0<a → 0<b → 0<c → a+b+c≤6 → f a b c=g a b c) :
    combine f=combine g := by
  unfold combine three six
  repeat first | rw [h _ _ _ (by decide) (by decide) (by decide) (by decide)] | rfl

theorem extract (k : ℕ) (hk : k≤21) :
    combine (fun a b c => PowerSeries.coeff ℝ k (Linked131.F CubicSupport131.per (BrickTable131.box a b c)))=
      ∑ s∈catalog k, Orbit131.weight k s := by
  let x := dim Place131.X
  let y := dim Place131.Y
  let z := dim Place131.Z
  let w := Orbit131.weight k
  let f := fun s : Finset Sparse57.Point => fun a b c =>
    Fourteen131.multiplicity (x s) (y s) (z s) a b c * w s
  have distribution : combine (fun a b c => ∑ s∈catalog k,f s a b c)=
      ∑ s∈catalog k,combine (f s) := by
    simp only [combine,three,six,mul_add,Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.mul_sum]
  rw [congr_small (g:=fun a b c => ∑ s∈catalog k,f s a b c)
    (fun a b c _ _ _ _ => translated k a b c),distribution]
  apply Finset.sum_congr rfl
  intro s hs
  obtain ⟨h,_,hsize⟩ := mem_catalog.mp hs
  have cut : x s+y s+z s≤6 := by simp only [x,y,z,dim,dif_pos h]; omega
  calc
    _ = combine (Fourteen131.multiplicity (x s) (y s) (z s)) * w s := by
      unfold combine three six
      dsimp only [f]
      ring
    _ = _ := by rw [unit _ _ _ (dim_pos _ h _) (dim_pos _ h _) (dim_pos _ h _) cut,one_mul]

end
end Stencil20_131
