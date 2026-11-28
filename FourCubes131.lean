import ShapeLimit131

namespace FourCubes131
open scoped BigOperators
open Place131 Catalogue131 CubicSupport131 Linked131
noncomputable section

def cube (m k : ℕ) := PowerSeries.coeff ℝ k (F per (brick m m m))
def delta (f : ℕ → ℝ) (m : ℕ) := f (m+3)-3*f (m+2)+3*f (m+1)-f m

theorem third (x y z m : ℕ) (hx : x≤m+1) (hy : y≤m+1) (hz : z≤m+1) :
    delta (fun n => (((n+1-x)*(n+1-y)*(n+1-z):ℕ):ℝ)) m=6 := by
  unfold delta
  push_cast
  repeat rw [Nat.cast_sub (by omega)]
  push_cast
  ring

theorem diagonal (m k : ℕ) (order : k<4*m+10) :
    delta (fun n => cube n k) m=18*(CubicBranch130.coeff k:ℝ) := by
  let g := fun (s : Finset Sparse57.Point) (n : ℕ) => ((places n n n s).card:ℝ)
  have dist : delta (fun n => cube n k) m =
      ∑ s∈catalog k,delta (g s) m*Orbit131.weight k s := by
    simp only [cube,finite_formula,delta,g,Finset.sum_add_distrib,Finset.sum_sub_distrib,
      Finset.mul_sum,sub_mul,add_mul,mul_assoc]
  rw [dist,show (18:ℝ)*(CubicBranch130.coeff k:ℝ)=6*(3*(CubicBranch130.coeff k:ℝ)) by ring,
    ←ShapeLimit131.bulk,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s hs
  obtain ⟨ne,_,cut⟩ := mem_catalog.mp hs
  have pos (f : Sparse57.Point → ℤ) : 0<span s ne f := by
    obtain ⟨p,hp⟩ := ne
    have v := (below hp f).trans (above hp f)
    simp only [span,Int.lt_toNat]; omega
  have h1 := pos X
  have h2 := pos Y
  have h3 := pos Z
  have counts : g s = fun n => (((n+1-span s ne X)*(n+1-span s ne Y)*(n+1-span s ne Z):ℕ):ℝ) := by
    funext n
    simp only [g,places,dif_pos ne,count]
  rw [counts,third _ _ _ _ (by omega) (by omega) (by omega)]

/-- The first coefficient a four-cube extrapolation might miss. -/
def cutoff (m : ℕ) := 4*m+10
end
end FourCubes131
