import Opt216
set_option autoImplicit false
namespace AllOrders216
noncomputable section
open Finset

structure SiteData (x A : ℝ) (k : ℕ) (g h d b : ℝ) where
  sign : Fin 6→ℝ
  U : Fin 6→ℝ
  length : Fin 6→ℕ
  prefixG : Fin 6→ℕ→ℝ
  cut : d-b = ∑i,sign i
  unit : ∀i, |sign i| ≤ 1
  indices : ∀i,length i≤k+1 ∧ k+1≤length i+2
  empty : ∀i,prefixG i 0=1
  dlr : ∀i,∀j<length i, |prefixG i (j+1)-up x*prefixG i j|≤
      2*A*x^5*(up x)^((j+1-7)/2)
  marked : ∀i,|U i-minFault x*prefixG i (length i)|≤
      A*x^5*(up x)^((length i-6)/2)
  sample : Finset ℕ
  W : ℕ→ℝ
  P : ℕ→ℝ
  n : ℕ→ℕ
  rest : ℕ→ℝ
  independent : Finset ℕ
  mag : ℕ→ℕ→ℝ
  mass : ∀i∈sample,0≤W i
  first : (∑i∈sample,W i*n i)≤6*A*x^3
  second : (∑i∈sample,W i*((n i:ℝ)*((n i:ℝ)-1)/2))≤15*A*x^6
  localLaw : ∀ i∈sample,0≤P i ∧ P i≤1 ∧ n i≤6 ∧
      (n i=0 → P i=minFault x) ∧ (n i=1 → P i=x^2/(1+x^2))
  restBound : ∀i∈sample,|rest i|≤1
  magBound : ∀i∈sample,∀v∈independent, |mag i v|≤up x
  big : (k+1-9)/2 ≤ independent.card
  identity : g-up x*h+2*x^2*∑ i,sign i*U i =
    -(∑ i∈sample,W i*(2*(P i-minFault x)-2*x^2*(n i:ℝ))*rest i*
      (∏v∈independent,mag i v))

theorem dimerEstimate (x A : ℝ) (k : ℕ) (G D : ℕ→ℝ) (l : 0≤x) (u : x≤1)
    (a : 1≤A) (z : G 0=1) (b : D 0=0) (h : 0≤D k) (r : D k ≤ 6*k)
    (f : ∀i, i<k → SiteData x A i (G (i+1)) (G i) (D (i+1)) (D i)) :
    (k:ℝ)*|G k-up x^k*(1-2*D k*x^5)|≤336*A*(32^2+32^3) ∧
    (k:ℝ)*|abs (G k-up x^k)-2*D k*x^5*Real.exp (-2*k*x^3)|≤
      336*A*(32^2+32^3)+48*32^3 := by
  obtain ⟨t,j,_,_⟩ := up_bounds _ l u
  have p : 0≤A := by linarith
  have main : |G k-(up x)^k*(1-2*D k*x^5)|≤
      336*A*(k*x^6+(k:ℝ)^2*x^10)*(up x)^((k-9)/2) := by
    apply expand x A k G D l u a z b
    intro i hi
    let w := f i hi
    apply step _ _ _ _ _ _ _ w.sign w.U l u a w.cut w.unit
    · rw [w.identity,abs_neg]
      apply le_trans (local_damp w.sample w.W
        (fun j => 2*(w.P j-minFault x)-2*x^2*(w.n j:ℝ)) w.rest w.independent w.mag
        _ _ t j w.mass w.restBound w.magBound w.big)
      exact mul_le_mul_of_nonneg_right
        (avg_local _ _ _ _ x A w.mass w.first w.second l u w.localLaw) (by positivity)
    · intro v
      apply remove_site _ _ _ (w.length v) (w.prefixG v (w.length v)) _
        l u a (w.indices v).1 (w.indices v).2 _ (w.marked v)
      exact product_replace _ _ 7 _ (w.empty v) t j _ (by positivity) (w.dlr v)
  exact ⟨(mul_le_mul_of_nonneg_left main (Nat.cast_nonneg _)).trans
    (dimerUniform _ _ _ l u p),leadingErr _ _ _ _ _ l u h r a main⟩

#print axioms dimerEstimate
end
end AllOrders216
