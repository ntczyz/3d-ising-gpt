import RodCorrection131
import CatalogValue131

namespace LowerDim131
open scoped BigOperators
open Place131 Catalogue131 RodCorrection131 CatalogValue131
open Orbit131 (weight)
noncomputable section

def project (f : ℕ → ℕ → ℕ → ℝ) (a b c : ℕ) :=
  f (a+1) (b+1) (c+1)-f a (b+1) (c+1)-f (a+1) b (c+1)-f (a+1) (b+1) c+
  f a b (c+1)+f a (b+1) c+f (a+1) b c-f a b c

theorem first (d n : ℕ) : ramp d (n+1)-ramp d n=if d≤n+1 then 1 else 0 := by
  by_cases h : d≤n+1
  · rw [if_pos h,ramp,ramp,Nat.cast_sub (by omega),Nat.cast_sub h]; push_cast; ring
  · rw [if_neg h,ramp,ramp,Nat.sub_eq_zero_of_le (by omega),Nat.sub_eq_zero_of_le (by omega)]
    simp

theorem project_mult (x y z a b c : ℕ) :
    project (mult x y z) a b c=if x≤a+1 ∧ y≤b+1 ∧ z≤c+1 then 1 else 0 := by
  have h : project (mult x y z) a b c =
      (ramp x (a+1)-ramp x a)*(ramp y (b+1)-ramp y b)*(ramp z (c+1)-ramp z c) := by
    unfold project mult; ring
  rw [h,first,first,first]
  split_ifs <;> simp_all

theorem energy_mult (k a b c : ℕ) : energy k a b c =
    ∑ s∈catalog k,mult (dim X s) (dim Y s) (dim Z s) a b c*weight k s := by
  rw [energy,finite_formula]
  apply Finset.sum_congr rfl
  intro s hs
  obtain ⟨h,_,_⟩ := mem_catalog.mp hs
  simp [places,h,count,mult,ramp,dim]

theorem project_shapes (k a b c : ℕ) : project (energy k) a b c=
    ∑ s∈catalog k,if dim X s≤a+1 ∧ dim Y s≤b+1 ∧ dim Z s≤c+1 then weight k s else 0 := by
  have dist : project (energy k) a b c=∑ s∈catalog k,
      project (mult (dim X s) (dim Y s) (dim Z s)) a b c*weight k s := by
    simp only [project,energy_mult,Finset.sum_add_distrib,Finset.sum_sub_distrib,sub_mul,add_mul]
  rw [dist]
  apply Finset.sum_congr rfl
  intro s _
  rw [project_mult,ite_mul,one_mul,zero_mul]

theorem vanishes (k a b c : ℕ) (h : a=0 ∨ b=0 ∨ c=0) : energy k a b c=0 := by
  rw [energy_mult]
  apply Finset.sum_eq_zero
  intro s hs
  obtain ⟨ne,_,_⟩ := mem_catalog.mp hs
  have p (f : Sparse57.Point → ℤ) : ramp (dim f s) 0=0 := by
    have pos := dim_pos s ne f
    simp [ramp,Nat.sub_eq_zero_of_le (by omega : 0+1≤dim f s)]
  rcases h with rfl|rfl|rfl <;> simp only [mult,p,zero_mul,mul_zero]

theorem rods_all (k n : ℕ) (h : k<4*n+10) :
    energy k (n+1) 1 1-energy k n 1 1 =
      ∑ s∈catalog k,if dim Y s=1 ∧ dim Z s=1 then weight k s else 0 := by
  have e := project_shapes k n 0 0
  simp only [project,zero_add,vanishes k _ _ _ (Or.inr (Or.inl rfl)),
    vanishes k _ _ _ (Or.inr (Or.inr rfl)),sub_zero,add_zero] at e
  rw [e]
  apply Finset.sum_congr rfl
  intro s hs
  obtain ⟨ne,_,cut⟩ := mem_catalog.mp hs
  have py := dim_pos s ne Y
  have pz := dim_pos s ne Z
  have cap : 4*(dim X s+dim Y s+dim Z s)≤k+6 := by simpa only [dim,dif_pos ne] using cut
  congr 1
  apply propext
  omega

def spatial (k : ℕ) :=
  ∑ s∈catalog k,if 2≤dim X s ∧ 2≤dim Y s ∧ 2≤dim Z s then weight k s else 0

theorem before_eighteen (k : ℕ) (small : k<18) : spatial k=0 := by
  apply Finset.sum_eq_zero
  intro s hs
  obtain ⟨ne,_,cut⟩ := mem_catalog.mp hs
  simp only [dim,dif_pos ne]
  exact if_neg (by omega)

def eight (f : ℕ → ℕ → ℕ → ℝ) :=
  f 2 2 2-2*(f 1 2 2+f 2 1 2+f 2 2 1)+4*(f 2 1 1+f 1 2 1+f 1 1 2)-8*f 1 1 1

theorem score (x y z : ℕ) (hx : 0<x) (hy : 0<y) (hz : 0<z) :
    eight (mult x y z)=if x=2 ∧ y=2 ∧ z=2 then 1 else 0 := by
  have at0 (d : ℕ) (pos : 0<d) : ramp d 0=0 := by
    simp [ramp,Nat.sub_eq_zero_of_le (by omega : 0+1≤d)]
  have idn : eight (mult x y z)=second 0 (ramp x)*second 0 (ramp y)*second 0 (ramp z) := by
    simp only [eight,mult,second,zero_add,at0 x hx,at0 y hy,at0 z hz,add_zero]; ring
  rw [idn,linear_ramp,linear_ramp,linear_ramp,zero_add]
  split_ifs <;> simp_all

theorem first_spatial (k : ℕ) (small : k<22) : spatial k=eight (energy k) := by
  have dist : eight (energy k)=∑ s∈catalog k,eight (mult (dim X s) (dim Y s) (dim Z s))*weight k s := by
    simp only [eight,energy_mult,Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.mul_sum,
      sub_mul,add_mul,mul_add,mul_assoc]
  rw [dist]
  apply Finset.sum_congr rfl
  intro s hs
  obtain ⟨ne,_,cut⟩ := mem_catalog.mp hs
  have p := dim_pos s ne
  rw [score _ _ _ (p X) (p Y) (p Z),ite_mul,one_mul,zero_mul]
  congr 1
  apply propext
  simp only [dim,dif_pos ne]
  omega
end
end LowerDim131
