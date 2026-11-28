import ThermalInput105
namespace LocalKernel105
open BigOperators Finset
noncomputable section
variable {ι : Type*} [DecidableEq ι]
def mono {R : Type*} [CommRing R] (x : ι → R) (H : Finset ι) := ∏ i ∈ H,x i
def weight {R : Type*} [CommRing R] (N : Finset ι) (x : ι → R) := ∏ i ∈ N,(1+x i)
theorem expand {R : Type*} [CommRing R] (N : Finset ι) (x : ι → R) :
    weight N x=∑ H∈N.powerset,mono x H := by
  unfold weight mono
  simpa only [add_comm (1:R),Finset.prod_const_one,mul_one] using Finset.prod_add x (fun _ => 1) N
theorem removed {R : Type*} [CommRing R] (N : Finset ι) (x : ι → R) :
    (∑ H∈N.powerset.erase ∅,mono x H)=weight N x-1 := by
  have h := Finset.sum_erase_add _ (mono x) (show ∅∈N.powerset by simp)
  rw [←expand] at h
  exact eq_sub_iff_add_eq.mpr (by simpa only [mono,Finset.prod_empty] using h)

theorem local_update {R : Type*} [CommRing R] (N : Finset ι) (x : ι → R) :
    let P := weight N x
    let M := weight N (fun i => -x i)
    P-M=∑ H∈N.powerset.erase ∅,mono x H*(M-(-1:R)^H.card*P) := by
  let negx := fun i => -x i
  have s (H : Finset ι) : mono negx H=(-1:R)^H.card*mono x H := by simp only [mono,negx,←neg_one_mul (x _),Finset.prod_mul_distrib,Finset.prod_const]
  dsimp only
  simp_rw [mul_sub,show ∀ H : Finset ι,mono x H*((-1:R)^H.card*weight N x) = mono negx H*weight N x by
    intro H; rw [s]; ring]
  rw [Finset.sum_sub_distrib,←Finset.sum_mul,←Finset.sum_mul,removed,removed]
  dsimp [negx]; ring

theorem cost (N : Finset ι) (r : ℝ) : (∑ H∈N.powerset.erase ∅,r^H.card)=(1+r)^N.card-1 := by
  simpa [mono,weight] using removed N (fun _ => r)
theorem contraction (N : Finset ι) (hN : N.card≤6) (r : ℝ) (hr : 0≤r) (small : (1+r)^6<2) :
    (∑ H∈N.powerset.erase ∅,r^H.card)<1 := by
  rw [cost]; linarith [pow_le_pow_right (show 1≤1+r by linarith) hN]
end
end LocalKernel105
#print axioms LocalKernel105.local_update
