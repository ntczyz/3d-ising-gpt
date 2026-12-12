import Modes171Face
open Gate165 Finset Real Classical
open scoped BigOperators
noncomputable section
namespace Modes171
variable {I : Type} [Fintype I] [LinearOrder I]

def annihilator (S : Finset (State I)) (x : State I) := ∀ y ∈ S,chi y x=1
def closed (S : Finset (State I)) :=
  ∀ y ∈ S,∀ z ∈ S,xorState y z∈S

theorem project (S : Finset (State I)) (hc : closed S) (x : State I) :
    ∑ y ∈ S,chi y x=if annihilator S x then (S.card:ℝ) else 0 := by
  split
  · rename_i h
    rw [sum_congr rfl (g:=fun _ => 1) (fun y u => h y u),sum_const,nsmul_eq_mul,mul_one]
  · rename_i h
    unfold annihilator at h
    push_neg at h
    obtain ⟨b,g,k⟩ := h
    have d : (∑ y ∈ S,chi (xorState b y) x)=∑ y ∈ S,chi y x := by
      apply sum_bij' (fun y _ => xorState b y) (fun y _ => xorState b y)
      · exact hc b g
      · exact hc b g
      · exact fun y _ => shift b y
      · exact fun y _ => shift b y
      · exact fun _ _ => rfl
    simp only [mul_chi,←mul_sum] at d
    apply (mul_eq_zero.mp _).resolve_left (sub_ne_zero.mpr k)
    rw [sub_mul,one_mul,sub_eq_zero]; exact d

def eigenvalue (K : ℝ) (S : Finset (State I)) (t : State I) :=
  ∑ x ∈ univ.filter (annihilator S),chi t x * energyT K x

theorem dual (K : ℝ) (S : Finset (State I)) (hc : closed S) (t : State I) :
    (S.card:ℝ) * eigenvalue K S t =
      ∑ y ∈ S,∏ i,if xor (t i) (y i) then 2*sinh K else 2*cosh K := by
  have w : (S.card:ℝ)*eigenvalue K S t = ∑ y ∈ S,walsh (energyT K) (xorState t y) := by
    simp only [eigenvalue,walsh,sum_filter,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    have r (y : State I) :
        chi x (xorState t y)*energyT K x=chi y x*(chi t x*energyT K x) := by
      rw [chi_sym,mul_chi];ring
    simp only [r,←sum_mul,project S hc]
    split <;> ring
  rw [w]
  exact sum_congr rfl (fun _ _ => fourier_edge _ _)

#print axioms project
#print axioms dual
end Modes171
