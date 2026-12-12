import Balance153
open Finset Real
open scoped BigOperators
noncomputable section
namespace Disjoint153
variable {U : Type*} {A : (U → U → ℝ) → ℝ}

def leftLaw (A : (U → U → ℝ) → ℝ) (g : U → ℝ) := A (fun i _ => g i)

theorem FlowLaw.constant (a : FlowLaw A) (k : ℝ) : A (fun _ _ => k) = k := by
  simpa only [mul_one,a.unit] using a.scale k (fun _ _ => 1)

theorem FlowLaw.minus (a : FlowLaw A) (f g : U → U → ℝ) :
    A (fun i j => f i j-g i j)=A f-A g := by
  have k := a.add f (fun i j => (-1)*g i j)
  rw [a.scale (-1) g] at k
  simpa only [neg_one_mul,sub_eq_add_neg] using k

theorem FlowLaw.bounded (a : FlowLaw A) (f : U → U → ℝ) (hf : ∀ i j,|f i j|≤1) :
    |A f| ≤ 1 := by
  have p := a.pos (fun i j => 1+f i j) (by
    intro i j
    change 0≤1+f i j
    linarith [(abs_le.mp (hf i j)).1])
  have n := a.pos (fun i j => 1-f i j) (fun i j => sub_nonneg.mpr (abs_le.mp (hf i j)).2)
  rw [a.add (fun _ _ => 1) f,a.unit] at p
  rw [a.minus (fun _ _ => 1) f,a.unit] at n
  exact abs_le.mpr ⟨by linarith,by linarith⟩

variable [Fintype U]
def avg (π g : U → ℝ) := ∑ i,π i*g i
def row (P : U → U → ℝ) (f : U → U → ℝ) (i : U) := ∑ j,P i j*f i j

structure Mixing (P : U → U → ℝ) (π : U → ℝ) (r : ℝ) : Prop where
  row_sum : ∀ i, ∑ j,P i j=1
  nonneg : ∀ i,0≤π i
  sum : ∑ i,π i=1
  invariant : ∀ j, ∑ i,π i*P i j=π j
  pos : 0<r
  lt : r<1
  lower : ∀ i j,r*π j≤P i j

variable {P : U → U → ℝ} {π : U → ℝ} {r : ℝ}

theorem avg_abs {p g : U → ℝ} (nn : ∀ i,0≤p i) (hi : ∀ i,|g i|≤1) :
    |avg p g| ≤ ∑ i,p i := by
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun i _ => ?_))
  rw [abs_mul,abs_of_nonneg (nn i)]
  exact mul_le_of_le_one_right (nn _) (hi _)

theorem Mixing.row_bound (a : Mixing P π r) {f : U → U → ℝ} (hf : ∀ i j,|f i j|≤1) (i : U) :
    |row P f i| ≤ 1 :=
  (avg_abs (p:=P i) (fun j => (mul_nonneg a.pos.le (a.nonneg j)).trans (a.lower i j))
    (hf i)).trans_eq (a.row_sum i)

theorem Mixing.recenter (a : Mixing P π r) (g : U → ℝ) (hg : ∀ i, |g i|≤1) :
    ∃ v : U → ℝ, (∀ i,|v i|≤1) ∧ avg π v=avg π g ∧
      ∀ i, row P (fun _ j => g j) i = (1-r)*v i+r*avg π g := by
  let L := fun i j => P i j-r*π j
  let v := fun i => avg (L i) g/(1-r)
  have pos := sub_pos.mpr a.lt
  have e (i) : (1-r)*v i = avg (L i) g := mul_div_cancel₀ _ pos.ne'
  have t (i) : row P (fun _ j => g j) i = (1-r)*v i+r*avg π g := by
    rw [e]
    simp only [L,row,avg,sub_mul,mul_assoc,sum_sub_distrib,←mul_sum,sub_add_cancel]
  refine ⟨v,?_,?_,t⟩
  · intro i
    rw [show v i=avg (L i) g/(1-r) from rfl,abs_div,abs_of_pos pos,div_le_one pos]
    have nn (j) : 0≤L i j := sub_nonneg.mpr (a.lower _ _)
    exact (avg_abs nn hg).trans_eq (by simp [L,sum_sub_distrib,←mul_sum,a.row_sum,a.sum])
  · have k : ∑ i,π i*row P (fun _ j => g j) i = avg π g := by
      simp only [row,mul_sum,←mul_assoc]
      rw [sum_comm]
      simp only [←sum_mul,a.invariant,avg]
    simp only [t,mul_add,sum_add_distrib,←sum_mul,a.sum,one_mul,mul_left_comm _ (1-r),
      ←mul_sum] at k
    apply mul_left_cancel₀ pos.ne'
    unfold avg at *
    linarith

#print axioms FlowLaw.bounded
#print axioms Mixing.recenter
end Disjoint153
