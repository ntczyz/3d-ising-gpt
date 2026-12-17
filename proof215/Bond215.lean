import Color215
namespace Colors215
open Finset
open scoped Classical
noncomputable section
variable {V E : Type*} (L R : E→V) (pins : Finset V) (D : Finset E)

def cost [DecidableEq E] (x : ℝ) (G F : Finset E) := x^(G \ F).card*(1-x)^F.card

theorem fk_expand [DecidableEq E] (c : V→Bool) (x : ℝ) :
    (∏ e∈D,if c (L e)=c (R e) then (1:ℝ) else x) =
      ∑ F∈D.powerset,if tie L R F c then cost x D F else 0 := by
  let t (e : E) := if c (L e)=c (R e) then 1-x else 0
  have k : (∏ e∈D,if c (L e)=c (R e) then (1:ℝ) else x) =
       ∏ e∈D,(t e+x) := by
    apply prod_congr rfl
    intro i _
    by_cases h : c (L i)=c (R i) <;> simp [t,h]
  rw [k,prod_add]
  apply sum_congr rfl
  intro F _
  by_cases a : tie L R F c
  · have b : (∏ e ∈ F,t e) = ∏ _ ∈ F, (1-x) :=
      prod_congr rfl (fun i hi => if_pos (a i hi))
    rw [if_pos a,b,prod_const,prod_const,cost,mul_comm]
  · rw [if_neg a]
    unfold tie at a
    push_neg at a
    obtain ⟨i,hi,h⟩ := a
    rw [prod_eq_zero hi (by exact if_neg h : t i=0),zero_mul]

variable [Fintype V] [DecidableEq V]
def cluster (i : V) (x : ℝ) :=
  ∑ c : V→Bool, if lock pins c then sgn (c i)*
    (∏ e ∈ D, if c (L e)=c (R e) then 1 else x) else 0

theorem cluster_sum [DecidableEq E] (i : V) (x : ℝ) :
    cluster L R pins D i x = ∑ F∈D.powerset,cost x D F*bias L R pins F i := by
  simp only [cluster,bias,fk_expand,mul_sum]
  rw [sum_comm (s:=D.powerset)]
  apply sum_congr rfl
  intro c _
  by_cases h : lock pins c
  · rw [if_pos h]
    apply sum_congr rfl
    intro F _
    by_cases a : tie L R F c <;> simp [good,h,a,mul_comm]
  · simp [good,h]

theorem cluster_positive (i : V) (x : ℝ) (h : 0≤x) (u : x≤1) :
    0 ≤ cluster L R pins D i x := by
  rw [cluster_sum]
  apply sum_nonneg
  intro F _
  apply mul_nonneg (show 0 ≤ cost x D F from
    mul_nonneg (pow_nonneg h _) (pow_nonneg (sub_nonneg.mpr u) _))
  rw [bias_value]
  split
  · exact sum_nonneg fun c _ => by split <;> norm_num
  · exact le_rfl

theorem no_route (i : V) (s : V→Bool) (e : good L R pins D s) (h : s i=false) (x : ℝ) :
    cluster L R pins D i x=0 := by
  rw [cluster_sum]
  apply sum_eq_zero
  intro F hf
  have a : good L R pins F s := ⟨e.1,fun j hj => e.2 j (mem_powerset.mp hf hj)⟩
  rw [free_cancel L R pins F i s a h,mul_zero]

#print axioms fk_expand
#print axioms cluster_sum
#print axioms cluster_positive
#print axioms no_route
end
end Colors215
