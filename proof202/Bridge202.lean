import Dirichlet202
import Tails202
namespace Bridge202
open Dirichlet202 Kernel202 Tails202 Finset Filter
open scoped BigOperators Topology
noncomputable section

variable {I : Type*} (E : Finset I) (w : I → ℝ) (z : I → ℂ)
def moment (k : ℕ) := ∑ i ∈ E,w i*(-(z i^k).re)
def B (n : ℕ) := ∑ i ∈ E,w i*H (z i) n
def F (n : ℕ) := ∑ j ∈ range n,weight (j+1) n*moment E w z (j+1)

theorem one_point (u : ℂ) (n : ℕ) (hn : 1≤n) (h : Complex.abs u=1) :
    1-H u n=∑ j ∈ range n,2*(1-((j:ℝ)+1)/n)*(-(u^(j+1)).re) := by
  have p : 0<(n:ℝ) := by exact_mod_cast (by omega : 0<n)
  rw [H,expand u n h]
  apply mul_right_cancel₀ (ne_of_gt p)
  rw [sub_mul,div_mul_cancel₀ _ (ne_of_gt p),sum_mul]
  have e : ∑ j ∈ range n,2*(1-((j:ℝ)+1)/n)*(-(u^(j+1)).re)*n =
      -2*∑ j ∈ range n,((n:ℝ)-(j+1))*(u^(j+1)).re := by
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    rw [mul_right_comm _ _ (n:ℝ),mul_assoc 2,sub_mul,one_mul,div_mul_cancel₀ _ (ne_of_gt p)]
    ring
  linarith only [e]

theorem weighted_moment (n : ℕ) (hn : 1≤n) (tot : ∑ i ∈ E,w i=1)
    (h : ∀ i ∈ E,Complex.abs (z i)=1) :
    1-B E w z n=∑ j ∈ range n,2*(1-((j:ℝ)+1)/n)*moment E w z (j+1) := by
  calc
    _ = ∑ i ∈ E,w i*(1-H (z i) n) := by
      simp only [B,mul_sub,mul_one,sum_sub_distrib,tot]
    _ = ∑ i ∈ E,∑ j ∈ range n,2*(1-((j:ℝ)+1)/n)*(w i*(-(z i^(j+1)).re)) := by
      apply sum_congr rfl
      intro i hi
      rw [one_point _ _ hn (h i hi),mul_sum]
      exact sum_congr rfl (fun j _ => by ring)
    _ = _ := by rw [sum_comm];simp only [moment,mul_sum]

theorem difference (n : ℕ) (hn : 1≤n) (tot : ∑ i ∈ E,w i=1)
    (h : ∀ i ∈ E,Complex.abs (z i)=1) :
    F E w z (n+1)-F E w z n=(1-B E w z (n+1))*rate (n+1) := by
  rw [weighted_moment E w z (n+1) (by omega) tot h,F,F,sum_range_succ,Nat.cast_succ,
      show weight ((n:ℝ)+1) ((n:ℝ)+1)=0 by simp [weight],zero_mul,add_zero,
      ←sum_sub_distrib,sum_mul,sum_range_succ,div_self (by positivity : (n:ℝ)+1≠0),
      sub_self,mul_zero,zero_mul,zero_mul,add_zero]
  apply sum_congr rfl
  intro j hj
  have le : (j:ℝ)+1≤n := by exact_mod_cast (mem_range.mp hj)
  rw [←sub_mul,cascade _ _ (by linarith [Nat.cast_nonneg (α:=ℝ) j]) le]
  ring

theorem telescope (N m : ℕ) (hn : 1≤N) (tot : ∑ i ∈ E,w i=1)
    (h : ∀ i ∈ E,Complex.abs (z i)=1) :
    (∑ j ∈ range m,chunk (B E w z) N j)=F E w z (N+m)-F E w z N := by
  induction m with
  | zero => simp
  | succ j ih =>
    rw [sum_range_succ,ih,chunk,←Nat.add_assoc]
    have d := difference E w z (N+j) (by omega) tot h
    rw [Nat.cast_add] at d
    linarith only [d]

theorem error (N : ℕ) (hn : 1≤N) (tot : ∑ i ∈ E,w i=1)
    (hw : ∀ i ∈ E,0≤w i) (h : ∀ i ∈ E,Complex.abs (z i)=1)
    (mag : ∀ n : ℕ,2≤n →
      ∑ i ∈ E,w i*((1+((1-1/(n:ℝ):ℝ):ℂ)*z i)/(1-((1-1/(n:ℝ):ℝ):ℂ)*z i)).re ≤ 1)
    (L : ℝ) (id : Tendsto (F E w z) atTop (𝓝 L)) :
    -3/2*mass N≤L-F E w z N ∧ L-F E w z N≤mass N ∧
    Summable (fun j => |chunk (B E w z) N j|) := by
  have b (n : ℕ) (p : 2≤n) := fejer_average E w z n p hw h (mag n p)
  apply Tails202.bound (B E w z) b N hn (L-F E w z N)
  simp_rw [telescope E w z N _ hn tot h]
  have r : Tendsto (fun m : ℕ => N+m) atTop atTop :=
    tendsto_atTop_mono (fun m => Nat.le_add_left m N) tendsto_id
  exact (id.comp r).sub tendsto_const_nhds

#print axioms one_point
#print axioms weighted_moment
#print axioms difference
#print axioms telescope
#print axioms error
end
end Bridge202
