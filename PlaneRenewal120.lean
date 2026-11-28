import Double105
import Mathlib.Tactic.FieldSimp

namespace PlaneRenewal120
open Finset BigOperators
noncomputable section
variable {ι : Type*} [Fintype ι]

def dot (g m : ι → ℝ) : ℝ := ∑ i,g i*m i
def step (d g : ι → ℝ) (G : ι → ι → ℝ) (m : ι → ℝ) (i : ι) :=
  d i*∑ j,(G i j-g i*g j)*m j

theorem centered (d g : ι → ℝ) (G : ι → ι → ℝ) (m : ι → ℝ) (L : ℝ)
    (vac : L=1+dot g m) (eigen : ∀ i,L*m i=d i*(g i+∑ j,G i j*m j)) (i : ι) :
    L*m i=L*(d i*g i)+step d g G m i := by
  have h : (∑ j,(G i j-g i*g j)*m j) = (∑ j,G i j*m j)-g i*dot g m := by
    simp only [sub_mul,Finset.sum_sub_distrib,dot,Finset.mul_sum,mul_assoc]
  rw [eigen,step,h,vac]
  ring

theorem physical_covariance {V I : Type*} [Fintype V] [DecidableEq V] [DecidableEq I]
    (E : Finset I) (a b : I → V) (K : ℝ) (hk : 0≤K) (p q : V → ℕ)
    (z : 0<GraphSources105.gibbs E a b K (fun _ => 0)) :
    let g := fun r => GraphSources105.gibbs E a b K r /
      GraphSources105.gibbs E a b K (fun _ => 0)
    0 ≤ g (fun v => p v+q v) - g p*g q := by
  dsimp only
  have h := Double105.covariance E a b K hk p q
  apply sub_nonneg.mpr
  rw [div_mul_div_comm]
  apply (div_le_div_iff (mul_pos z z) z).2
  nlinarith only [mul_nonneg z.le (sub_nonneg.mpr h)]

theorem positive_step (d g : ι → ℝ) (G : ι → ι → ℝ) (hd : ∀ i, 0≤d i)
    (hc : ∀ i j,g i*g j≤G i j) {m n : ι → ℝ} (h : ∀ i,m i≤n i) (i : ι) :
    step d g G m i ≤ step d g G n i := by
  apply mul_le_mul_of_nonneg_left _ (hd i)
  exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h j) (sub_nonneg.mpr (hc i j))

theorem contraction (m d g z δ : ℝ) (fixed : m=d*g+z)
    (hm : m≤d) (hd : 0≤d) (hg : δ≤g) (he : 0≤δ) :
    z ≤ (1-δ)*m := by
  nlinarith only [fixed,mul_nonneg hd (sub_nonneg.mpr hg),mul_nonneg he (sub_nonneg.mpr hm)]

-- r_n is the remaining mass after n steps, the scalar terms have not been rounded.
theorem tail_bound (r : ℕ → ℝ) (θ : ℝ) (ht : 0≤θ)
    (h : ∀ n,r (n+1)≤θ*r n) (n : ℕ) : r n≤θ^n*r 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    apply (h n).trans
    calc
      _ ≤ θ*(θ^n*r 0) := mul_le_mul_of_nonneg_left ih ht
      _ = _ := by ring

theorem scalar_enclosure (L acc tail t : ℝ) (eq : L=1+acc+tail)
    (lo : 0≤tail) (hi : tail≤t*(L-1)) (ht : t<1) :
    1+acc ≤ L ∧ L ≤ 1+acc/(1-t) := by
  constructor
  · linarith
  · have h : L-1≤acc/(1-t) := (le_div_iff (sub_pos.mpr ht)).2 (by nlinarith)
    linarith
theorem step_add (d g : ι → ℝ) (G : ι → ι → ℝ) (v u : ι → ℝ) :
    step d g G (v+u)=step d g G v + step d g G u := by
  funext i
  simp [step,mul_add,sum_add_distrib]

-- Positive iterates give an exact finite identity, with its own tail.
theorem finite_renewal {V : Type*} [AddCommMonoid V] (A : V →+ V) (m u : V)
    (eqn : m=u+A m) (n : ℕ) :
    m=(∑ k∈range n,A^[k] u)+A^[n] m := by
  induction n with
  | zero => simp
  | succ n ih =>
    have linear : ∀ v t : V, A^[n] (v+t)=A^[n] v+A^[n] t := by
      clear ih
      induction n with
      | zero => simp
      | succ n h => intro v t; simp only [Function.iterate_succ_apply',h,map_add]
    have rest : A^[n] m=A^[n] u + A^[n+1] m := by
      conv_lhs => rw [eqn]
      rw [linear,Function.iterate_succ_apply]
    calc
      m = _ := ih
      _ = _ := by rw [rest,sum_range_succ,add_assoc]

theorem geometric_majorant (A : (ι → ℝ) → (ι → ℝ)) (r : ℝ)
    (mon : ∀ v u : ι → ℝ,v≤u → A v≤A u)
    (lin : ∀ (c : ℝ) (v : ι → ℝ), A (c • v)=c • A v)
    (v : ι → ℝ) (bound : A v≤r • v) (hr : 0≤r) (k : ℕ) :
    A^[k] v ≤ r^k • v := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    apply (mon _ _ ih).trans
    rw [lin]
    intro i
    change r^k*(A v i) ≤ r^(k+1)*v i
    rw [pow_succ,mul_assoc]
    exact mul_le_mul_of_nonneg_left (bound i) (pow_nonneg hr k)
end
end PlaneRenewal120
