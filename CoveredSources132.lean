import FreeState105

namespace CoveredSources132
open GraphSources105
open scoped BigOperators
noncomputable section
variable {V I : Type*} [Fintype V] [DecidableEq V] [DecidableEq I]

def base (w : ℝ) (s : Bool) : ℝ := if s then 1 else w
def active (s : Bool) : ℝ := if s then 0 else 1

/-- A two-term expansion in which every selected edge pins both endpoints minus. -/
theorem bond (K : ℝ) (s t : Bool) :
    let w := Real.exp (-2*K)
    Real.exp (K*(Incident102.sign s*Incident102.sign t)) =
      Real.exp K*((1-w^2)*active s*active t+base w s*base w t) := by
  have hw : Real.exp K*Real.exp (-2*K)=Real.exp (-K) := by
    rw [←Real.exp_add]; congr 1; ring
  cases s <;> cases t <;> simp only [Incident102.sign,base,active,ite_false,ite_true,
    Bool.false_eq_true,mul_one,one_mul,mul_zero,zero_mul,zero_add,add_zero,neg_one_mul,
    mul_neg,neg_neg,sub_add_cancel] <;> first | exact hw.symm | ring

theorem incidence (f : V → ℝ) (a b : I → V) (A : Finset I) :
    (∏ e∈A,f (a e)*f (b e))=∏ v,f v^deg a b A v := by
  classical
  have each (e : I) : f (a e)*f (b e)=∏ v,f v^ends (a e) (b e) v := by
    simp only [ends,pow_add,Finset.prod_mul_distrib]
    simp [apply_ite]
  simp_rw [each]
  rw [Finset.prod_comm]
  exact Finset.prod_congr rfl (fun v _ => Finset.prod_pow_eq_pow_sum _ _ _)

def site (w : ℝ) (t i j : ℕ) :=
  (-1:ℝ)^t*w^j + if i=0 then 1 else 0

def term (a b : I → V) (w : ℝ) (τ : V → ℕ) (E A : Finset I) :=
  (1-w^2)^A.card*∏ v,site w (τ v) (deg a b A v) (deg a b (E\A) v)

def sumEdges (E : Finset I) (a b : I → V) (w : ℝ) (τ : V → ℕ) :=
  ∑ A∈E.powerset,term a b w τ E A

theorem sum_site (w : ℝ) (t i j : ℕ) :
    (∑ s : Bool,Incident102.sign s^t*active s^i*base w s^j)=site w t i j := by
  rw [Fintype.sum_bool]
  cases i <;> simp [site,active,base,Incident102.sign,add_comm]

theorem transform (E : Finset I) (a b : I → V) (K : ℝ) (τ : V → ℕ) :
    gibbs E a b K τ = Real.exp K^E.card*sumEdges E a b (Real.exp (-2*K)) τ := by
  classical
  let w:=Real.exp (-2*K)
  let h := fun (s : V → Bool) (e : I) => active (s (a e))*active (s (b e))
  let g := fun (s : V → Bool) (e : I) => base w (s (a e))*base w (s (b e))
  have expand (s : V → Bool) :
      Real.exp (K*∑ e∈E,Incident102.sign (s (a e))*Incident102.sign (s (b e)))=
      Real.exp K^E.card*∑ A∈E.powerset,
        ((1-w^2)^A.card*∏ e∈A,h s e)*∏ e∈E\A,g s e := by
    rw [Finset.mul_sum,Real.exp_sum]
    simp_rw [bond]
    rw [Finset.prod_mul_distrib,Finset.prod_const]
    congr 1
    conv_lhs =>
      arg 2; ext e
      rw [mul_assoc (1-_)]
    rw [Finset.prod_add]
    simp only [Finset.prod_mul_distrib,Finset.prod_const,h,g,w]
  unfold gibbs sumEdges
  simp_rw [expand,←mul_assoc, mul_comm (chi τ _) (Real.exp K^E.card), mul_assoc]
  rw [←Finset.mul_sum]
  congr 1
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro A _
  have collect (s : V → Bool) :
      chi τ s*((1-w^2)^A.card*((∏ e∈A,h s e)*∏ e∈E\A,g s e)) =
      (1-w^2)^A.card*∏ v,(Incident102.sign (s v)^τ v*
        active (s v)^deg a b A v*base w (s v)^deg a b (E\A) v) := by
    dsimp only [h,g]
    rw [incidence (fun v => active (s v)),incidence (fun v => base w (s v))]
    simp only [Finset.prod_mul_distrib,chi]
    ring
  simp_rw [collect]
  rw [←Finset.mul_sum]
  have coord := Finset.prod_univ_sum (fun _ : V => (Finset.univ : Finset Bool))
    (fun v s => Incident102.sign s^τ v*active s^deg a b A v*base w s^deg a b (E\A) v)
  rw [Fintype.piFinset_univ] at coord
  rw [←coord]
  simp only [sum_site,term,w]

theorem ratio (E : Finset I) (a b : I → V) (K : ℝ) (τ : V → ℕ) :
    GibbsMono105.corr E a b K τ =
      sumEdges E a b (Real.exp (-2*K)) τ/sumEdges E a b (Real.exp (-2*K)) (fun _ => 0) := by
  rw [GibbsMono105.corr,transform,transform,mul_div_mul_left]
  exact (pow_pos (Real.exp_pos _) _).ne'

open Sparse57 (Point)
open CoreGeometry105 (level)
open CoreBox105 (retract footprint induced)
open Incident102 (tip)

def box (D : Finset Point) (d : ℕ) (w : ℝ) : ℝ :=
  if h : footprint d⊆D then
    let f := retract D ⟨level 0 0,h (by simp [footprint])⟩
    let E := induced D
    sumEdges E (fun e => f e.1) (fun e => f (tip e)) w (ends (f (level 0 0)) (f (level d 0))) /
      sumEdges E (fun e => f e.1) (fun e => f (tip e)) w (fun _ => 0)
  else 0

theorem box_exact (D : Finset Point) (d : ℕ) (K : ℝ) :
    PhysicalScale105.box D d K=box D d (Real.exp (-2*K)) := by
  unfold box PhysicalScale105.box
  split_ifs with h
  · exact ratio _ _ _ _ _
  · rfl

theorem infinite_volume (d : ℕ) (K : ℝ) (hk : 0≤K) :
    Filter.Tendsto (fun D => box D d (Real.exp (-2*K))) Filter.atTop
      (nhds (FreeState105.correlation K d)) := by
  simpa only [←box_exact] using FreeState105.exists_free K hk d

#print axioms transform
#print axioms infinite_volume
end
end CoveredSources132
