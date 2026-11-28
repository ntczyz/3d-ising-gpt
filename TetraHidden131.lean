import TetraGauge131
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.IntervalCases

namespace TetraHidden131
open scoped BigOperators Matrix
open TetraPort131 TetraGauge131 Matrix
noncomputable section
variable {F : Type} [Field F]

-- Padding a two-term separation on a 2|2 cut by a fixed rank-two projector.
def pad : Four F := parityFlat 1 0 1 0 0 0 0 0
def cols (u x : Fin 4 → F) : Four F := fun i => ![u i,0,x i,0]
def rows (v y : Fin 4 → F) : Four F := ![v,0,y,0]
theorem two_terms (u v x y : Fin 4 → F) :
    (fun i j => u i*v j+x i*y j : Four F)=(cols u x*(pad : Four F)*rows v y : Four F) := by
  ext i j
  change _ = (cols u x*(pad : Four F)*rows v y : Four F) i j
  rw [Matrix.mul_apply]
  simp only [Matrix.mul_apply,Fin.sum_univ_four]
  simp [cols,pad,rows,parityFlat]
  exact Or.inl (Or.inr rfl)

theorem no_two (w : F) (hw : witness w≠0) (u v x y : Fin 4 → F) :
    flat (cube w) ≠ (fun i j => u i*v j+x i*y j) := by
  intro eqn
  rw [two_terms] at eqn
  have hp : (pad : Four F).adjugate=0 := pf_adj _ _ _ _ _ _ _ _ (by simp) (by simp)
  have e := congrArg Matrix.adjugate eqn
  rw [Matrix.adjugate_mul_distrib,Matrix.adjugate_mul_distrib,hp,zero_mul,mul_zero,physical_flat] at e
  exact hw ((minor (1+w^3) (w+w^2)).symm.trans (congrArg (fun m : Four F => m 3 3) e))

def A (x : ℝ) := (x+1)^2/(x^2+2*x+3)
def U (x : ℝ) := (x^3+x^2+x-1)/2
def R (x : ℝ) := U x+Real.sqrt ((U x)^2-1)
def B (x : ℝ) := 1/((x^2+2*x+3)*(R x)^2)
theorem parameters {x : ℝ} (hx : 1<x) :
    0<A x ∧ 0<B x ∧ 1<R x ∧ 1+(R x)^2=2*U x*R x := by
  have den : 0<x^2+2*x+3 := by positivity
  have u : 1<U x := by
    have t := mul_pos (sub_pos.mpr hx) den
    unfold U; linarith only [t]
  have rad : 0≤(U x)^2-1 := by nlinarith only [u,sq_nonneg (U x-1)]
  have r : 1<R x := by
    dsimp [R]; linarith only [u,Real.sqrt_nonneg ((U x)^2-1)]
  refine ⟨div_pos (by positivity) den,div_pos (by norm_num) (mul_pos den (pow_pos (by linarith) _)),r,?_⟩
  unfold R
  nlinarith only [Real.sq_sqrt rad]

theorem mixture {x : ℝ} (hx : 1<x) {k : Nat} (hk : k≤4) :
    weightClass (x^4) x 1 k=A x+B x*((R x)^k+(R x)^(4-k)) := by
  let r := R x
  have base : 1+r^2=2*U x*r := (parameters hx).2.2.2
  have rp : 0<r := by linarith only [(parameters hx).2.2.1]
  have d : (x^2+2*x+3)≠0 := by positivity
  have r1 : r+r^3=2*U x*r^2 := by linear_combination r*base
  have r4 : 1+r^4=(4*(U x)^2-2)*r^2 := by
    nlinarith only [congrArg (fun z : ℝ => z^2) base]
  change weightClass (x^4) x 1 k=A x+B x*(r^k+r^(4-k))
  interval_cases k <;> norm_num [weightClass]
  all_goals first | rw [r4] | rw [r1] | rw [add_comm (r^4) 1,r4] | rw [add_comm (r^3) r,r1] | skip
  all_goals unfold A B; change _ = (x+1)^2/(x^2+2*x+3)+1/((x^2+2*x+3)*r^2)*_
  all_goals try unfold U
  all_goals field_simp [d,rp.ne']; ring

def feature (s : Fin 4 → Bool) (r : ℝ) (v : Bool) :=
  ∏ i,if s i=v then r else 1
theorem feature_formula (s : Fin 4 → Bool) (r : ℝ) :
    feature s r true=r^(count s) ∧ feature s r false=r^(4-count s) ∧ count s≤4 := by
  simp only [feature,count,Fin.prod_univ_four,Fin.sum_univ_four]
  cases s 0 <;> cases s 1 <;> cases s 2 <;> cases s 3 <;> norm_num [Bool.toNat] <;> ring

theorem physical_mixture (w : ℝ) (hw : 0<w) (h1 : w<1) :
    ∃ a c r : ℝ,0<a ∧ 0<c ∧ 1<r ∧ ∀ s,cube w s=a+c*feature s r true+c*feature s r false := by
  let b := w+w^2
  let x := (1+w^3)/b
  have hb : 0<b := by dsimp [b]; positivity
  have hx : 1<x := by
    apply (lt_div_iff hb).mpr
    have h := mul_pos (show 0<1+w by linarith) (pow_pos (sub_pos.mpr h1) 2)
    dsimp [b]; linarith only [h]
  have id : x*b=1+w^3 := by dsimp only [x]; field_simp
  obtain ⟨apos,cpos,rr,_⟩ := parameters hx
  refine ⟨b^4*A x,b^4*B x,R x,mul_pos (pow_pos hb _) apos,mul_pos (pow_pos hb _) cpos,rr,?_⟩
  intro s
  have fe := feature_formula s (R x)
  rw [classes,fe.1,fe.2.1,←id]
  change weightClass ((x*b)^4) ((x*b)*b^3) (b^4) (count s)=_
  calc
    _ = b^4*weightClass (x^4) x 1 (count s) := by
      unfold weightClass
      split
      · ring
      · split <;> ring
    _ = _ := by rw [mixture hx fe.2.2]; ring
end
end TetraHidden131
