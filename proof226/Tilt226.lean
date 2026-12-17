import Moment226
set_option autoImplicit false
namespace Infra226
open Real Finset Field223
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]

def deformed (S : Finset V) (J : V→V→ℝ) (p : V→ℝ) (cost : ℝ) :=
  partition S J p*exp (-cost/2)

theorem constantDom (S : Finset V) (J : V→V→ℝ) (m a h N s : ℝ)
    (p : 0<h) (i : a*m=h)
    (mu : mean S J (ray h (fun _=>1)) (fun _=>1)=N*m) (f : ∀i j,0≤J i j) :
    deformed S J (ray (a*s) (fun _=>1)) (N*a*s^2)≤
      deformed S J (ray h (fun _=>1)) (N*a*m^2) := by
  have t := tiltField S J (a*s) h p (fun _=>1) (fun _=>zero_le_one) f
  rw [mu] at t
  have e : N*m/(2*h)*((a*s)^2-h^2)=N*a*s^2/2-N*a*m^2/2 := by
    rw [div_mul_eq_mul_div,div_eq_iff (by positivity),←i]
    ring
  rw [e] at t
  unfold deformed
  have g := partitionPos S J (ray h (fun _=>1))
  have v := partitionPos S J (ray (a*s) (fun _=>1))
  apply (log_le_log_iff (mul_pos v (exp_pos _)) (mul_pos g (exp_pos _))).mp
  rw [log_mul v.ne' (exp_ne_zero _),log_mul g.ne' (exp_ne_zero _),log_exp,log_exp]
  linarith only [t]

theorem gradientSquare (s t a b : ℝ) (h : s^2=1) (g : t^2=1) :
    s*t+(s-t)*(a-b)-(a-b)^2/2=1-((s-a)-(t-b))^2/2 := by linarith only [h,g]

theorem additiveEnergy (S : Finset V) (J : V→V→ℝ) (h u : V→ℝ) (s : V→Bool) (t : ℝ) :
    energy S J (fun i=>h i+t*u i) s=energy S J h s+t*linear S u s := by
  unfold energy linear
  rw [mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro i _
  ring

theorem normChallenge (S : Finset V) (J : V→V→ℝ) (h u : V→ℝ) (b a c : ℝ)
    (p : ∀t, deformed S J (fun i=>h i+t*u i) (b+2*t*c+t^2*a)≤deformed S J h b) :
    ∀t, (∑s,weight S J h s*exp (t*(linear S u s-c)))≤partition S J h*exp (a*t^2/2) := by
  intro t
  have v := mul_le_mul_of_nonneg_right (p t) (exp_pos ((b+a*t^2)/2)).le
  unfold deformed at v
  rw [mul_assoc,←exp_add,mul_assoc (partition S J h),←exp_add,
    show -(b+2*t*c+t^2*a)/2+(b+a*t^2)/2= -(t*c) by ring,
    show -b/2+(b+a*t^2)/2=a*t^2/2 by ring] at v
  apply le_trans _ v
  rw [partition,sum_mul]
  apply le_of_eq
  apply sum_congr rfl
  intro s _
  rw [weight,weight,←exp_add,←exp_add,additiveEnergy]
  congr 1
  ring

theorem gaussianToMoment (S : Finset V) (J : V→V→ℝ) (h u : V→ℝ) (b a c : ℝ)
    (g : 0≤a)
    (p : ∀t, deformed S J (fun i=>h i+t*u i) (b+2*t*c+t^2*a)≤deformed S J h b) :
    variance S J h u≤a := by
  have v := mgf univ (weight S J h) (fun s=>linear S u s-c) a g (fun _ _=>(exp_pos _).le)
    (partitionPos S J h) (normChallenge S J h u b a c p)
  change raw S J h u (fun z=>(z-c)^2)≤partition S J h*a at v
  rw [show (fun z:ℝ=>(z-c)^2)=(fun z=>(z+ -c)^2) by rfl,weightedSquare] at v
  have e := (mul_le_mul_left (partitionPos S J h)).mp v
  linarith only [e,sq_nonneg (mean S J h u + -c)]

#print axioms constantDom
#print axioms gradientSquare
#print axioms normChallenge
#print axioms gaussianToMoment
end
end Infra226
