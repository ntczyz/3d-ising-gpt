import Degree227
import Uniform226
import Heat226
set_option autoImplicit false
namespace Six227
open Ferro198 GraphSources105 Finset Real
noncomputable section
variable {V I : Type} [DecidableEq V] [Fintype V]

theorem tbound (x : ℝ) (h : 0≤x) : tanh x≤x := by
  rcases h.eq_or_lt with u|u
  · simp [←u]
  let f := fun z : ℝ=>z*(exp z+exp (-z))-(exp z-exp (-z))
  let v := fun z : ℝ=>z*(exp z-exp (-z))
  have g (y : ℝ) : HasDerivAt f (v y) y := by
    have i := hasDerivAt_id' y
    have d := (i.mul (i.exp.add i.neg.exp)).sub (i.exp.sub i.neg.exp)
    dsimp only [f,v]
    convert d using 1
    ring
  obtain ⟨c,y,r⟩ := Infra226.derivativeBand f v 0 x u g
  have w : 0≤v c := mul_nonneg y.1.le (sub_nonneg.mpr (exp_le_exp.mpr (by linarith [y.1])))
  have q := mul_nonneg h w
  rw [tanh_eq_sinh_div_cosh,div_le_iff (cosh_pos x),sinh_eq,cosh_eq]
  simp only [f,neg_zero,zero_mul,sub_self,sub_zero] at r
  linarith only [r,q]

theorem lowerAll (a b : I→V) (E : Finset I) (K h : ℝ) (k : 0≤K) (l : 0≤h) (i : V) :
    tanh h ≤ mean (law a b E K h) (site i) := by
  have y : base univ site h=law a b ∅ K h := by
    funext s
    simp only [law,insertAll,prod_empty,mul_one]
  have r := isolate a b ∅ K h k l i (by simp)
  rw [←r,←y]
  have p := tanh_bounds l
  have u : Ferro (base (univ : Finset V) site h) := ferro_grows Ferro.init (add_all _ _ _ _ p.1 p.2)
  exact grows u (add_all _ _ _ _ (tanh_bounds k).1 (tanh_bounds k).2) _

theorem realBounds (a b : I→V) (E : Finset I) (K h : ℝ) (k : 0≤K) (l : 0<h)
    (d : ∀j,deg a b E j≤6) (i : V) :
    0<mean (thermal univ site h E (fun e=>ends (a e) (b e)) K) (site i) ∧
    4*(1/5-K)*mean (thermal univ site h E (fun e=>ends (a e) (b e)) K) (site i)≤h := by
  classical
  rw [measured]
  let M := mean (law a b E K h) (site i)
  have m : 0<M := (tanh_positive l).trans_le (lowerAll a b E K h k l.le i)
  refine ⟨m,(le_div_iff m).mp ?_⟩
  apply Infra226.effectiveMass h M (tanh K) K m l.le (tanh_bounds k).1 (tbound K k)
  intro u
  have z := (subDegree a b E K h k l.le u d i).2
  have r : (deg a b E i:ℝ)≤6 := by exact_mod_cast d i
  have v := (tanh_bounds k).1
  have g := mul_le_mul_of_nonneg_left (tbound h l.le) (show 0≤1+tanh K by linarith only [v])
  exact le_trans z (le_trans (by
    linarith only [mul_le_mul_of_nonneg_right r (mul_nonneg v (tanh_bounds l.le).1)] :
    (1-5*tanh K+deg a b E i*tanh K)*tanh h≤(1+tanh K)*tanh h) g)

#print axioms tbound
#print axioms lowerAll
#print axioms realBounds
end
end Six227
