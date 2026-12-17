import Axis227
set_option autoImplicit false
namespace Six227
open GraphSources105 Finset Field223 Infra226
noncomputable section
variable {V : Type} [DecidableEq V] [Fintype V]

theorem trueMean (J : V→V→ℝ) (h : V→ℝ) :
    (∑i,Ferro198.mean (weight univ J h) (site i))=mean univ J h (fun _=>1) := by
  simp only [Ferro198.mean,Ferro198.mass,Ferro198.mom,unitChi,mean,Field223.raw,id_eq,
    linear,one_mul,partition,←sum_div,mul_sum]
  rw [sum_comm]
  simp only [mul_comm (spin _ _) _]

theorem permBound [Nonempty V] (T : Fin 3→V≃V) (K h m : ℝ) (k : 0≤K) (l : 0<h)
    (mu : mean univ (sumJ T K) (ray h (fun _=>1)) (fun _=>1)=(Fintype.card V:ℝ)*m) :
    0<m ∧ 4*(1/5-K)≤h/m := by
  rw [←trueMean,←permWeight] at mu
  have r := realBounds Prod.snd (stub T) univ K h k l (fun j=>(six T j).le)
  have p : 0<(Fintype.card V:ℝ) := by exact_mod_cast Fintype.card_pos
  have g := sum_pos (s:=univ) (fun i _=>(r i).1) univ_nonempty
  rw [mu] at g
  have a : 0<m := pos_of_mul_pos_right g p.le
  refine ⟨a,(le_div_iff a).mpr ?_⟩
  have t := sum_le_sum (s:=univ) (fun i _=>(r i).2)
  rw [←mul_sum,mu,sum_const,card_univ,nsmul_eq_mul] at t
  exact (mul_le_mul_left p).mp (by linarith only [t])

#print axioms trueMean
#print axioms permBound
end
end Six227
