import Temp227
import Torus226
set_option autoImplicit false
namespace Six227
open Ferro198 GraphSources105 Finset Real
noncomputable section
variable {V : Type} [DecidableEq V] [Fintype V]

def stub (T : Fin 3→V≃V) (p : Fin 3×V) := T p.1 p.2

theorem six (T : Fin 3→V≃V) (i : V) : deg Prod.snd (stub T) univ i=6 := by
  have r (a : Fin 3) : (∑x,if i=T a x then (1:ℕ) else 0)=1 := by
    rw [Equiv.sum_comp (T a) (fun x=>if i=x then (1:ℕ) else 0)]
    simp
  simp only [deg,Fintype.sum_prod_type,ends,stub,sum_add_distrib,r]
  simp

def axis (K : ℝ) (e : V≃V) (i j : V) :=
  (if j=e i then K/2 else 0)+(if i=e j then K/2 else 0)

theorem along (K : ℝ) (e : V≃V) (s : V→ℝ) :
    (∑i,∑j,s i*(axis K e i j*s j))=K*∑i,s i*s (e i) := by
  have y : (∑i,∑j,s i*((if i=e j then K/2 else 0)*s j))=
      ∑i,∑j,s j*((if j=e i then K/2 else 0)*s i) := sum_comm
  simp only [axis,add_mul,mul_add,sum_add_distrib]
  rw [y,←sum_add_distrib,mul_sum]
  apply sum_congr rfl
  intro i _
  simp [ite_mul,mul_ite]
  ring

def sumJ (T : Fin 3→V≃V) (K : ℝ) (i j : V) := ∑a,axis K (T a) i j

theorem permWeight (T : Fin 3→V≃V) (K h : ℝ) :
    thermal univ site h univ (fun e=>ends e.2 (stub T e)) K=
    Field223.weight univ (sumJ T K) (Infra226.ray h (fun _=>1)) := by
  funext s
  have r : Field223.energy univ (sumJ T K) 0 s=
      K*∑a,∑i,Field223.spin s i*Field223.spin s (T a i) := by
    simp only [Field223.energy,Pi.zero_apply,zero_add,sumJ,Fin.sum_univ_three,
      add_mul,mul_add,mul_sum,sum_add_distrib]
    rw [along,along,along]
    simp only [mul_sum]
  simp only [thermal,Field223.weight,Infra226.rayEnergy,r,Fintype.sum_prod_type,
    unitChi,one_edge,stub,Field223.linear,one_mul]
  congr 1
  exact add_comm _ _

#print axioms six
#print axioms along
#print axioms permWeight
end
end Six227
