import Defect226
set_option autoImplicit false
namespace Infra226
open Finset Real Field223
variable {V B : Type} [Fintype V] [Fintype B] [DecidableEq V] [DecidableEq B]
theorem lapAffine (J : V→V→ℝ) (m t : ℝ) (u : V→ℝ) (i : V) :
    lap J (fun v=>m+t*u v) i=t*lap J u i := by
  rw [lap,lap,mul_sum]
  apply sum_congr rfl
  intro j _
  ring

theorem fullIR (J : V→V→ℝ) (ferro : ∀i j, 0≤J i j) (geo : IsReflective J B)
    (conn : ∀z : V→ℝ,(∀i j,0<J i j → z i=z j) → ∃s,z=fun _=>s)
    (m h : ℝ) (p : 0<m) (g : 0<h)
    (mu : mean univ J (ray h (fun _=>1)) (fun _=>1)=(Fintype.card V:ℝ)*m)
    (u : V→ℝ) (ω : ℝ) (s : 0≤ω) (eigen : ∀i,lap J u i=ω*u i) :
    (h/m+ω)*variance univ J (ray h (fun _=>1)) u≤∑i,(u i)^2 := by
  have x : 0<h/m+ω := by positivity
  have l (t : ℝ) (i : V) : lap J (fun v=>m+t*u v) i=t*ω*u i := by
    rw [lapAffine,eigen,mul_assoc]
  have y := massIR (trueAction J) (realPanels J ferro geo)
    (fun z d=>conn z ((equalEnds J z).mp d)) (lapNull J)
    m h (h/m) g (div_mul_cancel₀ h p.ne') ferro mu u ω x l
  rw [mul_comm,←le_div_iff x]
  exact y

#print axioms fullIR
end Infra226
