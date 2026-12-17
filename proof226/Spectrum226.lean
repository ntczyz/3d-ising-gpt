import Board226
set_option autoImplicit false
namespace Infra226
open Finset Real Field223
noncomputable section
variable {V B : Type} [Fintype V] [Fintype B] [DecidableEq V] [DecidableEq B]
variable {U : (V→ℝ)→ℝ} {J : V→V→ℝ} {L : (V→ℝ)→V→ℝ}
variable {d : (V→ℝ)→ℕ}

theorem bill (h m a ω t : ℝ) (u : V→ℝ) (i : a*m=h) (p : 0<a+ω) :
    ∑j,(m+t/(a+ω)*u j)*(h+t*u j)=
      (Fintype.card V:ℝ)*a*m^2+2*t*((m+h/(a+ω))*(∑j,u j)/2)+t^2*((∑j,(u j)^2)/(a+ω)) := by
  have b (x : ℝ) : (m+t/(a+ω)*x)*(h+t*x)=
      a*m^2+2*t*((m+h/(a+ω))*x/2)+t^2*(x^2/(a+ω)) := by
    rw [←i]
    field_simp [p.ne']
    ring
  simp only [b,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,←mul_sum,←sum_div]
  ring

theorem massIR (Q : Quadratic U J L) (P : Panels U d B)
    (conn : ∀z,d z=0 → ∃s,z=fun _=>s) (nullL : ∀s i,L (fun _=>s) i=0)
    (m h a : ℝ) (ph : 0<h) (e : a*m=h) (ferro : ∀i j,0≤J i j)
    (mu : mean univ J (ray h (fun _=>1)) (fun _=>1)=(Fintype.card V:ℝ)*m)
    (u : V→ℝ) (ω : ℝ) (p : 0<a+ω)
    (eigen : ∀t i,L (fun j=>m+t*u j) i=t*ω*u i) :
    variance univ J (ray h (fun _=>1)) u≤(∑i,(u i)^2)/(a+ω) := by
  apply gaussianToMoment _ _ _ _ ((Fintype.card V:ℝ)*a*m^2) _
    ((m+h/(a+ω))*(∑i,u i)/2) (div_nonneg (sum_nonneg (fun _ _=>sq_nonneg _)) p.le)
  intro t
  let z := fun j=>m+t/(a+ω)*u j
  have q : force L a z = fun i=>h+t*u i := by
    funext i
    dsimp only [force,z]
    rw [eigen,←e]
    field_simp [p.ne']
    ring
  have w := upperDeformed Q P conn nullL m h a ph e ferro mu z
  unfold expense at w
  rw [q] at w
  dsimp only [z] at w
  rw [bill h m a ω t u e p] at w
  simpa only [ray,mul_one] using w

#print axioms bill
#print axioms massIR
end
end Infra226
