import Mirror226
set_option autoImplicit false
namespace Infra226
open Finset Real Field223
noncomputable section
variable {V B : Type} [Fintype V] [Fintype B] [DecidableEq V] [DecidableEq B]
variable {U : (V→ℝ)→ℝ} {J : V→V→ℝ} {L : (V→ℝ)→V→ℝ}
variable {d : (V→ℝ)→ℕ}

def Quadratic (U : (V→ℝ)→ℝ) (J : V→V→ℝ) (L : (V→ℝ)→V→ℝ) : Prop :=
  ∀(z : V→ℝ) (s : V→Bool), U (fun i=>spin s i-z i)=
    energy univ J (L z) s-(∑i,z i*L z i)/2

def force (L : (V→ℝ)→V→ℝ) (a : ℝ) (z : V→ℝ) := fun i=>L z i+a*z i
def expense (L : (V→ℝ)→V→ℝ) (a : ℝ) (z : V→ℝ) := ∑i,z i*force L a z i

theorem onGraph (Q : Quadratic U J L) (a : ℝ) (z : V→ℝ) :
    indexedSum U a z=deformed univ J (force L a z) (expense L a z) := by
  rw [indexedSum,deformed,partition,sum_mul]
  apply sum_congr rfl
  intro s _
  rw [sideWeight,weight,←exp_add,Q]
  have e : energy univ J (force L a z) s = energy univ J (L z) s+a*linear univ z s :=
    additiveEnergy univ J (L z) z s a
  have w : expense L a z=(∑i,z i*L z i)+a*∑i,(z i)^2 := by
    rw [expense,mul_sum,←sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [force]
    ring
  apply congrArg exp
  rw [e,w,sum_sub_distrib,←sum_div,linear]
  ring

theorem upperDeformed (Q : Quadratic U J L) (P : Panels U d B)
    (conn : ∀z,d z=0 → ∃s,z=fun _=>s) (nullL : ∀s i,L (fun _=>s) i=0)
    (m h a : ℝ) (ph : 0<h) (e : a*m=h) (ferro : ∀i j,0≤J i j)
    (mu : mean univ J (ray h (fun _=>1)) (fun _=>1)=(Fintype.card V:ℝ)*m)
    (z : V→ℝ) :
    deformed univ J (force L a z) (expense L a z)≤
      deformed univ J (ray h (fun _=>1)) ((Fintype.card V:ℝ)*a*m^2) := by
  rw [←onGraph Q]
  apply graphMax _ _ _ _ P conn _ z
  intro s
  have l : force L a (fun _=>s) = ray (a*s) (fun _=>1) := by
    funext i
    simp only [force,ray,nullL,zero_add,mul_one]
  have w : expense L a (fun _=>s)=(Fintype.card V:ℝ)*a*s^2 := by
    unfold expense
    rw [l]
    simp only [ray,mul_one,sum_const,card_univ,nsmul_eq_mul]
    ring
  rw [onGraph Q,l,w]
  exact constantDom univ J m a h _ s ph e mu ferro

#print axioms onGraph
#print axioms upperDeformed
end
end Infra226
