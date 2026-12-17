import Fold223
import Shift223
set_option autoImplicit false
namespace Field223
open Finset Real
noncomputable section

theorem divideMix (Z Y C u A B a b : ℝ) (z : 0<Z) (i : 0<u) (j : 0<A) (k : 0<B)
    (d : 2*Z=C*(u*A+B/u)) (n : 2*Y=C*(u*(A*a)+B*b/u)) :
    Y/Z=((A/B*u^2)*a+b)/(1+A/B*u^2) := by
  rw [div_eq_div_iff z.ne' (by positivity)]
  apply mul_left_cancel₀ (show (2:ℝ)≠0 by norm_num)
  rw [←mul_assoc,n,mul_left_comm (2:ℝ) _ Z,d]
  field_simp
  ring

theorem secondLaw (a U V m n : ℝ) (h : 0<a) :
    (a*(U+m^2)+(V+n^2))/(1+a)-((a*m+n)/(1+a))^2=blend a U V (m-n) := by
  unfold blend
  field_simp
  ring

variable {V : Type} [DecidableEq V] [Fintype V] {S : Finset V} {i : V}
def odds (S : Finset V) (J : V→V→ℝ) (h : V→ℝ) (i : V) :=
  partition S J (pin J h i 1)/partition S J (pin J h i (-1))

theorem partitionStep (J : V→V→ℝ) (h : V→ℝ) (r : i∉S) :
    2*partition (insert i S) J h=exp (J i i)*(exp (h i)*partition S J (pin J h i 1)+
    partition S J (pin J h i (-1))/exp (h i)) := by
  simpa only [weightedOne] using pairFold J h h r (fun _=>1)

theorem mixRead (J : V→V→ℝ) (h c : V→ℝ) (r : i∉S) (F : ℝ→ℝ) (a b : ℝ)
    (p : raw S J (pin J h i 1) c (fun z=>F (z+c i))=partition S J (pin J h i 1)*a)
    (q : raw S J (pin J h i (-1)) c (fun z=>F (z-c i))=partition S J (pin J h i (-1))*b) :
    raw (insert i S) J h c F/partition (insert i S) J h =
    (odds S J h i*(exp (h i))^2*a+b)/(1+odds S J h i*(exp (h i))^2) := by
  have e := pairFold J h c r F
  rw [p,q] at e
  exact divideMix _ _ _ _ _ _ _ _ (partitionPos _ _ _) (exp_pos _)
    (partitionPos _ _ _) (partitionPos _ _ _) (partitionStep J h r) e

theorem mixVariance (J : V→V→ℝ) (h c : V→ℝ) (r : i∉S) :
    variance (insert i S) J h c=blend (odds S J h i*(exp (h i))^2)
      (variance S J (pin J h i 1) c) (variance S J (pin J h i (-1)) c)
      (2*c i+(mean S J (pin J h i 1) c-mean S J (pin J h i (-1)) c)) := by
  have m : 0<odds S J h i := div_pos (partitionPos _ _ _) (partitionPos _ _ _)
  have e := mixRead J h c r id _ _ (weightedShift (c i)) (by
    simp only [id_eq,sub_eq_add_neg]
    exact weightedShift (-c i))
  have g := mixRead J h c r (fun z=>z^2) _ _ (weightedSquare (c i)) (by
    simp only [sub_eq_add_neg]
    exact weightedSquare (-c i))
  rw [variance,mean,g,e,secondLaw _ _ _ _ _ (by positivity)]
  congr 1
  ring

#print axioms divideMix
#print axioms secondLaw
#print axioms partitionStep
#print axioms mixRead
#print axioms mixVariance
end
end Field223
