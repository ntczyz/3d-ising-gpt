import Corner180Local
namespace Shell182
open Finset
open scoped BigOperators
variable {R I J : Type} [CommRing R] [Fintype I]

def turn (T : I → J → R) (a : I → R) (j : J) := ∑ i, a i*T i j
def skew (a b : I → R) (i k : I) := a i*b k-b i*a k
def pair (T : I → J → R) (D : I → I → R) (j l : J) :=
  ∑ i, ∑ k, D i k*T i j*T k l

theorem propagate (T : I → J → R) (a b : I → R) (j l : J) :
    skew (turn T a) (turn T b) j l = pair T (skew a b) j l := by
  unfold turn skew pair
  rw [sum_mul,sum_mul,←sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  rw [mul_sum,mul_sum,←sum_sub_distrib]
  apply sum_congr rfl
  intros
  ring

theorem endcap (T : I → J → R) (a b : I → R) (e : I) (o : J) :
    turn T a o*b e-turn T b o*a e = ∑ i,skew a b i e*T i o := by
  unfold turn skew
  rw [sum_mul,sum_mul,←sum_sub_distrib]
  apply sum_congr rfl
  intros
  ring

theorem diagonal (a b : I → R) (e : I) : skew a b e e = 0 := by
  unfold skew
  ring

theorem vacuum (E : I → J → R) (v : I → R) (w : J → R)
    (h : ∀ i j, E i j=v i*w j) (a b : I → R) (j l : J) :
    pair E (skew a b) j l=0 := by
  rw [←propagate]
  have line (x : I → R) (k : J) : turn E x k=(∑ i,x i*v i)*w k := by
    simp only [turn,h,sum_mul,mul_assoc]
  rw [skew,line,line,line,line]
  ring

theorem shift (q d : R) (E H : I → J → R) (a b : I → R) (j l : J)
    (kill : pair E (skew a b) j l=0) :
    pair (fun i k => E i k + q*H i k) (fun i k => d*skew a b i k) j l =
    d*q*∑ i, ∑ k, skew a b i k *
      (E i j*H k l+H i j*E k l+q*H i j*H k l) := by
  have add := congrArg (fun x : R => d*x) kill
  dsimp only at add
  rw [mul_zero] at add
  symm
  rw [←zero_add (d*q*_),←add]
  simp only [pair,mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intros
  apply sum_congr rfl
  intros
  ring

#print axioms propagate
#print axioms endcap
#print axioms diagonal
#print axioms vacuum
#print axioms shift
end Shell182
