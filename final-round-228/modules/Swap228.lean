import Edges228
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Complex.Basic
set_option autoImplicit false
noncomputable section
namespace Audit228
open Finset
variable {X D : Type} [DecidableEq X] [Fintype D] (f : X→ℕ)

open Polynomial

def cell (q:ℂ) (A:Finset X) (U:X→D→X) (S:Finset X) : Polynomial ℂ :=
  C (q^energy A U S)*Polynomial.X^S.card
def bulk (q:ℂ) (A:Finset X) (U:X→D→X) : Polynomial ℂ := ∑ S∈A.powerset,cell q A U S
def pinned (q:ℂ) (A:Finset X) (U:X→D→X) (o:X) : Polynomial ℂ :=
  ∑ S∈A.powerset, if o∈S then cell q A U S else 0

theorem cellProduct (A B:Finset X) (U V:X→D→X) (q:ℂ) (n:ℕ) (S T:Finset X) :
    (cell q A U S*cell q B V T).coeff n=
      if n=S.card+T.card then q^(energy A U S+energy B V T) else 0 := by
  rw [cell,cell,mul_mul_mul_comm,←map_mul,←pow_add,←pow_add,coeff_C_mul_X_pow]

theorem sumPairsCoeff (p q : Finset X→Polynomial ℂ) (A B:Finset X) (n:ℕ) :
    ((∑S∈A.powerset,p S)*(∑T∈B.powerset,q T)).coeff n=
      ∑w∈A.powerset×ˢ B.powerset, (p w.1*q w.2).coeff n := by
  rw [sum_mul,finset_sum_coeff,sum_product]
  exact sum_congr rfl (fun i _=>by rw [mul_sum,finset_sum_coeff])

theorem occupiedCross (o:X) (q:ℂ) (n:ℕ) (A B:Finset X) (U V:X→D→X)
    (v:f o=0) (a:∀x,f x<n→x∈A) (b:∀x,f x<n→x∈B)
    (ab:aligned f n A B U V) (ba:aligned f n B A V U) :
    ((pinned q A U o)*(bulk q B V)).coeff n=((bulk q A U)*(pinned q B V o)).coeff n := by
  classical
  unfold pinned bulk
  rw [sumPairsCoeff,sumPairsCoeff]
  apply sum_bij' (fun p _=>switch f n p) (fun p _=>switch f n p)
    (fun p h=>switchMem f n A B p a b h) (fun p h=>switchMem f n A B p a b h)
    (fun p _=>switchTwice f n p) (fun p _=>switchTwice f n p)
  rintro ⟨S,T⟩ _
  simp only [switch,ite_mul,mul_ite,zero_mul,mul_zero,apply_ite (fun z:Polynomial ℂ=>z.coeff n),
    coeff_zero,cellProduct,cardMix]
  by_cases h : n=S.card+T.card
  · have u := memRoot f T S o v
    rw [union_comm T S] at u
    have l : S.card+T.card≤n := h.ge
    simp only [swapR,if_pos l,u,energyPair f n A B U V S T ab ba l]
  · simp only [if_neg h,ite_self]

#print axioms cellProduct
#print axioms occupiedCross

end Audit228
end
