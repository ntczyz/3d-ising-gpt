import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Ring
set_option autoImplicit false
namespace Lattice220
open Finset
variable {I : Type} [Fintype I]

def cost (d a : I→ℕ) := ∑i,d i*a i

theorem uniqueDiv (B x y a b : ℕ) (h : x+B*a=y+B*b) (p : x<B) (q : y<B) :
    x=y ∧ a=b := by
  have z := congrArg (fun n=>n%B) h
  simp only [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt p,Nat.mod_eq_of_lt q] at z
  subst y
  exact ⟨rfl,Nat.eq_of_mul_eq_mul_left (by omega) (Nat.add_left_cancel h)⟩

theorem addOne [DecidableEq I] (w : I→ℕ) (a : I) (B : ℕ) (v : I→ℕ) :
    cost (fun i=>w i+if i=a then B else 0) v=cost w v+B*v a := by
  simp only [cost,add_mul,ite_mul,zero_mul,sum_add_distrib,sum_ite_eq',mem_univ,if_true]

theorem partialSep (S : Finset (I→ℕ)) (T : Finset I) :
    ∃d:I→ℕ,∀a∈S,∀b∈S,cost d a=cost d b→∀i∈T,a i=b i := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨fun _=>0,by simp⟩
  | @insert i T _ ih =>
    obtain ⟨w,e⟩ := ih
    let B := S.sup (cost w)+1
    refine ⟨fun j=>w j+if j=i then B else 0,?_⟩
    intro a ha b hb k j pj
    rw [addOne,addOne] at k
    obtain ⟨u,v⟩ := uniqueDiv _ _ _ _ _ k
      (Nat.lt_succ_of_le (le_sup (f:=cost w) ha)) (Nat.lt_succ_of_le (le_sup (f:=cost w) hb))
    rcases mem_insert.mp pj with rfl|g
    · exact v
    · exact e _ ha _ hb u _ g

theorem supportSep (S : Finset (I→ℕ)) :
    ∃d:I→ℕ,Set.InjOn (cost d) S := by
  obtain ⟨d,e⟩ := partialSep S univ
  exact ⟨d,fun a ha b hb h=>funext fun i=>e a ha b hb h i (mem_univ _)⟩

theorem costScale (u d a : I→ℕ) (B : ℕ) :
    cost (fun i=>B*d i+2*u i) a = 2*cost u a+B*cost d a := by
  simp only [cost,add_mul,mul_assoc,sum_add_distrib,←mul_sum]
  exact Nat.add_comm _ _

theorem capMax (S : Finset (I→ℕ)) (u : I→ℕ) :
    ∃B:ℕ,0<B ∧ (∀i,2*u i<B) ∧ (∀a∈S,2*cost u a<B) := by
  refine ⟨2*univ.sup u+2*S.sup (cost u)+1,by omega,?_,?_⟩
  · intro i
    have := le_sup (f:=u) (mem_univ i)
    omega
  · intro a b
    have := le_sup (f:=cost u) b
    omega

theorem labelled (S : Finset (I→ℕ)) (d : I→ℕ) :
    ∃B:ℕ,0<B ∧ ∃u:I→ℕ,(∀i,2*u i<B) ∧
      Set.InjOn (cost (fun i=>B*d i+2*u i)) S := by
  obtain ⟨u,h⟩ := supportSep S
  obtain ⟨B,j,p,q⟩ := capMax S u
  refine ⟨B,j,u,p,?_⟩
  intro a ha b hb e
  rw [costScale,costScale] at e
  have z := (uniqueDiv _ _ _ _ _ e (q a ha) (q b hb)).1
  exact h ha hb (Nat.eq_of_mul_eq_mul_left (by decide) z)

#print axioms uniqueDiv
#print axioms addOne
#print axioms partialSep
#print axioms supportSep
#print axioms costScale
#print axioms capMax
#print axioms labelled
end Lattice220
