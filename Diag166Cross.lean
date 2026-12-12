import Mathlib.Algebra.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Basic
open Finset
open scoped BigOperators
namespace Diag166
variable {I J K G : Type*} [AddCommGroup G]

theorem cross (a : K → I) (b : K → J) (ha : Function.Surjective a) (hb : Function.Surjective b)
    (u v w : I → J → K → G)
    (pu : ∀ i j l k m, u i j k+u i l m=u i j m+u i l k)
    (pv : ∀ i l j k m, v i j k+v l j m=v i j m+v l j k)
    (pw : ∀ i l j r k, w i j k+w l r k=w i r k+w l j k)
    (h : ∀ i j k, i=a k ∨ j=b k → u i j k=0 ∧ v i j k=0 ∧ w i j k=0) :
    ∀ i j k, u i j k=0 ∧ v i j k=0 ∧ w i j k=0 := by
  intro i j k
  obtain ⟨x,ex⟩ := ha i
  obtain ⟨y,ey⟩ := hb j
  refine ⟨?_,?_,?_⟩
  · have e := pu i j (b k) k x
    rwa [(h i (b k) x (Or.inl ex.symm)).1,(h i j x (Or.inl ex.symm)).1,
      (h i (b k) k (Or.inr rfl)).1,add_zero,add_zero] at e
  · have e := pv i (a k) j k y
    rwa [(h (a k) j y (Or.inr ey.symm)).2.1,(h i j y (Or.inr ey.symm)).2.1,
      (h (a k) j k (Or.inl rfl)).2.1,add_zero,add_zero] at e
  · have e := pw i (a k) j (b k) k
    rwa [(h (a k) (b k) k (Or.inl rfl)).2.2,(h i (b k) k (Or.inr rfl)).2.2,
      (h (a k) j k (Or.inl rfl)).2.2,add_zero,add_zero] at e

theorem last [Fintype I] [DecidableEq I] (f : I → G) (z : ∑ i, f i=0) (a : I)
    (h : ∀ i, i≠a → f i=0) : ∀ i, f i=0 := by
  intro i
  by_cases k : i=a
  · subst i
    rwa [sum_eq_single a (fun j _ t => h j t) (by simp)] at z
  · exact h i k

theorem short_diagonal [Fintype I] [DecidableEq I] (a : K → I)
    (ha : Function.Surjective a) (k : K) (f : I → G) (z : ∑ i, f i=0)
    (h : ∀ j, j≠k → f (a j)=0) : ∀ i, f i=0 := by
  apply last f z (a k)
  intro i t
  obtain ⟨j,rfl⟩ := ha i
  exact h _ (fun p => t (congrArg a p))

#print axioms cross
#print axioms last
#print axioms short_diagonal
end Diag166
