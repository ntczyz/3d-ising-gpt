import Induct228
import Mathlib.Analysis.Complex.Polynomial
import Mathlib.Algebra.BigOperators.Fin
set_option autoImplicit false
noncomputable section
namespace Audit228
open Finset Polynomial

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

theorem splitPoly (P:Polynomial ℂ) (h:P.Monic) (d:P.natDegree=Fintype.card I) :
    ∃r:I→ℂ,P=∏i,(X-C (r i)) := by
  have s := IsAlgClosed.splits P
  have l : Fintype.card I=P.roots.toList.length := by
    rw [Multiset.length_toList,splits_iff_card_roots.mp s,d]
  let e := Fintype.equivFinOfCardEq l
  let g := fun a:ℂ=>X-C a
  refine ⟨fun i=>P.roots.toList.get (e i),?_⟩
  calc
    _ = (P.roots.map g).prod := eq_prod_roots_of_monic_of_splits_id h s
    _ = (P.roots.toList.map g).prod := by
      rw [←Multiset.prod_coe,←Multiset.map_coe,Multiset.coe_toList]
    _ = _ := by
      rw [←Fin.prod_univ_get']
      exact (e.prod_comp (fun j=>g (P.roots.toList.get j))).symm

theorem rootOccurs (r:I→ℂ) (P:Polynomial ℂ) (e:P=∏i,(X-C (r i))) (i:I) :
    P.eval (r i)=0 := by
  rw [e,eval_prod]
  exact prod_eq_zero (mem_univ i) (by simp)

theorem torSplit (L:ℕ) [NeZero L] (q:ℝ) (p:0≤q) (g:q≤1) (h:1<L) :
    ∃r:Tor L→ℂ,(torPoly L q=∏i,(X-C (r i))) ∧ (∀i,Complex.normSq (r i)=1) ∧
    (∀i,axis (r i)∈Set.Ico 0 1) ∧ fold (fun i=>axis (r i)) (gas Finset.card (edges L) q) := by
  have t := polyTop (tailV L) (headV L) univ q
  obtain ⟨r,e⟩ := splitPoly _ t.1 t.2
  have a (i : Tor L) : Yang192.poly (tailV L) (headV L) (fun _=>q) univ (r i)=0 := by
    rw [←polyEval]
    exact rootOccurs r _ e i
  have b (i : Tor L) : Complex.normSq (r i)=1 :=
    Yang192.unit _ _ _ _ (noLoops L h) (fun _ _=>p) (fun _ _=>g) _ (a i)
  refine ⟨r,e,b,?_,?_⟩
  · intro i
    apply axisRange _ (b i)
    intro o
    have l := gasPos Finset.card _ q p (spinEmpty (tailV L) (headV L) univ) 1
      ⟨zero_le_one,le_refl _⟩
    have w := partitionEval (tailV L) (headV L) univ q 1
    rw [Complex.ofReal_one,←o,a,Complex.ofReal_eq_zero] at w
    exact l.ne' w
  · apply foldedRoots r _ b
    intro t
    rw [show edges L=cutSize (tailV L) (headV L) univ from rfl,partitionEval,←polyEval,e,eval_prod]
    simp

#print axioms splitPoly
#print axioms rootOccurs
#print axioms torSplit

end Audit228
end
