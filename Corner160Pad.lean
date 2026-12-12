import Corner160Iter
import Bridge160Box
open Finset Tile148 Classical Bridge160
open scoped BigOperators
noncomputable section
namespace Fold160
variable {I J : Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

theorem pad {f : I → J} (inj : Function.Injective f) (w : Config I → ℝ) :
    (∑ y : Config J, w (y ∘ f)) =
      2^(Fintype.card J-Fintype.card I) * ∑ x,w x := by
  let A := {j : J // ¬ j ∈ Set.range f}
  let e : I ⊕ A ≃ J :=
    (Equiv.sumCongr (Equiv.ofInjective f inj) (Equiv.refl A)).trans
      (Equiv.sumCompl (fun j => j ∈ Set.range f))
  let g : Config I × Config A ≃ Config J :=
    (Equiv.sumArrowEquivProdArrow I A Bool).symm.trans (e.arrowCongr (Equiv.refl Bool))
  have h (x : Config I) (z : Config A) : g (x,z) ∘ f = x := by
    funext i
    change ((Equiv.sumArrowEquivProdArrow I A Bool).symm (x,z)) (e.symm (e (Sum.inl i)))=x i
    rw [Equiv.symm_apply_apply]
    rfl
  have ca : Fintype.card A=Fintype.card J-Fintype.card I := by
    have eq := Fintype.card_congr e
    rw [Fintype.card_sum] at eq
    omega
  rw [←Equiv.sum_comp g,Fintype.sum_prod_type]
  simp only [h,sum_const,card_univ,nsmul_eq_mul,Config,Fintype.card_fun,Fintype.card_bool,
    Nat.cast_pow,Nat.cast_ofNat,ca,←mul_sum]

variable {a b c p q r n : ℕ}
def idx (p q r : ℕ) : Digits p q r ≃ Fin (p+(q+r)) :=
  (Equiv.sumCongr (Equiv.refl (Fin p)) finSumFinEquiv).trans finSumFinEquiv

def point (p q r : ℕ) (x : Box a b c) : Node (p+(q+r)) := encode p q r x ∘ (idx p q r).symm

theorem point_inj (ha : a≤2^p) (hb : b≤2^q) (hc : c≤2^r) :
    Function.Injective (point (a:=a) (b:=b) (c:=c) p q r) := by
  intro x y h
  apply box_inj ha hb hc
  funext i
  simpa only [point,Function.comp_apply,Equiv.symm_apply_apply] using congrFun h (idx p q r i)

theorem step_bit (ha : a≤2^p) (hb : b≤2^q) (hc : c≤2^r)
    (x y : Box a b c) (f : forward x y) :
    ∃ i,toggle i (point p q r x) = point p q r y := by
  obtain ⟨k,h,z⟩ := forward_one ha hb hc f
  refine ⟨idx p q r k,?_⟩
  funext j
  obtain ⟨l,rfl⟩ := (idx p q r).surjective j
  simp only [toggle,point,Function.comp_apply,Equiv.symm_apply_apply,Equiv.apply_eq_iff_eq]
  by_cases g : l=k
  · subst l
    rw [if_pos rfl]
    cases h1 : encode p q r x k <;> cases h2 : encode p q r y k <;> simp_all
  · rw [if_neg g,z l g]

#print axioms pad
#print axioms point_inj
#print axioms step_bit
end Fold160
