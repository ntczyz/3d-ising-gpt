import Mirror150AnchorStep
import IsingPair150
open scoped BigOperators Matrix
open Finset Pauli149 Tile148 Return150 IsingPair150
noncomputable section
namespace Mirror150.Anchor
variable {I : Type*} [Fintype I] [DecidableEq I]

def rev (x : Config I) : Config I := fun i => !(x i)
theorem twice (x : Config I) : rev (rev x)=x := by funext i; simp [rev]
theorem rev_sum (f : Config I → ℝ) : (∑ x, f (rev x)) = ∑ x, f x :=
  Equiv.sum_comp (⟨rev,rev,twice,twice⟩ : Config I ≃ Config I) f

theorem flip_T (t q : ℝ) (E : Finset (I × I)) (x y : Config I) :
    T t q E (rev x) (rev y) = T t q E x y := by
  have h (z : Config I) : half q E (rev z) = half q E z := by
    unfold half boltzmann
    apply congrArg Real.sqrt
    apply prod_congr rfl
    intro u _
    cases a : z u.1 <;> cases b : z u.2 <;> simp [rev,a,b]
  have v : V t (rev x) (rev y)=V t x y := by
    apply prod_congr rfl
    intro i _
    cases hx : x i <;> cases hy : y i <;> simp [rev,edge,spin,hx,hy]
  simp only [T,Matrix.mul_diagonal,Matrix.diagonal_mul,h,v]

theorem even_state {t q α : ℝ} {E : Finset (I × I)} {h : Config I → ℝ}
    (p : PositivePair t q E α h) (ht : 0<t) (lt : t<1) (hq : 1≤q) (x : Config I) :
    h (rev x)=h x := by
  have k : PositivePair t q E α (fun z => h (rev z)) := by
    refine ⟨p.root,fun _ => p.positive _,?_,?_⟩
    · exact (rev_sum (fun z => h z * h z)).trans p.unit
    intro z
    rw [←p.eigen]
    unfold act
    rw [←rev_sum (fun y => T t q E (rev z) y * h y)]
    simp only [flip_T]
  exact congrFun (single_pair ht lt hq k p).2 x

def both (M : Mat I) : Mat I := Matrix.of fun x y => M x y + M (rev x) y
def anchor (M : Mat I) (a : I) : Mat I := gate (pin a) * both M * gate (pin a)

theorem anchor_bias {M : Mat I} {r : Config I → Prop} {i a : I} {c : ℝ}
    (b : Bias M (changeAt i) r c) (ne : i ≠ a) : Bias (anchor M a) (changeAt i) r c := by
  have h : Bias (both M) (changeAt i) r c := by
    intro x y hy
    rw [both,Matrix.of_apply,Matrix.of_apply,mul_add]
    exact add_le_add (b x _ hy) (b (rev x) _ hy)
  exact (h.mult (positive_gate _)).project (pin_other ne)

theorem anchor_pos {M : Mat I} (h : Positive M) (a : I) : Positive (anchor M a) :=
  positive_mul (positive_mul (positive_gate _) (fun x y => add_nonneg (h x y) (h (rev x) y)))
    (positive_gate _)

theorem anchor_supp (M : Mat I) (a : I) : Supported (anchor M a) (pin a) := by
  intro i j e
  simp [anchor,gate,Matrix.mul_diagonal,e]

theorem anchor_eigen {t q α : ℝ} {E : Finset (I × I)} {h : Config I → ℝ}
    (p : PositivePair t q E α h) (ht : 0<t) (lt : t<1) (hq : 1≤q) (a : I) (x : Config I) :
    (anchor (T t q E) a *ᵥ h) x = if pin a x then α*h x else 0 := by
  simp only [anchor,gate,Matrix.mulVec,Matrix.dotProduct,Matrix.mul_diagonal,
    Matrix.diagonal_mul,both,Matrix.of_apply]
  cases pin a x
  · simp
  simp only [ite_true,one_mul,add_mul,sum_add_distrib]
  rw [←rev_sum (fun y => T t q E (rev x) y * (if pin a y then 1 else 0) * h y)]
  rw [←sum_add_distrib,←p.eigen]
  apply sum_congr rfl
  intro y _
  rw [flip_T,even_state p ht lt hq]
  cases z : y a <;> simp [pin,rev,z]

#print axioms even_state
#print axioms anchor_bias
#print axioms anchor_eigen
end Mirror150.Anchor
