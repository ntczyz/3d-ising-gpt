import Fold162Iter
open Finset Tile148 Classical Fold160 Bridge160
open scoped BigOperators
noncomputable section
namespace Fold162
variable {a b c : ℕ}

def checker (v : Box a b c) := decide ((v.1.val+v.2.1.val+v.2.2.val)%2=1)

theorem opposite (v w : Box a b c) (h : forward v w) :
    spin (checker v)*spin (checker w) = -1 := by
  have t : checker v ≠ checker w := by
    simp only [checker,ne_eq,decide_eq_decide]
    rcases h with ⟨i,j⟩|⟨i,j,k⟩|⟨i,j,k⟩
    · rw [j];omega
    · rw [j,k];omega
    · rw [j,k];omega
  cases u : checker v <;> cases z : checker w <;> simp_all [spin]

theorem change_sign (K : ℝ) (x : Config (Box a b c)) :
    physical (-K) (Tile148.flip checker x)=physical K x := by
  apply prod_congr rfl
  intro e _
  rw [Corner160.mix_spin,Corner160.mix_spin,mul_mul_mul_comm,
    opposite e.1.1 e.1.2 e.2,neg_one_mul,neg_mul_neg]

theorem box_abs (a b c : ℕ) (K : ℝ) : boxZ a b c |K|=boxZ a b c K := by
  rcases le_total 0 K with k|k
  · rw [abs_of_nonneg k]
  rw [abs_of_nonpos k,boxZ,boxZ]
  let f := Equiv.ofBijective _ (show Function.Involutive
    (Tile148.flip (checker : Config (Box a b c))) from flip_twice _).bijective
  rw [←Equiv.sum_comp f]
  exact sum_congr rfl (fun x _ => change_sign K x)

theorem all_K {p q r : ℕ} (ha : a≤2^p) (hb : b≤2^q) (hc : c≤2^r) (K : ℝ) :
    solvePos (p+(q+r)) (Fold160.init ha hb hc |K|) =
      (2:ℝ)^(2^(p+(q+r))-a*(b*c)) * boxZ a b c K := by
  rw [real_boxes ha hb hc (abs_nonneg K),box_abs]

#print axioms opposite
#print axioms box_abs
#print axioms all_K
end Fold162
