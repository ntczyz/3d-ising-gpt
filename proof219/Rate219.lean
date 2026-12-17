import Bits219
import Mathlib.Data.Finset.Powerset
set_option autoImplicit false
namespace Port219
variable {A : Type} {n : ℕ}

def earlier (x y : Fin n→A) (k : Fin n) := ∀j<k, x j=y j

theorem independent {X : Type} (s : (Fin n→A)→X)
    (h : ∀x y, s x=s y → ∀k,earlier x y k→x k=y k) :
    Function.Injective s := by
  intro x y p
  have e : ∀m:ℕ,∀i:Fin n, i.val<m → x i=y i := by
    intro m
    induction m with
    | zero => intro i b; omega
    | succ m ih =>
      intro i b
      apply h x y p
      intro j q
      apply ih
      change j.val<i.val at q
      omega
  exact funext fun i=>e n i i.isLt

theorem invert [AddGroup A] [Fintype A] (f : (Fin n→A)→Fin n→A)
    (h : ∀x y k,earlier x y k→f x k=f y k) :
    Function.Bijective (fun x k => x k+f x k) := by
  apply (Finite.injective_iff_bijective).mp
  apply independent
  intro x y e k p
  have w := congrFun e k
  change x k+f x k=y k+f y k at w
  rw [h x y k p] at w
  exact add_right_cancel w

variable {I : Type} [Fintype I] [DecidableEq I] {X : Type} [Fintype X]

abbrev Data (r n : ℕ) (s : I→ℕ) := Fin n→Word (fun i=>r-s i)

def triangular (r n : ℕ) (s : I→ℕ) (G : Data r n s→Fin n→I→ℤ) :=
  ∀x y k, earlier x y k → ∀i,∃z:ℤ,
    G x k i≡ 2^(s i)*((x k i).val+z) [ZMOD (2:ℤ)^r] ∧
    G y k i≡ 2^(s i)*((y k i).val+z) [ZMOD (2:ℤ)^r]

-- Signs of rows are absorbed into G. The unknown correction z is allowed
-- to depend on every arm, as long as it agrees at equal earlier orders.
theorem triangularLower (r : ℕ) (s : I→ℕ) (k : ∀i,s i≤r)
    (state : Data r n s→X) (G : Data r n s→Fin n→I→ℤ)
    (shape : triangular r n s G)
    (seen : ∀x y,state x=state y → ∀a i,G x a i≡G y a i [ZMOD (2:ℤ)^r]) :
    2^((∑i,(r-s i))*n) ≤ Fintype.card X := by
  apply countLower _ _ state
  apply independent
  intro x y p a e
  funext i
  obtain ⟨z,h,j⟩ := shape x y a e i
  exact extractShifted _ _ (k i) _ _ z (h.symm.trans ((seen _ _ p a i).trans j))

theorem groupBits {V : Type} (S : Finset V) (r : ℕ) :
    (∑i∈Finset.range r,(r-i)*(S.powersetCard (2*(i+1))).card)=
      ∑i∈Finset.range r,(r-i)*S.card.choose (2*(i+1)) := by
  simp only [Finset.card_powersetCard]

#print axioms independent
#print axioms invert
#print axioms triangularLower
#print axioms groupBits
end Port219
