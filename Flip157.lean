import Flip156Obstruction
open Finset Tile148
open scoped Classical
noncomputable section
namespace Flip157
variable {U J R : Type*} [Fintype U] [Fintype J] [Fintype R] [Nonempty R]

def atRatio (w : U → ℝ) (r : ℝ) (p : U × U) := p.1≠p.2 ∧ w p.2=r*w p.1

/-- Copies R are allowed. They include the global spin reversal degeneracy. -/
def Binary (w : U → ℝ) (J R : Type*) [Fintype J] :=
  ∃ (ε : U × R ≃ Config J) (a : ℝ) (q : J → ℝ),
    ∀ x, w x.1=a*∏ j,if ε x j then q j else 1

theorem ratio_count (w : U → ℝ) (nz : ∀ i,w i ≠ 0) (var : ∃ i j,w i≠w j)
    (bin : Binary w J R) :
    ∃ r : ℝ, r≠1 ∧ Fintype.card U ≤ 2*(univ.filter (atRatio w r)).card := by
  obtain ⟨ε,a,q,m⟩ := bin
  have dep : ∃ j,q j≠1 := by
    by_contra h
    have b : ∀ j,q j=1 := fun j => by_contra (fun g => h ⟨j,g⟩)
    obtain ⟨i,k,p⟩ := var
    let d := Classical.choice (inferInstance : Nonempty R)
    have u := m (i,d)
    have v := m (k,d)
    simp only [b,ite_self,prod_const_one,mul_one] at u v
    exact p (u.trans v.symm)
  obtain ⟨j,hj⟩ := dep
  let finish := fun (x : U × R) (b : Bool) =>
    ε.symm (fun k => if k=j then b else ε x k)
  have val (x : U × R) (b : Bool) :
      w (finish x b).1 =
        a*((if b then q j else 1)*∏ k∈univ.erase j,if ε x k then q k else 1) := by
    rw [m,←mul_prod_erase _ _ (mem_univ j)]
    simp only [finish,Equiv.apply_symm_apply,if_pos rfl]
    congr 2
    apply prod_congr rfl
    intro k hk
    rw [if_neg (mem_erase.mp hk).1]
  have r (x : U × R) : w (finish x true).1=q j*w (finish x false).1 := by
    rw [val,val]
    simp only [if_pos rfl,Bool.false_eq_true,if_false]
    simp [mul_left_comm]
  have ne (x : U × R) : (finish x false).1≠(finish x true).1 := by
    intro h
    have p := r x
    rw [←h] at p
    exact hj (mul_right_cancel₀ (nz _) (p.symm.trans (one_mul _).symm))
  let Q := {p : U × U // atRatio w (q j) p}
  let f : U × R → (Bool × Q) × R := fun x =>
    ((ε x j,⟨((finish x false).1,(finish x true).1),ne x,r x⟩),x.2)
  have recover (x : U × R) : finish x (ε x j)=x := by
    apply ε.injective
    simp only [finish,Equiv.apply_symm_apply]
    funext k
    by_cases e : k=j
    · rw [e,if_pos rfl]
    rw [if_neg e]
  let back : (Bool × Q) × R → U × R := fun p =>
    ((if p.1.1 then p.1.2.val.2 else p.1.2.val.1),p.2)
  have inj : Function.Injective f := by
    apply Function.LeftInverse.injective (g:=back)
    intro x
    have v := recover x
    dsimp only [f,back]
    cases e : ε x j <;> rw [e] at v <;> simp only [v] <;> rfl
  have b := Fintype.card_le_of_injective f inj
  rw [Fintype.card_prod,Fintype.card_prod,Fintype.card_prod,Fintype.card_bool] at b
  have e := Nat.le_of_mul_le_mul_right b (Fintype.card_pos (α:=R))
  change Fintype.card U ≤ 2*Fintype.card {p : U × U // atRatio w (q j) p} at e
  rw [Fintype.card_subtype] at e
  exact ⟨q j,hj,e⟩

#print axioms ratio_count
end Flip157
