import WallGas130
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace WienerGas130
open scoped BigOperators
open WallGas130
noncomputable section

structure BoundNorm (A : Type) [CommRing A] where
  N : A → ℝ
  zero : N 0=0
  nonneg : ∀ x,0≤N x
  add_le : ∀ x y,N (x+y)≤N x+N y
  neg_eq : ∀ x,N (-x)=N x
  mul_le : ∀ x y,N (x*y)≤N x*N y

variable {B A : Type} [DecidableEq B] [CommRing A]
variable (S : BoundNorm A)
theorem sum_le {I : Type} (t : Finset I) (f : I → A) :
    S.N (∑ i∈t,f i)≤∑ i∈t,S.N (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp [S.zero]
  | @insert i t hi ih =>
    simp only [Finset.sum_insert hi]
    exact (S.add_le _ _).trans (add_le_add_left ih _)

variable (G : Grid B) (w : B → A) (M : ℝ)
def Budget := ∀ (u : Finset B) (a : B), a∈u →
    ∑ p : G.Rooted u a, S.N (∏ x∈p.val.val,w x)*M^(u.card-(G.far u p.val.val).card) ≤ M-1

theorem one_step (hM : 1≤M) (budget : Budget S G w M) (h : A)
    (u : Finset B) (a : B) (ha : a∈u)
    (inner : ∀ v⊆u.erase a, S.N (h*G.Z w v)≤M^((u.erase a).card-v.card)*S.N (h*G.Z w (u.erase a))) :
    S.N (h*G.Z w (u.erase a))≤M*S.N (h*G.Z w u) ∧
    M*S.N (h*(G.Z w u-G.Z w (u.erase a)))≤(M-1)*S.N (h*G.Z w (u.erase a)) := by
  classical
  let D := G.Z w (u.erase a)
  let W := G.Z w u
  have hm : 0≤M := by linarith
  have rec : h*(W-D) = ∑ p : G.Rooted u a, (∏ x∈p.val.val,w x)*(h*G.Z w (G.far u p.val.val)) := by
    dsimp [W,D]
    rw [G.recurrence w u a,add_sub_cancel_left,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro _ _
    ring
  have bound : M*S.N (h*(W-D))≤(M-1)*S.N (h*D) := by
    rw [rec]
    refine (mul_le_mul_of_nonneg_left (sum_le S _ _) hm).trans ?_
    rw [Finset.mul_sum]
    apply le_trans _ (mul_le_mul_of_nonneg_right (budget u a ha) (S.nonneg (h*D)))
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro p _
    let f := G.far u p.val.val
    have sub : f⊆u.erase a := by
      intro x hx
      obtain ⟨hu,hn⟩ := (G.in_far).1 hx
      exact Finset.mem_erase.mpr ⟨fun e => hn a p.property.1 (Or.inl e.symm),hu⟩
    have inc : u.card-f.card = ((u.erase a).card-f.card)+1 := by
      have h := Finset.card_le_card sub
      have h' := Finset.card_lt_card (Finset.erase_ssubset ha)
      rw [Finset.card_erase_of_mem ha] at *
      omega
    change M*S.N ((∏ x ∈ p.val.val,w x)*(h*G.Z w f))≤
      S.N (∏ x ∈ p.val.val,w x)*M^(u.card-f.card)*S.N (h*D)
    rw [inc,pow_succ]
    calc
      _ ≤ M*(S.N (∏ x∈p.val.val,w x) * S.N (h*G.Z w f)) :=
        mul_le_mul_of_nonneg_left (S.mul_le _ _) hm
      _ ≤ M*(S.N (∏ x∈p.val.val,w x)*(M^((u.erase a).card-f.card)*S.N (h*D))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (inner f sub) (S.nonneg _)) hm
      _ = _ := by ring
  have tri : S.N (h*D) ≤ S.N (h*W)+S.N (h*(W-D)) := by
    calc
      _ = S.N (h*W+ -(h*(W-D))) := by congr 1; ring
      _ ≤ _ := by simpa only [S.neg_eq] using S.add_le (h*W) (-(h*(W-D)))
  exact ⟨by nlinarith [mul_le_mul_of_nonneg_left tri hm],bound⟩

theorem nested (hM : 1≤M) (budget : Budget S G w M) (h : A) (u : Finset B) :
    ∀ v⊆u, S.N (h*G.Z w v)≤M^(u.card-v.card)*S.N (h*G.Z w u) := by
  induction u using Finset.strongInductionOn with
  | _ u ih =>
    intro v sub
    by_cases eqn : v=u
    · subst v; simp
    obtain ⟨a,ha,ins⟩ := Finset.ssubset_iff_exists_subset_erase.mp (sub.ssubset_of_ne eqn)
    have inner := ih (u.erase a) (Finset.erase_ssubset ha)
    have step := (one_step S G w M hM budget h u a ha inner).1
    have inc : u.card-v.card=((u.erase a).card-v.card)+1 := by
      have hv := Finset.card_le_card ins
      have hc := Finset.card_lt_card (Finset.erase_ssubset ha)
      rw [Finset.card_erase_of_mem ha] at *
      omega
    refine (inner v ins).trans ?_
    rw [inc,pow_succ,mul_assoc]
    exact mul_le_mul_of_nonneg_left step (pow_nonneg (by linarith) _)

theorem deletion (hM : 1≤M) (budget : Budget S G w M) (h : A) (u : Finset B)
    (a : B) (ha : a∈u) :
    S.N (h*G.Z w (u.erase a)) ≤ M*S.N (h*G.Z w u) ∧
    M*S.N (h*(G.Z w u-G.Z w (u.erase a))) ≤ (M-1)*S.N (h*G.Z w (u.erase a)) :=
  one_step S G w M hM budget h u a ha (nested S G w M hM budget h (u.erase a))

theorem defect (hM : 1≤M) (budget : Budget S G w M) (h : A) (u : Finset B)
    (a : B) (ha : a∈u) (inverse : h*G.Z w u=1) (normalized : S.N 1=1) :
    S.N (1-h*G.Z w (u.erase a))≤M-1 := by
  have res:= deletion S G w M hM budget h u a ha
  rw [inverse,normalized,mul_one] at res
  rw [mul_sub,inverse] at res
  have bound:=res.2.trans (mul_le_mul_of_nonneg_left res.1 (by linarith))
  apply (mul_le_mul_left (by linarith : 0<M)).mp
  exact bound.trans_eq (mul_comm _ _)
end
end WienerGas130
