import PinWitness129
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Logic.Relation
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace BernWall130
open scoped BigOperators
noncomputable section
variable {V : Type} [Fintype V] [DecidableEq V]
def Evt (A B : Finset V) (s : V → Bool) := (∀ i ∈ A,s i=true) ∧ (∀ i ∈ B,s i=false)

def site (p : ℝ) (b : Bool) := if b then p else 1-p
def localWt (A B : Finset V) (p : ℝ) (i : V) (b : Bool) :=
  if (i ∈ A → b=true) ∧ (i ∈ B → b=false) then site p b else 0
def cyl (A B : Finset V) (p : ℝ) (s : V → Bool) := ∏ i, localWt A B p i (s i)

theorem mass (A B : Finset V) (p : ℝ) (disj : Disjoint A B) :
    (∑ s : V → Bool,cyl A B p s) = p^A.card*(1-p)^B.card := by
  classical
  have h := Finset.sum_prod_piFinset (ι:=V) Finset.univ (fun i b => localWt A B p i b)
  rw [Fintype.piFinset_univ] at h
  change (∑ s : V → Bool,∏ i,localWt A B p i (s i))=_
  rw [h]
  have pt (i : V) : (∑ b : Bool,localWt A B p i b) =
      (if i∈A then p else 1)*(if i∈B then 1-p else 1) := by
    rw [Fintype.sum_bool]
    by_cases a : i∈A
    · have b : i∉B := Finset.disjoint_left.mp disj a
      simp [localWt,site,a,b]
    · by_cases b : i∈B <;> simp [localWt,site,a,b]
  simp_rw [pt]
  rw [Finset.prod_mul_distrib]
  simp [Finset.prod_ite_mem]

theorem on_event (A B : Finset V) (p : ℝ) (s : V → Bool) [Decidable (Evt A B s)] :
    cyl A B p s = if Evt A B s then ∏ i,site p (s i) else 0 := by
  classical
  by_cases h : Evt A B s
  · simp only [if_pos h,cyl]
    exact Finset.prod_congr rfl (fun i _ => if_pos ⟨h.1 i,h.2 i⟩)
  · rw [if_neg h]
    have fail : ∃ i, ¬((i∈A → s i=true) ∧ (i∈B → s i=false)) := by
      by_contra! no
      exact h ⟨fun i => (no i).1,fun i => (no i).2⟩
    obtain ⟨i,hi⟩ := fail
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

def Conn (adj : V → V → Prop) (e : V) (A : Finset V) := e∈A ∧ ∀ i∈A,
  Relation.ReflTransGen (fun x y => adj x y ∧ y∈A) e i
def Surround (adj : V → V → Prop) (A B : Finset V) :=
  ∀ x∈A, ∀ y, adj x y → y∉A → y∈B

theorem unique {adj : V → V → Prop} {e : V} {A B C D : Finset V} {s : V → Bool}
    (ha : Conn adj e A) (hc : Conn adj e C)
    (sa : Surround adj A B) (sc : Surround adj C D)
    (ea : Evt A B s) (ec : Evt C D s) : A=C := by
  have subset {P Q R : Finset V} (hp : Conn adj e P) (eqr : Evt Q R s) (he : e∈Q)
      (sq : Surround adj Q R) (op : ∀ x∈P,s x=true) : P⊆Q := by
    intro x hx
    have path := hp.2 x hx
    clear hx
    induction path with
    | refl => exact he
    | tail _ step ih =>
      by_contra bad
      have f := eqr.2 _ (sq _ ih _ step.1 bad)
      exact Bool.noConfusion (f.symm.trans (op _ step.2))
  exact Finset.Subset.antisymm (subset ha ec hc.1 sc ea.1) (subset hc ea ha.1 sa ec.1)

theorem root_mass (adj : V → V → Prop) (e : V) (C : Finset (Finset V))
    (bd : Finset V → Finset V) (p : ℝ) (hp : 0≤p) (h1 : p≤1)
    (hc : ∀ A∈C,Conn adj e A) (hs : ∀ A∈C,Surround adj A (bd A))
    (hd : ∀ A∈C,Disjoint A (bd A)) :
    (∑ A∈C, p^A.card*(1-p)^(bd A).card) ≤ p := by
  classical
  simp_rw [← Finset.sum_congr rfl (fun A hA => mass A (bd A) p (hd A hA)) ]
  rw [Finset.sum_comm]
  have root := mass ({e} : Finset V) ∅ p (by simp)
  simp at root
  apply le_trans _ root.le
  apply Finset.sum_le_sum
  intro s _
  by_cases ex : ∃ A∈C,Evt A (bd A) s
  · obtain ⟨A,hA,h⟩ := ex
    rw [Finset.sum_eq_single_of_mem A hA]
    · rw [on_event,on_event,if_pos h,if_pos (show Evt {e} ∅ s by simpa [Evt] using h.1 e (hc A hA).1)]
    · intro B hB ne
      rw [on_event,if_neg]
      exact fun hb => ne (unique (hc B hB) (hc A hA) (hs B hB) (hs A hA) hb h)
  · rw [Finset.sum_eq_zero (fun A hA => (on_event A (bd A) p s).trans (if_neg (fun h => ex ⟨A,hA,h⟩)))]
    rw [on_event]
    split
    · exact Finset.prod_nonneg (fun i _ => by cases k : s i <;> simp [site,k,hp,sub_nonneg.mpr h1])
    · rfl

theorem one_budget (k s : Nat) (h : s≤12*k) :
    (1/70:ℝ)^k*(26/25:ℝ)^(k+s) ≤ (1/25:ℝ)^k*(24/25:ℝ)^s := by
  have ratio : (13/12:ℝ)^s ≤ ((13/12:ℝ)^12)^k := by
    rw [←pow_mul]
    exact pow_le_pow_right (by norm_num) h
  have base : (1/70:ℝ)*(26/25)*((13/12)^12) ≤ 1/25 := by norm_num
  calc
    _ = (1/70*(26/25):ℝ)^k*(13/12:ℝ)^s*(24/25:ℝ)^s := by
      rw [pow_add]
      have d : (26/25:ℝ)^s=(13/12:ℝ)^s*(24/25:ℝ)^s := by rw [←mul_pow]; norm_num
      rw [d,mul_pow]
      ring
    _ ≤ ((1/70*(26/25):ℝ)*(13/12:ℝ)^12)^k*(24/25:ℝ)^s := by
      rw [show ((1/70*(26/25):ℝ)*(13/12:ℝ)^12)^k=(1/70*(26/25):ℝ)^k*((13/12:ℝ)^12)^k by rw [mul_pow]]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ratio (by positivity)) (by positivity)
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left (by positivity) base k) (by positivity)

theorem budget (adj : V → V → Prop) (e : V) (C : Finset (Finset V))
    (bd : Finset V → Finset V) (hc : ∀ A∈C,Conn adj e A) (hs : ∀ A∈C,Surround adj A (bd A))
    (hd : ∀ A∈C,Disjoint A (bd A)) (degree : ∀ A∈C,(bd A).card≤12*A.card) :
    (∑ A∈C,(1/70:ℝ)^A.card*(26/25:ℝ)^(A.card+(bd A).card)) ≤ 26/25-1 := by
  calc
    _ ≤ ∑ A∈C,(1/25:ℝ)^A.card*(1-(1/25:ℝ))^(bd A).card := by
      apply Finset.sum_le_sum
      intro A hA
      convert one_budget _ _ (degree A hA) using 1; norm_num
    _ ≤ _ := by convert root_mass adj e C bd (1/25) (by norm_num) (by norm_num) hc hs hd using 1; norm_num
end
end BernWall130


