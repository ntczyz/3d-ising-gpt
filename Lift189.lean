import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A cyclic height assignment which is not the projection of a
rooted line assignment uses every slot between successive heights.
Only two slots can be incident on any one vertex. This gives a
degree bound on every connected diagram surviving the subtraction.
Parallel edges, repeated heights, and repeated incidences are allowed. -/
namespace Lift189
open Finset
variable {V E : Type*}

def cyclic (H p q : ℕ) : Prop :=
  p+1=q ∨ q+1=p ∨ (p=0 ∧ q+1=H) ∨ (q=0 ∧ p+1=H)
def slot (H p q : ℕ) :=
  if p+1=q then p else if q+1=p then q else H-1
def prev (H p : ℕ) := if p=0 then H-1 else p-1

theorem touches {H p q t : ℕ} (ok : cyclic H p q) (edge : p=t ∨ q=t) :
    slot H p q=t ∨ slot H p q=prev H t := by
  unfold cyclic at ok
  unfold slot prev
  split_ifs <;> omega

def raised (H j p : ℕ) : ℤ := (p:ℤ)+if p≤j then H else 0
def unitStep (p q : ℤ) : Prop := p+1=q ∨ q+1=p

theorem unzip {H j p q : ℕ} (h : 3≤H) (lo : j<H)
    (ok : cyclic H p q) (gap : slot H p q≠j) :
    unitStep (raised H j p) (raised H j q) := by
  unfold cyclic at ok
  unfold slot at gap
  unfold unitStep raised
  split_ifs at * <;> omega

def congruent (H : ℕ) (p : ℤ) (r : ℕ) : Prop :=
  ∃ d : ℤ, p=(r:ℤ)+(H:ℤ)*d

def lifting (H : ℕ) (a b : E → V) (o : V) (r : V → ℕ) (p : V → ℤ) : Prop :=
  p o=0 ∧ (∀ v, congruent H (p v) (r v)) ∧ ∀ e, unitStep (p (a e)) (p (b e))

theorem gap_lift {H j : ℕ} (h : 3≤H) (ltj : j<H) (a b : E → V) (o : V)
    (r : V → ℕ) (zero : r o=0) (ok : ∀ e, cyclic H (r (a e)) (r (b e)))
    (gap : ∀ e, slot H (r (a e)) (r (b e))≠j) :
    ∃ p, lifting H a b o r p := by
  refine ⟨fun v => raised H j (r v) - H, ?_, ?_, ?_⟩
  · simp [raised,zero]
  · intro v
    by_cases w : r v ≤ j
    · exact ⟨0, by simp [raised,w]⟩
    · exact ⟨-1, by simp [raised,w,sub_eq_add_neg]⟩
  · intro e
    have step := unzip h ltj (ok e) (gap e)
    dsimp only
    unfold unitStep at *
    omega

theorem same_difference {H : ℕ} (h : 3≤H) {p q u v : ℤ} {r s : ℕ}
    (pr : congruent H p r) (qs : congruent H q s)
    (ur : congruent H u r) (vs : congruent H v s)
    (pq : unitStep p q) (uv : unitStep u v) : p-u=q-v := by
  obtain ⟨i,hi⟩:=pr
  obtain ⟨j,hj⟩:=qs
  obtain ⟨k,hk⟩:=ur
  obtain ⟨l,hl⟩:=vs
  have d : p-u-(q-v)=(H:ℤ)*(i-k-(j-l)) := by rw [hi,hj,hk,hl]; ring
  have hn : (3:ℤ)≤H := by omega
  unfold unitStep at *
  by_cases pos : 0<i-k-(j-l)
  · have le := mul_le_mul_of_nonneg_left (by omega : (1:ℤ) ≤ i-k-(j-l)) (by omega : (0:ℤ) ≤ H)
    omega
  by_cases neg : i-k-(j-l)<0
  · have le := mul_le_mul_of_nonneg_left (by omega : i-k-(j-l) ≤ (-1:ℤ)) (by omega : (0:ℤ) ≤ H)
    omega
  rw [show i-k-(j-l)=0 by omega,mul_zero] at d
  omega

theorem lift_unique {H : ℕ} (h : 3≤H) {a b : E → V} {o : V}
    (connected : ∀ f : V → ℤ, (∀ e, f (a e)=f (b e)) → ∀ v, f v=f o)
    {r : V → ℕ} {p q : V → ℤ}
    (hp : lifting H a b o r p) (hq : lifting H a b o r q) : p=q := by
  have k := connected (fun v => p v-q v)
     (fun e => same_difference h (hp.2.1 _) (hp.2.1 _) (hq.2.1 _) (hq.2.1 _)
                (hp.2.2 e) (hq.2.2 e))
  funext v
  have z : p v - q v = p o - q o := k v
  rw [hp.1,hq.1] at z
  omega

variable [DecidableEq V] [DecidableEq E]
def incident (a b : E → V) (v : V) (S : Finset E) :=
  S.filter fun e => a e=v ∨ b e=v

theorem degree_bound {H : ℕ} (h : 3≤H) (a b : E → V) (o : V)
    (r : V → ℕ) (zero : r o=0) (ok : ∀ e, cyclic H (r (a e)) (r (b e)))
    (S : Finset E) (all : ∀ e, e∈S) (bad : ¬∃ p, lifting H a b o r p)
    (v : V) : H+(incident a b v S).card ≤ S.card+2 := by
  let f := fun e => slot H (r (a e)) (r (b e))
  let A := incident a b v S
  have cover : range H ⊆ ((S \ A).image f ∪ {r v,prev H (r v)}) := by
    intro j hj
    have t : ∃ e, f e=j := by
      by_contra! g
      exact bad (gap_lift h (mem_range.mp hj) a b o r zero ok g)
    obtain ⟨e,rfl⟩ := t
    by_cases hit : e∈A
    · have hit' : a e=v ∨ b e=v := (mem_filter.mp hit).2
      have s : r (a e)=r v ∨ r (b e)=r v := hit'.imp (congrArg r) (congrArg r)
      exact mem_union_right _ (by simpa only [mem_insert,mem_singleton,f] using touches (ok e) s)
    · exact mem_union_left _ (mem_image_of_mem f (mem_sdiff.mpr ⟨all e,hit⟩))
  have incl : A⊆S := fun _ he => (mem_filter.mp he).1
  have size : H≤(S \ A).card+2 := by
    calc
      _ = (range H).card := (card_range H).symm
      _ ≤ _ := card_le_card cover
      _ ≤ _ := card_union_le _ _
      _ ≤ _ := Nat.add_le_add card_image_le (by
        have h' := card_insert_le (r v) ({prev H (r v)} : Finset ℕ)
        rw [card_singleton] at h'
        exact h')
  have t := card_sdiff_add_card_eq_card incl
  change H+A.card ≤ S.card+2
  omega

#print axioms gap_lift
#print axioms lift_unique
#print axioms degree_bound
end Lift189
