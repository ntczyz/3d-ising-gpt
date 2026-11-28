import CoverDuality132
namespace CoverRecurrence132
open GraphSources105 CoveredSources132 CoverEvents132 Thinning132 CoverDuality132
open scoped BigOperators
noncomputable section
variable {V I : Type*} [Fintype V] [DecidableEq V] [DecidableEq I]

def incident (a b : I → V) (E : Finset I) (J : Finset V) :=
  E.filter (fun e => a e∈J ∨ b e∈J)

theorem zero_degree (a b : I → V) (A : Finset I) (v : V) :
    deg a b A v=0 ↔ ∀ e∈A,a e≠v ∧ b e≠v := by
  unfold deg
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
  simp only [ends,Nat.add_eq_zero]
  constructor <;> intro h e he <;> specialize h e he <;>
    by_cases g : v=a e <;> by_cases t : v=b e <;> simp_all [ne_comm]

theorem avoid (a b : I → V) (E A : Finset I) (sub : A⊆E) (J : Finset V) :
    void a b J A ↔ Disjoint A (incident a b E J) := by
  simp only [void,zero_degree,Finset.disjoint_left,incident,Finset.mem_filter]
  constructor
  · intro h e he bad
    rcases bad.2 with l|r
    · exact (h _ l e he).1 rfl
    · exact (h _ r e he).2 rfl
  · intro h v hv e he
    constructor <;> intro eqn
    · exact h he ⟨sub he,Or.inl (eqn ▸ hv)⟩
    · exact h he ⟨sub he,Or.inr (eqn ▸ hv)⟩

def incl (a b : I → V) (E B : Finset I) (w : ℝ) :=
  ∑ A∈E.powerset,if B⊆A then term a b w (fun _ => 0) E A else 0

def holes (a b : I → V) (E : Finset I) (J : Finset V) (w : ℝ) :=
  ∑ A∈E.powerset,if void a b J A then term a b w (fun _ => 0) E A else 0

theorem scale_pos (a b : I → V) (E : Finset I) (J : Finset V) (w : ℝ) (hw : 0≤w) :
    0<scale a b J E w := Finset.prod_pos (fun _ _ => by positivity)

theorem anchored (a b : I → V) (E B : Finset I) (sub : B⊆E) (w : ℝ) (hw : 0≤w) :
    incl a b E B w=(1-w^2)^B.card*holes a b E (Thinning132.footprint a b B) w /
      scale a b (Thinning132.footprint a b B) E w := by
  rw [eq_div_iff (scale_pos a b E _ w hw).ne',mul_comm]
  exact duality a b E B sub w

theorem sieve (A N : Finset I) :
    (if Disjoint A N then (1:ℝ) else 0)=
      ∑ B∈N.powerset,if B⊆A then (-1:ℝ)^B.card else 0 := by
  rw [←Finset.sum_filter]
  have filt : N.powerset.filter (fun B => B⊆A)=(A∩N).powerset := by
    ext B; simp [Finset.subset_inter_iff,and_comm]
  rw [filt]
  have h:=Finset.sum_pow_mul_eq_add_pow (-1:ℝ) 1 (A∩N)
  simp only [one_pow,mul_one,neg_add_cancel_left,neg_add_self] at h
  rw [h]
  by_cases dis : Disjoint A N
  · rw [if_pos dis, Finset.disjoint_iff_inter_eq_empty.mp dis]; simp
  · rw [if_neg dis,zero_pow (fun e => dis (Finset.disjoint_iff_inter_eq_empty.mpr
        (Finset.card_eq_zero.mp e)))]

theorem linear (a b : I → V) (E : Finset I) (J : Finset V) (w : ℝ) (hw : 0≤w) :
    holes a b E J w=∑ B∈(incident a b E J).powerset,
      (-(1-w^2))^B.card*holes a b E (Thinning132.footprint a b B) w /
        scale a b (Thinning132.footprint a b B) E w := by
  let m := fun A => term a b w (fun _ => 0) E A
  let N:=incident a b E J
  have localEq (A : Finset I) (hA : A∈E.powerset) :
      (if void a b J A then m A else 0)=
        ∑ B∈N.powerset,(-1:ℝ)^B.card*(if B⊆A then m A else 0) := by
    simp only [avoid a b E A (Finset.mem_powerset.mp hA)]
    change (if Disjoint A N then m A else 0)=_
    rw [show (if Disjoint A N then m A else 0)=(if Disjoint A N then (1:ℝ) else 0)*m A by
      split_ifs <;> simp, sieve, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro B _; split_ifs <;> simp
  unfold holes
  change (∑ A∈E.powerset,if void a b J A then m A else 0)=_
  rw [Finset.sum_congr rfl localEq,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro B hB
  rw [←Finset.mul_sum]
  change (-1:ℝ)^B.card*incl a b E B w=_*holes a b E _ w/_
  have sub : B⊆E := (Finset.mem_powerset.mp hB).trans (Finset.filter_subset _ _)
  rw [anchored a b E B sub w hw, ←neg_one_mul (1-w^2),mul_pow]
  ring

#print axioms linear
end
end CoverRecurrence132
