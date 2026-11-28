import GibbsMono105

namespace Wired130
open GraphSources105 GibbsMono105 Incident102
open scoped BigOperators
noncomputable section
variable {V I : Type*} [Fintype V] [DecidableEq V] [DecidableEq I]
variable (E : Finset I) (a b : I → V) (K : ℝ)
def ties (T : Finset (V × V)) (s : V → Bool) : ℝ :=
  ∏ e ∈ T, (sign (s e.1)*sign (s e.2)+1)
theorem ties_indicator (T : Finset (V × V)) (s : V → Bool) :
    ties T s = if ∀ e ∈ T, s e.1=s e.2 then (2:ℝ)^T.card else 0 := by
  unfold ties
  have step (u v : Bool) : sign u*sign v+1 = if u=v then 2 else 0 := by
    cases u <;> cases v <;> norm_num [sign]
  simp_rw [step]
  split_ifs with h
  · exact (Finset.prod_congr rfl (fun e he => if_pos (h e he))).trans (Finset.prod_const _)
  · push_neg at h
    obtain ⟨e,he,hv⟩ := h
    exact Finset.prod_eq_zero he (if_neg hv)

def wireSum (T : Finset (V × V)) (p : V → Nat) :=
  ∑ s : V → Bool,chi p s * Real.exp (K*∑ e ∈ E, sign (s (a e))*sign (s (b e))) * ties T s

theorem expand (T : Finset (V × V)) (p : V → Nat) :
    wireSum E a b K T p = ∑ H ∈ T.powerset, gibbs E a b K (fun v => p v+deg Prod.fst Prod.snd H v) := by
  unfold wireSum ties gibbs
  simp only [Finset.prod_add,Finset.prod_const_one,mul_one,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro H _
  apply Finset.sum_congr rfl
  intro s _
  rw [Double105.chi_mul,←edges Prod.fst Prod.snd H s]
  ring

theorem admissible (T : Finset (V × V)) (hk : 0≤K) :
    0<wireSum E a b K T (fun _ => 0) := by
  rw [expand]
  apply Finset.sum_pos' (fun H _ => Double105.positive _ _ _ K _ hk)
  refine ⟨∅,Finset.mem_powerset.mpr (Finset.empty_subset _),?_⟩
  simpa [deg] using vacuum E a b K

theorem upper (T : Finset (V × V)) (p : V → Nat) (hk : 0≤K) :
    corr E a b K p ≤ wireSum E a b K T p / wireSum E a b K T (fun _ => 0) := by
  apply (div_le_div_iff (vacuum E a b K) (admissible E a b K T hk)).2
  rw [expand,expand,Finset.mul_sum,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro H _
  simpa only [zero_add] using Double105.covariance E a b K hk p (deg Prod.fst Prod.snd H)

end
section Collapse
variable {U O : Type*} [DecidableEq U] [DecidableEq O] [Fintype U] [Fintype O]
def collapse : U ⊕ O → Option U := Sum.elim some (fun _ => none)
def pick (o : O) (s : U ⊕ O → Bool) : Option U → Bool := fun v => v.elim (s (.inr o)) (s ∘ Sum.inl)
def constOutside (o : O) (s : U ⊕ O → Bool) : Prop := ∀ y : O,s (.inr y)=s (.inr o)

theorem collapse_sum (o : O) (f : (U ⊕ O → Bool) → ℝ) :
    (∑ s : U ⊕ O → Bool, if ∀ y : O,s (.inr y)=s (.inr o) then f s else 0) =
    ∑ t : Option U → Bool,f (t ∘ collapse) := by
  classical
  let h (s : U ⊕ O → Bool) := ∀ y : O,s (.inr y)=s (.inr o)
  have retract (s : U ⊕ O → Bool) (hs : h s) : pick o s ∘ collapse=s := by
    funext v; cases v with
    | inl x => rfl
    | inr y => exact (hs y).symm
  rw [← Finset.sum_filter]
  apply Finset.sum_bij (fun s _ => pick o s)
  · intro _ _; exact Finset.mem_univ _
  · intro s hs t ht eqn
    have se := retract s (Finset.mem_filter.mp hs).2
    have te := retract t (Finset.mem_filter.mp ht).2
    rw [←se,←te,eqn]
  · intro t _
    refine ⟨t ∘ collapse,Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun _ => rfl⟩,?_⟩
    funext v; cases v <;> rfl
  · intro s hs
    rw [retract s (Finset.mem_filter.mp hs).2]

def exteriorTies (o : O) : Finset ((U ⊕ O) × (U ⊕ O)) :=
  Finset.univ.image (fun y => (Sum.inr y,Sum.inr o))

theorem wired_ghost (o : O) (s : U ⊕ O → Bool) :
    ties (exteriorTies o) s =
      if ∀ y : O,s (.inr y)=s (.inr o) then (2:ℝ)^(exteriorTies (U:=U) o).card else 0 := by
  rw [ties_indicator]
  congr 1
  simp [exteriorTies]

theorem weighted_ghost (o : O) (f : (U ⊕ O → Bool) → ℝ) :
    (∑ s, f s*ties (exteriorTies o) s) =
      (∑ t : Option U → Bool,f (t ∘ collapse)) * 2^(exteriorTies (U:=U) o).card := by
  classical
  have point (s : U ⊕ O → Bool) :
      f s*ties (exteriorTies o) s =
      (if ∀ y : O,s (.inr y)=s (.inr o) then f s else 0)*2^(exteriorTies (U:=U) o).card := by
    rw [wired_ghost]; split <;> simp
  simp only [point,←Finset.sum_mul,collapse_sum]
end Collapse
end Wired130



