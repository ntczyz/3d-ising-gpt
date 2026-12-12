import Bridge151
open scoped BigOperators
open Finset Tile148 Local151 Real
noncomputable section
namespace Bridge151
variable {S E : Type*} [Fintype S] [DecidableEq S] [Fintype E]

def Total (G : Graph S E) (C : Finset S) (g : Config S → C → ℝ) (x : Config S) :=
  ∑ i : C, gap (field G x i.val) (g x i) (x i.val)

def External (C : Finset S) (g : Config S → C → ℝ) :=
  ∀ x y : Config S, (∀ j, j ∉ C → x j=y j) → g x=g y

theorem residual {G : Graph S E} {C : Finset S} (ok : separate G C)
    {g : Config S → C → ℝ} (ext : External C g) (x : Config S) (s : Config C) :
    Total G C g (fill C x s) = ∑ i : C, gap (field G x i.val) (g x i) (s i) := by
  have k : g (fill C x s) = g x := ext _ _ (fun j hj => by simp [fill,hj])
  unfold Total
  apply sum_congr rfl
  intro i _
  rw [field_fixed ok x s i,k]
  simp [fill,i.property]

theorem conditional {G : Graph S E} {C : Finset S} (ok : separate G C)
    {g : Config S → C → ℝ} (ext : External C g) (hg : ∀ x i, |g x i|≤1)
    {u : ℝ} (hu : |u|≤1) (x : Config S) :
    ∑ s : Config C, W G (fill C x s) *
      exp (u*Total G C g (fill C x s) - u^2*(C.card:ℝ)) ≤
    ∑ s : Config C, W G (fill C x s) := by
  have t := Local151.independent (fun i : C => field G x i.val)
    (fun i => field_pos G x i.val) (g x) (hg x) hu
  have e : Fintype.card C=C.card := Fintype.card_coe C
  rw [e] at t
  simp only [factor ok,residual ok ext,mul_assoc,←mul_sum,mul_comm (u^2) (C.card:ℝ)]
  exact mul_le_mul_of_nonneg_left t (prod_nonneg (fun e _ => (outside_pos _ _ _ _).le))

def swap (C : Finset S) (z : Config S × Config C) : Config S × Config C :=
  (fill C z.1 z.2,fun i => z.1 i.val)

theorem swap_twice (C : Finset S) : Function.Involutive (swap C) := by
  rintro ⟨x,s⟩
  apply Prod.ext
  · funext i
    by_cases h : i ∈ C <;> simp [swap,fill,h]
  · funext i
    simp [swap,fill,i.property]

theorem regroup (C : Finset S) (f : Config S → ℝ) :
    (∑ x : Config S, ∑ s : Config C, f (fill C x s)) =
      (Fintype.card (Config C) : ℝ) * ∑ x : Config S, f x := by
  let e : (Config S × Config C) ≃ (Config S × Config C) :=
    ⟨swap C,swap C,swap_twice C,swap_twice C⟩
  have h := Equiv.sum_comp e (fun z => f z.1)
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at h
  simp only [e,swap,sum_const,card_univ,nsmul_eq_mul,←mul_sum] at h
  exact h

theorem weighted {G : Graph S E} {C : Finset S} (ok : separate G C)
    {g : Config S → C → ℝ} (ext : External C g) (hg : ∀ x i, |g x i|≤1)
    {u : ℝ} (hu : |u|≤1) :
    (∑ x, W G x * exp (u * Total G C g x - u^2 * (C.card:ℝ))) ≤ ∑ x, W G x := by
  have h := sum_le_sum (s:=univ) (fun x _ => conditional ok ext hg hu x)
  have z : (0:ℝ) < Fintype.card (Config C) := by
    exact_mod_cast (Fintype.card_pos (α:=Config C))
  apply le_of_mul_le_mul_left _ z
  rw [←regroup,←regroup]
  exact h

#print axioms conditional
#print axioms regroup
#print axioms weighted
end Bridge151
