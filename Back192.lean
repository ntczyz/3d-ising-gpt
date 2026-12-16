import Core192
import Scale192
import Mathlib.Analysis.Calculus.Deriv.Add

/-! The activity is held fixed while differentiating in R. It is set
to q^(degree) only at the end. Both endpoints are summed over true spins. -/
namespace Back192
open Core192 Finset
open scoped BigOperators
noncomputable section
variable {V I : Type*} [Fintype V] [DecidableEq V] [DecidableEq I]
variable (a b : I → V) (F : Finset I)

def both (σ : V → Bool) (e : I) := occ (σ (a e))*occ (σ (b e))
def lived (σ : V → Bool) := (F.filter fun e => σ (a e)=true ∧ σ (b e)=true).card
def sites (x : V → ℝ) (σ : V → Bool) := ∏ i,if σ i then x i else 1
def raw (x : V → ℝ) (R : ℝ) (σ : V → Bool) := sites x σ * R^(lived a b F σ)
def marked (x : V → ℝ) (R : ℝ) :=
    ∑ σ : V → Bool, raw a b F x R σ * (lived a b F σ : ℝ)

theorem count (σ : V → Bool) :
    (lived a b F σ : ℝ) = ∑ e ∈ F,both a b σ e := by
  unfold lived
  have h (G : Finset I) : (G.card:ℝ)=∑ _e ∈ G,(1:ℝ) := by simp
  rw [h,sum_filter]
  apply sum_congr rfl
  intro e _
  unfold both
  cases σ (a e) <;> cases σ (b e) <;> simp [occ]

theorem factor (R : ℝ) (σ : V → Bool) :
    R^lived a b F σ= ∏ e ∈ F,(1+(R-1)*occ (σ (a e))*occ (σ (b e))) := by
  rw [lived,←prod_const,prod_filter]
  apply prod_congr rfl
  intro i _
  cases σ (a i) <;> cases σ (b i) <;> simp [occ]

theorem source (x : V → ℝ) (R : ℝ) :
    gas a b F x (R-1)=∑ σ : V → Bool, raw a b F x R σ := by
  simp only [gas,raw,sites,factor]

theorem differential (x : V → ℝ) (R : ℝ) (hn : R≠0) :
    HasDerivAt (fun r => gas a b F x (r-1)) (marked a b F x R/R) R := by
  simp only [source,marked,raw,sum_div]
  apply HasDerivAt.sum
  intro σ _
  convert (hasDerivAt_pow (lived a b F σ) R).const_mul (sites x σ) using 1
  cases lived a b F σ with
  | zero => simp
  | succ k =>
    rw [Nat.succ_sub_one,pow_succ R k]
    field_simp
    ring

def neg (σ : V → Bool) := fun i => !(σ i)
def flip : (V → Bool) ≃ (V → Bool) :=
  ⟨neg,neg,fun σ => by funext i; simp [neg],fun σ => by funext i; simp [neg]⟩

def zeroWt (q : ℝ) (σ : V → Bool) :=
    raw a b F (fun i => q^(degree a b F i)) (1/q^2) σ

theorem original (q : ℝ) (hq : q ≠ 0) (σ : V → Bool) :
    zeroWt a b F q σ = ∏ e ∈ F, if σ (a e)=σ (b e) then (1:ℝ) else q := by
  have site : sites (fun i => q^(degree a b F i)) σ =
      atEnds a b F (fun i => if σ i then q else 1) := by
    rw [group,sites]
    refine prod_congr rfl ?_
    intro i _
    dsimp only
    cases σ i <;> simp
  rw [zeroWt,raw,site,factor,atEnds,←prod_mul_distrib]
  apply prod_congr rfl
  intro e _
  dsimp only
  cases σ (a e) <;> cases σ (b e) <;> simp [occ]
  field_simp
  ring

theorem global (q : ℝ) (h : q≠0) (σ : V → Bool) :
    zeroWt a b F q (flip σ) = zeroWt a b F q σ := by
  rw [original a b F q h,original a b F q h]
  refine prod_congr rfl ?_
  intro i _
  change (if (!(σ (a i))) = (!(σ (b i))) then (1:ℝ) else q) = _
  cases σ (a i) <;> cases σ (b i) <;> simp

def spin (l : Bool) : ℝ := if l then -1 else 1
def energy (σ : V → Bool) := ∑ e ∈ F, spin (σ (a e))*spin (σ (b e))

theorem point (σ : V → Bool) :
    energy a b F σ + F.card = 2*((lived a b F σ:ℝ)+lived a b F (flip σ)) := by
  rw [energy,count,count,←sum_add_distrib,mul_sum]
  have h : (F.card:ℝ)=∑ _e ∈ F,(1:ℝ) := by simp
  rw [h,←sum_add_distrib]
  apply sum_congr rfl
  intro e _
  change spin (σ (a e))*spin (σ (b e))+1=
      2*(occ (σ (a e))*occ (σ (b e))+occ (!(σ (a e)))*occ (!(σ (b e))))
  cases σ (a e) <;> cases σ (b e) <;> norm_num [spin,occ]

theorem recover (q : ℝ) (h : q≠0) :
    (∑ σ : V → Bool, zeroWt a b F q σ*energy a b F σ) +
      (F.card:ℝ)*gas a b F (fun i => q^(degree a b F i)) (1/q^2-1) =
    4*marked a b F (fun i => q^(degree a b F i)) (1/q^2) := by
  let f (σ : V → Bool) := zeroWt a b F q σ*(lived a b F σ:ℝ)
  have swap := Equiv.sum_comp (flip (V:=V)) f
  rw [source,mul_sum,←sum_add_distrib]
  change _ = 4*∑ σ : V → Bool, f σ
  rw [show 4*(∑ σ : V → Bool,f σ) =
     2*((∑ σ : V → Bool,f σ)+(∑ σ : V → Bool,f (flip σ))) by rw [swap]; ring,
     ←sum_add_distrib,mul_sum]
  apply sum_congr rfl
  intro σ _
  change zeroWt a b F q σ*energy a b F σ+F.card*zeroWt a b F q σ = _
  dsimp only [f]
  rw [global a b F q h]
  linear_combination zeroWt a b F q σ * point a b F σ

#print axioms count
#print axioms factor
#print axioms source
#print axioms differential
#print axioms original
#print axioms global
#print axioms point
#print axioms recover
end
end Back192
