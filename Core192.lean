import Cavity192
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Powerset

/-! Exact loop expansion of the finite binary lattice gas, for the
activities solving the one-site balance equations. -/
namespace Core192
open Cavity192 Finset
open scoped BigOperators
noncomputable section
variable {V I : Type*} [Fintype V] [DecidableEq V] [DecidableEq I]

def occ (b : Bool) : ℝ := if b then 1 else 0
def law (p : ℝ) (b : Bool) := if b then p else 1-p
def ends (u w i : V) := (if i=u then 1 else 0 : ℕ)+(if i=w then 1 else 0)
def degree (a b : I → V) (F : Finset I) (i : V) := ∑ e ∈ F, ends (a e) (b e) i
def atEnds (a b : I → V) (F : Finset I) (f : V → ℝ) :=
  ∏ e ∈ F, (f (a e)*f (b e))

theorem single (u w : V) (f : V → ℝ) :
    (∏ i, (f i)^ends u w i) = f u*f w := by
  simp only [ends,pow_add,prod_mul_distrib]
  simp [apply_ite]

theorem group (a b : I → V) (F : Finset I) (f : V → ℝ) :
    atEnds a b F f = ∏ i, f i^degree a b F i := by
  unfold atEnds degree
  simp_rw [←single]
  rw [prod_comm]
  apply prod_congr rfl
  intro i _
  rw [prod_pow_eq_pow_sum]

theorem independent (p : ℝ) (d : V → ℕ) :
    (∑ σ : V → Bool, (∏ i,law p (σ i))*(∏ i,(occ (σ i)-p)^d i)) =
       ∏ i,moment p (d i) := by
  have hh := prod_univ_sum (fun _ : V => (univ : Finset Bool))
     (fun i l => law p l*(occ l-p)^d i)
  simp only [Fintype.piFinset_univ] at hh
  simp_rw [←prod_mul_distrib]
  rw [←hh]
  refine prod_congr rfl ?_
  intro i _
  rw [Fintype.sum_bool]
  simp only [law,occ,moment,ite_true,Bool.false_eq_true,ite_false,zero_sub]
  ring

variable (a b : I → V) (F : Finset I)
def part (p c : ℝ) :=
  ∑ H ∈ F.powerset, c^H.card * ∏ i,moment p (degree a b H i)
def interaction (p c : ℝ) (σ : V → Bool) :=
  ∏ e ∈ F, (1+c*((occ (σ (a e))-p)*(occ (σ (b e))-p)))

theorem expand (p c : ℝ) :
    (∑ σ : V → Bool, (∏ i,law p (σ i))*interaction a b F p c σ) = part a b F p c := by
  have hp (σ : V → Bool) :
      interaction a b F p c σ = ∑ H ∈ F.powerset,
      c^H.card * atEnds a b H (fun i => occ (σ i)-p) := by
    simp only [interaction, atEnds, add_comm (1:ℝ),Finset.prod_add,prod_const_one,
      mul_one,prod_mul_distrib,prod_const]
  simp only [part,hp,mul_sum,group]
  rw [sum_comm]
  refine sum_congr rfl ?_
  intro H _
  rw [←independent,mul_sum]
  refine sum_congr rfl ?_
  intro σ _
  ring

theorem no_leaf (H : Finset I) (p c : ℝ) (i : V) (h : degree a b H i=1) :
    c^H.card * (∏ j,moment p (degree a b H j))=0 := by
  have hv := prod_eq_zero (mem_univ i) (f:=fun j => moment p (degree a b H j))
    (by dsimp only; rw [h,leaf])
  rw [hv,mul_zero]

theorem half (d : ℕ) :
    moment (1/2) d = if Even d then (1/2:ℝ)^d else 0 := by
  unfold moment
  rw [show (1:ℝ)-1/2=1/2 by norm_num,neg_eq_neg_one_mul,mul_pow]
  by_cases h : Even d
  · rw [if_pos h,h.neg_one_pow]; ring
  · rw [if_neg h,(Nat.odd_iff_not_even.mpr h).neg_one_pow]; ring

theorem even (c : ℝ) :
    part a b F (1/2) c=∑ H ∈ F.powerset,
      if ∀ i,Even (degree a b H i) then (c/4)^H.card else 0 := by
  refine sum_congr rfl ?_
  intro H _
  by_cases ok : ∀ i,Even (degree a b H i)
  · rw [if_pos ok]
    simp only [half,ok,ite_true]
    have h := group a b H (fun _ => 1/2)
    simp only at h
    rw [←h]
    simp only [atEnds,prod_const,←mul_pow]
    congr 1
    ring
  · rw [if_neg ok]
    push_neg at ok
    obtain ⟨i,h⟩ := ok
    have hv := prod_eq_zero (mem_univ i) (f:=fun j => moment (1/2) (degree a b H j))
      (by dsimp only; rw [half,if_neg h])
    rw [hv,mul_zero]

def gas (x : V → ℝ) (v : ℝ) :=
  ∑ σ : V → Bool, (∏ i,if σ i then x i else 1)*
    ∏ e ∈ F, (1+v*occ (σ (a e))*occ (σ (b e)))

theorem edge_prod (u v : ℝ) (h : mass u v ≠ 0) (g : edge u v ≠ 0) (σ : V → Bool) :
    (∏ e ∈ F, (1+v*occ (σ (a e))*occ (σ (b e)))) =
    ((∏ i, (1+v*u*occ (σ i))^degree a b F i) / (mass u v)^F.card) *
      interaction a b F (prob u v) (coeff u v) σ := by
  have hb (l : Bool) : occ l=0 ∨ occ l=1 := by cases l <;> simp [occ]
  have hh := group a b F (fun i => 1+v*u*occ (σ i))
  simp only at hh
  rw [←hh,atEnds,interaction,←prod_const,←prod_div_distrib,←prod_mul_distrib]
  apply prod_congr rfl
  intro e _
  rw [centered u v _ _ h g (hb _) (hb _)]
  ring

theorem resummed (x : V → ℝ) (u v : ℝ) (h : mass u v ≠ 0) (g : edge u v ≠ 0)
    (balance : ∀ i, (1+x i*(edge u v)^degree a b F i)*prob u v =
                     x i*(edge u v)^degree a b F i) :
    gas a b F x v =
    ((∏ i, (1+x i*(edge u v)^degree a b F i)) / (mass u v)^F.card) *
       part a b F (prob u v) (coeff u v) := by
  have node (i : V) (l : Bool) :
      (if l then x i else 1)*(1+v*u*occ l)^degree a b F i=
         (1+x i*(edge u v)^degree a b F i)*law (prob u v) l := by
    cases l
    · simp only [occ,law,Bool.false_eq_true,ite_false,mul_zero,add_zero,one_pow,one_mul]
      linear_combination balance i
    · simp only [occ,law,ite_true,mul_one]
      exact (balance i).symm
  rw [gas,←expand,mul_sum]
  refine sum_congr rfl ?_
  intro σ _
  have sites := prod_congr (s₁:=univ) (s₂:=univ) rfl (fun i _ => node i (σ i))
  simp only [prod_mul_distrib] at sites
  rw [edge_prod a b F u v h g]
  rw [←mul_assoc,←mul_div_assoc,sites]
  ring

theorem balanced (u v z : ℝ) (h : mass u v ≠ 0)
    (odds : z*(1-u)=u*edge u v) : (1+z)*prob u v=z := by
  unfold prob
  field_simp
  unfold mass edge
  unfold edge at odds
  linear_combination -odds

theorem zero_field (q : ℝ) (hq : 0<q) :
    gas a b F (fun i => q^(degree a b F i)) (1/q^2-1) =
      ((2:ℝ)^(Fintype.card V)/(2/(1+q))^F.card)*
      ∑ H ∈ F.powerset, if ∀ i,Even (degree a b H i) then
          ((1-q)/(1+q))^H.card else 0 := by
  let u := q/(1+q)
  let v := 1/q^2-1
  have ht : 1+q ≠ 0 := by linarith
  obtain ⟨he,hm,hp,hl⟩ := uniform q hq.ne' ht
  have h : mass u v ≠ 0 := by rw [hm]; exact div_ne_zero (by norm_num) ht
  have g : edge u v ≠ 0 := by rw [he]; exact one_div_ne_zero hq.ne'
  have val (i : V) : q^(degree a b F i)*edge u v^(degree a b F i)=1 := by
    rw [←mul_pow,he,mul_one_div,div_self hq.ne',one_pow]
  have ok (i : V) : (1+q^(degree a b F i)*edge u v^(degree a b F i))*prob u v =
    q^(degree a b F i)*edge u v^(degree a b F i) := by rw [val,hp]; norm_num
  have cp : coeff u v/4=(1-q)/(1+q) := by
    change coeff u v * s (prob u v) = _ at hl
    rw [hp,s] at hl
    linarith
  rw [resummed a b F _ u v h g ok]
  simp only [val,show (1:ℝ)+1=2 by norm_num,prod_const,card_univ]
  rw [hm,hp,even,cp]

#print axioms balanced
#print axioms zero_field
#print axioms group
#print axioms independent
#print axioms expand
#print axioms no_leaf
#print axioms half
#print axioms even
#print axioms edge_prod
#print axioms resummed
end
end Core192
