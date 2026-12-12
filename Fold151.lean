import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open Finset
open scoped BigOperators
noncomputable section
namespace Fold151

variable {I P : Type*} [Fintype I] [Fintype P]

def visits (w : P → ℝ) (n : P → I → ℕ) (i : I) := ∑ p, w p*(n p i : ℝ)

theorem inverse_am (a : I → ℝ) (ha : ∀ i, 0<a i) (n : I → ℕ) :
    (∑ i, (n i:ℝ)*(1-a i)) ≤ (∏ i, (a i)⁻¹ ^ n i) - 1 := by
  have pos (i : I) : 0 < (a i)⁻¹ ^ n i := pow_pos (inv_pos.mpr (ha _)) _
  refine le_trans ?_ (Real.log_le_sub_one_of_pos (prod_pos (fun i _ => pos i)))
  rw [Real.log_prod univ (fun i => (a i)⁻¹ ^ n i) (fun i _ => (pos i).ne')]
  apply sum_le_sum
  intro i _
  rw [Real.log_pow, Real.log_inv]
  exact mul_le_mul_of_nonneg_left (by linarith [Real.log_le_sub_one_of_pos (ha i)]) (by positivity)

theorem path_test (w : P → ℝ) (n : P → I → ℕ) (a : I → ℝ)
    (hw : ∀ p, 0 ≤ w p) (mass : (∑ p, w p)=1) (ha : ∀ i, 0<a i)
    (sub : (∑ p, w p * ∏ i, (a i)⁻¹ ^ (n p i)) ≤ 1) :
    (∑ i, visits w n i*(1-a i)) ≤ 0 := by
  simp only [visits, sum_mul, mul_assoc]
  rw [sum_comm]
  have b := sum_le_sum (s:=univ) fun p _ =>
    mul_le_mul_of_nonneg_left (inverse_am a ha (n p)) (hw p)
  simp only [mul_sum, mul_sub, mul_one, sum_sub_distrib] at b
  simp only [mul_sub, mul_one, sum_sub_distrib] at *
  linarith

def act (T : I → I → ℝ) (x : I → ℝ) (i : I) := ∑ j, T i j * x j
def ray (T : I → I → ℝ) (x : I → ℝ) := ∑ i, x i * act T x i

theorem occupation_rayleigh (w : P → ℝ) (n : P → I → ℕ) (T : I → I → ℝ)
    (x : I → ℝ) (z m : ℝ) (hw : ∀ p, 0≤w p) (mass : (∑ p, w p)=1)
    (hx : ∀ i, 0<x i) (hx1 : (∑ i, x i*x i)=1) (hm : 0<m) (hz : 0<z)
    (stat : ∀ i, visits w n i=m*(x i*x i))
    (ht : ∀ i, 0 < act T x i)
    (sub : (∑ p, w p * ∏ i, (z*act T x i/x i)⁻¹ ^ n p i) ≤ 1) :
    1 ≤ z * ray T x := by
  have ineq := path_test w n (fun i => z * act T x i / x i) hw mass
    (fun i => div_pos (mul_pos hz (ht i)) (hx i)) sub
  have e (i : I) :
      visits w n i * (1-z*act T x i/x i) =
      m * (x i*x i - z * (x i * act T x i)) := by
    rw [stat]
    have nn := (hx i).ne'
    field_simp
    ring
  change (∑ i, visits w n i * (1-z * act T x i / x i)) ≤ 0 at ineq
  simp only [e, ← mul_sum, sum_sub_distrib, hx1] at ineq
  exact sub_nonpos.mp (nonpos_of_mul_nonpos_right ineq hm)

theorem balance (a b x y : ℝ) (ha : 0<a) (hb : 0<b) :
    2*x*y ≤ x^2/a*b + y^2/b*a := by
  apply le_of_mul_le_mul_right _ (mul_pos ha hb)
  field_simp
  nlinarith [sq_nonneg (b*x-a*y)]

theorem positive_upper (B : I → I → ℝ) (h x : I → ℝ) (l : ℝ)
    (nn : ∀ i j, 0≤B i j) (sym : ∀ i j, B i j=B j i)
    (eig : ∀ i, act B h i = l*h i) (hh : ∀ i, 0<h i)
    (norm : (∑ i, x i*x i)=1) : ray B x ≤ l := by
  let f (i j : I) := B i j * (x i^2/h i) * h j
  have total : (∑ i, ∑ j, f i j)=l := by
    have e (i : I) : (∑ j, f i j)=l*(x i*x i) := by
      calc
        _ = x i^2 / h i * act B h i := by
          rw [act,mul_sum]
          exact sum_congr rfl fun j _ => by dsimp [f]; ring
        _ = _ := by
          rw [eig]
          have nz := (hh i).ne'
          field_simp
          ring
    simp only [e, ← mul_sum, norm, mul_one]
  have br (i j : I) : 2*(x i*(B i j*x j)) ≤ f i j + f j i := by
    dsimp only [f]
    rw [sym j i]
    nlinarith only [mul_le_mul_of_nonneg_left
      (balance (h i) (h j) (x i) (x j) (hh i) (hh j)) (nn i j)]
  have r := sum_le_sum (s:=univ) fun i _ => sum_le_sum (s:=univ) fun j _ => br i j
  rw [show (∑ i, ∑ j, (f i j + f j i)) = l+l from by
    simp only [sum_add_distrib]; rw [total,sum_comm,total]] at r
  unfold ray act
  simp only [←mul_sum] at r
  linarith

theorem fidelity (A : I → I → ℝ) (h x : I → ℝ) (α β z : ℝ)
    (hh : ∀ i, 0<h i) (hz : 0<z)
    (hn : (∑ i, h i*h i)=1) (xn : (∑ i, x i*x i)=1)
    (sym : ∀ i j, A i j=A j i)
    (eig : ∀ i, act A h i=α*h i)
    (minor : ∀ i j, β*h i*h j ≤ A i j)
    (low : 1 ≤ z * ray A x) :
    z*β * (1-(∑ i, h i*x i)^2) ≤ z*α-1 := by
  let B := fun i j => A i j - β*h i*h j
  have r (v : I → ℝ) (i : I) :
      act B v i=act A v i - β*h i*(∑ j, h j*v j) := by
    dsimp only [act,B]
    simp only [sub_mul,sum_sub_distrib, mul_assoc, ← mul_sum]
  have be (i : I) : act B h i=(α-β)*h i := by
    rw [r,eig,hn]
    ring
  have bs (i j : I) : B i j=B j i := by
    dsimp only [B]
    rw [sym i j]
    ring
  have b := positive_upper B h x (α-β) (fun i j => sub_nonneg.mpr (minor i j)) bs be hh xn
  have rem : ray B x=ray A x - β*(∑ i, h i*x i)^2 := by
    simp only [ray,r,mul_sub,sum_sub_distrib]
    congr 1
    rw [sq,← mul_assoc]
    simp only [mul_sum,sum_mul]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  rw [rem] at b
  nlinarith only [low,mul_le_mul_of_nonneg_left b hz.le]

#print axioms inverse_am
#print axioms path_test
#print axioms occupation_rayleigh
#print axioms positive_upper
#print axioms fidelity


theorem gram_diagonal (f g : I → ℝ) (a h : ℝ) (ha : 0<a)
    (gg : (∑ k, g k ^ 2)=a) (e : (∑ k, f k*g k)=a*h) :
    a*h^2 ≤ ∑ k, f k ^ 2 := by
  have z := sum_mul_sq_le_sq_mul_sq univ f g
  rw [gg,e] at z
  apply le_of_mul_le_mul_right _ ha
  nlinarith only [z]

theorem entry_minor (r u v a s t : ℝ) (hu : 0≤u) (hv : 0≤v) (ha : 0<a)
    (hs : a*s^2 ≤ u^2) (ht : a*t^2 ≤ v^2) (hr : 0≤r) :
    (r*a)*s*t ≤ r*u*v := by
  have b := mul_le_mul hs ht (by positivity) (by positivity)
  have b' : a*s*t ≤ u*v := by
    by_contra! h
    have j := mul_self_lt_mul_self (mul_nonneg hu hv) h
    nlinarith only [b,j]
  nlinarith only [mul_le_mul_of_nonneg_left b' hr]

def obs (p : I → I) (w x : I → ℝ) := ∑ i, x i * (w i * x (p i))

theorem obs_bound (h x w : I → ℝ) (p : I → I)
    (hp : Function.Involutive p) (hw : ∀ i, w i^2=1) (hwp : ∀ i, w (p i)=w i)
    (hn : (∑ i, h i*h i)=1) (xn : (∑ i, x i*x i)=1) :
    (obs p w x - obs p w h)^2 ≤ 4*(1-(∑ i, h i*x i)^2) := by
  have reindex (f : I → ℝ) : (∑ i, f (p i))=∑ i, f i :=
    Fintype.sum_equiv (Equiv.ofBijective p hp.bijective) _ _ (fun _ => rfl)
  have A : (∑ i, (x i-h i)^2)=2-2*(∑ i, h i*x i) := by
    have e (i : I) : (x i-h i)^2=x i*x i + h i*h i - 2*(h i*x i) := by ring
    simp only [e,sum_add_distrib,sum_sub_distrib,←mul_sum,xn,hn]
    ring
  have B : (∑ i, (w i*(x (p i)+h (p i)))^2)=2+2*(∑ i, h i*x i) := by
    simp only [mul_pow,hw,one_mul]
    rw [reindex (fun i => (x i+h i)^2)]
    have e (i : I) : (x i+h i)^2=x i*x i + h i*h i + 2*(h i*x i) := by ring
    simp only [e,sum_add_distrib,←mul_sum,xn,hn]
    ring
  have C : (∑ i, (x i-h i)*(w i*(x (p i)+h (p i))))=obs p w x - obs p w h := by
    have e (i : I) : (x i-h i)*(w i*(x (p i)+h (p i)))=
        x i*(w i*x (p i)) - h i*(w i*h (p i)) +
          (x i*(w i*h (p i))-x (p i)*(w (p i)*h (p (p i)))) := by
      rw [hwp,hp]
      ring
    simp only [e,sum_add_distrib,sum_sub_distrib]
    rw [reindex (fun i => x i*(w i*h (p i))),sub_self,add_zero]
    rfl
  have b := sum_mul_sq_le_sq_mul_sq univ (fun i => x i-h i)
    (fun i => w i*(x (p i)+h (p i)))
  rw [A,B,C] at b
  nlinarith only [b]

#print axioms gram_diagonal
#print axioms entry_minor
#print axioms obs_bound


theorem temple (p l : I → ℝ) (α a u : ℝ)
    (hnn : ∀ i, 0≤p i) (hm : (∑ i, p i)=1) (avg : (∑ i, p i*l i)=a)
    (spec : ∀ i, l i=α ∨ l i≤u) (hu : u<a) (ha : a≤α) :
    α ≤ a + (∑ i, p i*(l i-a)^2)/(a-u) := by
  have aux (i : I) : 0 ≤ (l i-α)*(l i-u) := by
    rcases spec i with e|e
    · rw [e,sub_self,zero_mul]
    exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
  have point (i : I) :
      p i*((α-a)*(a-u)) + (α+u-2*a)*(p i*l i-p i*a) ≤ p i*(l i-a)^2 := by
    nlinarith only [mul_nonneg (hnn i) (aux i)]
  have cmp := sum_le_sum (s:=univ) fun i _ => point i
  rw [sum_add_distrib,←sum_mul,←mul_sum,sum_sub_distrib,←sum_mul,hm,avg] at cmp
  apply le_add_of_sub_left_le
  exact (le_div_iff (sub_pos.mpr hu)).mpr (by linarith)

theorem residual_angle [DecidableEq I] (p l : I → ℝ) (a u : ℝ) (o : I)
    (hnn : ∀ i, 0≤p i) (hm : (∑ i, p i)=1)
    (spec : ∀ i, i≠o → l i≤u) (hu : u<a) :
    (a-u)^2*(1-p o) ≤ ∑ i, p i*(l i-a)^2 := by
  have point (i : I) : p i*(a-u)^2 ≤
      p i*(l i-a)^2 + (if i=o then p i*(a-u)^2 else 0) := by
    by_cases eq : i=o
    · rw [if_pos eq]
      exact le_add_of_nonneg_left (mul_nonneg (hnn i) (sq_nonneg _))
    rw [if_neg eq,add_zero]
    apply mul_le_mul_of_nonneg_left _ (hnn i)
    have h := spec i eq
    nlinarith only [mul_nonneg (sub_nonneg.mpr h) (show 0≤(a-u)+(a-l i) by linarith)]
  have cmp := sum_le_sum (s:=univ) fun i _ => point i
  rw [←sum_mul,hm,sum_add_distrib] at cmp
  simp only [sum_ite_eq',mem_univ,ite_true] at cmp
  linarith

#print axioms temple
#print axioms residual_angle
end Fold151
