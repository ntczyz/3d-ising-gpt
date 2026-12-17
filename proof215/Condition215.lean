import Tail214
namespace Pinned215
open Finset Filter
open scoped Topology
noncomputable section
variable {I : Type*}

def avg (E : Finset I) (p x : I → ℝ) := ∑ i ∈ E,p i*x i

def plus (E : Finset I) (p x y : I → ℝ) :=
  (∑ i ∈ E,p i*((1+y i)/2)*x i)/(∑ i ∈ E,p i*((1+y i)/2))

def cov (E : Finset I) (p x y : I → ℝ) :=
  avg E p (fun i=>x i*y i)-avg E p x*avg E p y

theorem condition (E : Finset I) (p x y : I → ℝ) (norm : ∑ i ∈ E,p i=1)
    (pos : 0 ≤ avg E p y) :
    (1+avg E p y)*(plus E p x y-avg E p x)=cov E p x y := by
  have den : (∑ i ∈ E,p i*((1+y i)/2)) = (1+avg E p y)/2 := by
    simp only [←mul_div_assoc,←sum_div,mul_add,mul_one,sum_add_distrib,norm,avg]
  have num : (∑ i ∈ E,p i*((1+y i)/2)*x i) =
      (avg E p x+avg E p (fun i => x i*y i))/2 := by
    rw [avg,avg,←sum_add_distrib,sum_div]
    exact sum_congr rfl fun i _ => by ring
  have _h : 0<1+avg E p y := by linarith
  rw [plus,den,num,cov]
  field_simp
  ring

theorem single (a b A B c d g h : ℝ) (p : 0≤b) (q : b≤B)
    (non : 0≤h) (ghs : h≤g) (low : (1+b)*(c-a)=g) (high : (1+B)*(d-A)=h) :
    d-c≤A-a := by
  have u : 0 ≤ d-A := nonneg_of_mul_nonneg_right (non.trans high.ge) (by linarith)
  have z : d-A ≤ c-a := by
    apply le_of_mul_le_mul_left _ (by linarith : 0<1+b)
    linarith only [low,high,ghs,mul_le_mul_of_nonneg_right q u]
  linarith

theorem monotoneUpdate (E : Finset I) (p q x y : I → ℝ)
    (norm : ∑ i ∈ E,p i=1) (norm2 : ∑ i ∈ E,q i=1) (pos : 0 ≤ avg E p y)
    (up : avg E p y ≤ avg E q y) (gks : 0 ≤ cov E q x y)
    (ghs : cov E q x y ≤ cov E p x y) :
    plus E q x y-plus E p x y ≤ avg E q x-avg E p x :=
  single _ _ _ _ _ _ _ _ pos up gks ghs (condition _ _ _ _ norm pos)
    (condition _ _ _ _ norm2 (pos.trans up))

theorem cascade (m M b B c C : ℕ → ℝ) (n : ℕ)
    (h : ∀ i<n, 0≤ b i ∧ b i≤B i ∧ 0≤C i ∧ C i≤c i ∧
       (1+b i)*(m (i+1)-m i)=c i ∧ (1+B i)*(M (i+1)-M i)=C i) :
    M n-m n ≤ M 0-m 0 := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    obtain ⟨p,q,u,v,a,d⟩ := h n (by omega)
    exact (single _ _ _ _ _ _ _ _ p q u v a d).trans
      (ih (fun i hi => h i (by omega)))

theorem limitFour (a b c d : ℕ → ℝ) (A B C D : ℝ)
    (p : Tendsto a atTop (𝓝 A)) (q : Tendsto b atTop (𝓝 B))
    (r : Tendsto c atTop (𝓝 C)) (s : Tendsto d atTop (𝓝 D))
    (h : ∀ᶠ n in atTop,a n-b n≤c n-d n) : A-B≤C-D :=
  le_of_tendsto_of_tendsto (p.sub q) (r.sub s) h

#print axioms condition
#print axioms single
#print axioms monotoneUpdate
#print axioms cascade
#print axioms limitFour
end
end Pinned215
