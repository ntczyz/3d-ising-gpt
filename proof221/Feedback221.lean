import Finite221
set_option autoImplicit false
namespace Interval221
variable {I : Type}

def cube (l u : ℝ) (x : I→ℝ) := ∀i,l≤x i ∧ x i≤u
def near (x y : I→ℝ) (d : ℝ) := ∀ i, |x i-y i|≤d
def perturbation (E : (I→ℝ)→I→ℝ) (l u : ℝ) :=
  ∀x,cube l u x → ∀i,|E x i|≤(u-l)/4
def small (E : (I→ℝ)→I→ℝ) :=
  ∀x y d,cube 0 1 x → cube 0 1 y → near x y d → near (E x) (E y) (d/2)

theorem near_join (x y z : I→ℝ) (p q : ℝ) (h : near x y p) (k : near y z q) :
    near x z (p+q) := fun i=>le_trans (abs_sub_le _ (y i) _) (add_le_add (h i) (k i))

theorem quantize (E : (I→ℝ)→I→ℝ) (s : small E) (x y : I→ℝ)
    (u : cube 0 1 x) (v : cube 0 1 y) (d : ℝ) (e : near x y d) :
    near (x+E x) (y+E y) (d+d/2) := by
  intro i
  simp only [Pi.add_apply]
  rw [show x i+E x i-(y i+E y i)=(x i-y i)+(E x i-E y i) by ring]
  exact le_trans (abs_add _ _) (add_le_add (e i) (s _ _ _ u v e i))

theorem iterates (l u : ℝ) (x : I→ℝ) (p : cube l u x) (a : 0≤l) (b : u≤1) :
    cube 0 1 x := fun i=>⟨le_trans a (p i).1,le_trans (p i).2 b⟩

theorem inverse (E : (I→ℝ)→I→ℝ) (l u : ℝ) (a : 0≤l) (b : l<u) (c : u≤1)
    (p : perturbation E l u) (s : small E) (z : I→ℝ)
    (h : cube (l+(u-l)/4) (u-(u-l)/4) z) (n : ℕ) :
    ∃x,cube l u x ∧ near (x+E x) z ((1/2)^n) := by
  induction n with
  | zero =>
    have t : cube l u z := by
      intro i
      obtain ⟨hi,hj⟩ := h i
      constructor <;> linarith
    refine ⟨z,t,?_⟩
    intro i
    simp only [Pi.add_apply,add_sub_cancel_left,pow_zero]
    exact le_trans (p _ t _) (by linarith)
  | succ n ih =>
    obtain ⟨x,y,g⟩ := ih
    let w := z-E x
    have q : cube l u w := by
      intro i
      obtain ⟨hi,hj⟩ := h i
      obtain ⟨r,t⟩ := abs_le.mp (p x y i)
      change l≤z i-E x i ∧ z i-E x i≤u
      constructor <;> linarith
    have diff : near w x ((1/2)^n) := by
      intro i
      change |(z i-E x i)-x i|≤_
      rw [show z i-E x i-x i=z i-(x+E x) i by simp only [Pi.add_apply];ring,abs_sub_comm]
      exact g i
    have k := s _ _ _ (iterates _ _ _ q a c) (iterates _ _ _ y a c) diff
    refine ⟨w,q,?_⟩
    intro i
    rw [show (w+E w) i-z i=E w i-E x i by change z i-E x i+E w i-z i=_;ring,
      pow_succ,←div_eq_mul_one_div]
    exact k i

#print axioms near_join
#print axioms quantize
#print axioms iterates
#print axioms inverse
end Interval221
