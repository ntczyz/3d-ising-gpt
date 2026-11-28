import Collective70
namespace Span72

-- A connected family grown in overlap order uses at least one repeated
-- site per added interval. The following is the corresponding size budget.
theorem cluster_budget (total span rods extra : ℕ)
    (overlap : span + rods ≤ total + 1) (weight : total ≤ span+extra) :
    rods ≤ extra+1 := by omega

open scoped BigOperators
theorem row_dom {ι : Type*} [Fintype ι] (a f : ι → ℝ) (B R : ℝ)
    (ha : ∀ i, 0≤a i) (hf : ∀ i, f i ≤ B) (hb : 0≤B)
    (hs : ∑ i, a i ≤ R) :
    ∑ i, a i*f i ≤ R*B := by
  calc
    _ ≤ ∑ i, a i*B := Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (hf i) (ha i))
    _ = (∑ i, a i)*B := (Finset.sum_mul _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_right hs hb

theorem range_eq (q : ℝ) (hd : 0<1-3*q) :
    q*((1+q)/(1-3*q)) < 1 ↔ q^2+4*q<1 := by
  rw [←mul_div_assoc,div_lt_iff hd]; constructor <;> intro h <;> nlinarith

theorem numerical_ratio : ((5/23 : ℚ)*((1+5/23)/(1-3*(5/23))))^2=(35/46 : ℚ)^2 := by norm_num

-- Actual planar moments at q_parallel=1/2 on the open square.
def states := List.range 16
def pc (s : Nat) := ((List.range 4).filter (fun i => s.testBit i)).length
def wt (s : Nat) : ℤ := 2^(4-((Collective70.lattice 2 2).filter
  (fun e => s.testBit e.1 != s.testBit e.2)).length)
def c (a : Nat) : ℚ :=
  ((states.map (fun s => (-1:ℤ)^(pc (s &&& a))*wt s)).sum : ℚ) /
    ((states.map wt).sum : ℚ)
def P := states.filter (fun a => pc a == 2)
def cov (a b : Nat) := c (a ^^^ b) - c a*c b
def dot (a b : Nat → ℚ) := (P.map (fun i => a i*b i)).sum
def step (v : Nat → ℚ) (a : Nat) := dot (cov a) v
def f₁ := dot c c
def f₂ := dot c (step c)
def f₃ := dot (step c) (step c)
def h₃ := 2*c 15*step (step c) 15 + (step c 15)^2 -3*f₁*f₃-f₂^2
theorem square_jets : f₃=9657980928/4750104241 ∧
    h₃= -35136512335872/7984925229121 := by native_decide
end Span72
