import Tails192
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! A two-sided zero-field approximation using only two finite field
polynomials, and an absolutely convergent sum of finite blocks. -/
namespace Bracket192
open Finset
open scoped BigOperators
noncomputable section

theorem secant (P₀ P₁ Q₀ Q₁ x y L h : ℝ)
    (a : P₁-P₀ ≤ L*x) (b : L*y≤Q₁-Q₀)
    (c : P₀≤Q₀) (d : Q₁≤P₁+h)
    (p : 0<L) :
    y-h/L ≤ x := by
  rw [sub_le_comm,le_div_iff p]
  linarith

theorem ratio (M L h : ℝ) (m : 1≤M) (lh : 1/(2*(M+1))≤L)
    (p : 0≤h) (u : h≤1/(2*M^2)) : h/L≤2/M := by
  have a : 0<M := by linarith
  have g : 0<1/(2*(M+1)) := by positivity
  apply le_trans (div_le_div_of_nonneg_left p g lh)
  apply le_trans (div_le_div_of_nonneg_right u g.le)
  field_simp
  rw [div_le_div_iff (by positivity) a]
  nlinarith

theorem two (x y u F G e w : ℝ) (lo : y-w≤x) (hi : x≤u)
    (f : |F-y|≤e) (g : |G-u|≤e) :
    F-e-w≤x ∧ x≤G+e := by
  rw [abs_le] at f g
  constructor <;> linarith

def err (j : ℕ) : ℝ := (9/16)*(1/8)^j

theorem sum_err (n : ℕ) : (∑ j ∈ range n,err j)+8/7*err n=9/14 := by
  induction n with
  | zero => norm_num [err]
  | succ k ih =>
    rw [sum_range_succ,err,err,pow_succ]
    unfold err at ih ⊢
    linarith

theorem difference (F U : ℕ → ℝ) (j : ℕ)
    (close : ∀ k, |F k-U k|≤err k) (mono : U (j+1)≤U j) :
    |F (j+1)-F j|≤ U j-U (j+1)+err j+err (j+1) := by
  have a := abs_le.mp (close j)
  have b := abs_le.mp (close (j+1))
  rw [abs_le]
  constructor <;> linarith

theorem total (F U : ℕ → ℝ)
    (close : ∀ k, |F k-U k|≤err k) (mono : ∀ k,U (k+1)≤U k)
    (lo : ∀ k,0≤U k) (hi : U 0≤1) :
    Summable (fun k : ℕ => |F (k+1)-F k|) := by
  have ep (m : ℕ) : 0≤err m := by unfold err;positivity
  have e (m : ℕ) : (∑ k ∈ range m, err k) ≤ 9/14 := by
    linarith only [sum_err m,ep m]
  apply summable_of_sum_range_le (c:=16/7) (fun _ => abs_nonneg _)
  intro n
  apply le_trans (sum_le_sum (s:=range n) (fun j _ => difference _ _ j close (mono j)))
  rw [sum_add_distrib,sum_add_distrib,sum_range_sub']
  have u := e (n+1)
  rw [sum_range_succ'] at u
  linarith only [u,e n,lo n,hi,ep 0]

theorem blocks (F : ℕ → ℝ) (l : ℕ) :
    F 0+(∑ k ∈ range l,(F (k+1)-F k))=F l := by
  rw [sum_range_sub]; ring

#print axioms secant
#print axioms ratio
#print axioms two
#print axioms sum_err
#print axioms difference
#print axioms total
#print axioms blocks
end
end Bracket192
