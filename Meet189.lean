import PlaneGF189
import Mathlib.Tactic.LinearCombination

/-! Longitude s^3 in the contribution of the newly switched column.
A block of d steps between meetings has h = d-1 distinct-column
interior steps. The weight 2h(2h+1) marks one such block. -/
namespace Meet189
open Shell188 ShellGF188 PlaneGF189 PowerSeries
noncomputable section

def mark (n : ℕ) : ℚ := 2*n*(2*(n:ℚ)+1)
def W : S := X * mk (fun n => mark n * F n)
def extra (r : ℕ) : ℚ :=
  2*4^r + (2*r+1)*(2*(r:ℚ)-6)/3*B r
def three (r : ℕ) : ℚ :=
  4*((r:ℚ)*(2*r-1)*(B r-1)+extra r)

/-- A path ending in a run of h distinct-column steps has excess mark h.
The first coordinate is the height-zero term of degree two. The second
is the height-two leading term. The third is the s^3 term at height one. -/
def state (n h z : ℚ) := (4*h,2*n+1,n*(2*n-1)+z+2*h*(2*h+1))
def apart (p : ℚ × ℚ × ℚ) :=
  (p.1+4, p.2.1+2, p.2.2+2*p.2.1+5+2*p.1)
def meet (p : ℚ × ℚ × ℚ) :=
  ((0:ℚ), p.2.1+2, p.2.2+2*p.2.1-1)

theorem initial : state 0 0 0 = (0,1,0) := by norm_num [state]

theorem run (n h z : ℚ) :
    apart (state n h z)=state (n+1) (h+1) z ∧
    meet (state n h z)=state (n+1) 0 (z+2*h*(2*h+1)) := by
  simp only [apart,meet,state,Prod.mk.injEq]
  refine ⟨⟨?_,?_,?_⟩,⟨?_,?_,?_⟩⟩ <;> ring

theorem fifth (n : ℕ) : coeff ℚ n (PlaneGF189.H^5) =
    (2*(n:ℚ)+1)*(2*n+3)/3*B n := by
  have eq : PlaneGF189.H^5-C ℚ 4*(X*PlaneGF189.H^5) = PlaneGF189.H^3 := by
    calc
      _ = ((1-C ℚ 4*X)*PlaneGF189.H^2)*PlaneGF189.H^3 := by ring
      _ = _ := by rw [stretch,one_mul]
  induction n with
  | zero =>
    have z := congrArg (coeff ℚ 0) eq
    rw [map_sub,coeff_C_mul,coeff_zero_eq_constantCoeff_apply (X*_),
       map_mul,constantCoeff_X,zero_mul,mul_zero,sub_zero] at z
    rw [z,cube]
    norm_num
  | succ n ih =>
    have z := congrArg (coeff ℚ (n+1)) eq
    rw [map_sub,coeff_C_mul,coeff_succ_X_mul,ih,cube,Nat.cast_succ] at z
    rw [Nat.cast_succ]
    linear_combination z - (4*(n:ℚ)+6)/3 * central n

theorem marked :
    W = PlaneGF189.H^3 - C ℚ 3*PlaneGF189.H + C ℚ 2 := by
  apply PowerSeries.ext
  intro n
  cases n with
  | zero =>
    rw [W,coeff_zero_eq_constantCoeff_apply (X*_),map_mul,constantCoeff_X,zero_mul,
        map_add,map_sub,coeff_C_mul,cube,PlaneGF189.H,coeff_mk,coeff_zero_eq_constantCoeff_apply (C ℚ _)]
    norm_num [base]
  | succ n =>
    rw [W,coeff_succ_X_mul,coeff_mk,map_add,map_sub,coeff_C_mul,cube,
      PlaneGF189.H,coeff_mk,coeff_succ_C,mark,Nat.cast_succ]
    linear_combination 2*(n:ℚ)*primitive n

theorem one_return (n : ℕ) :
    coeff ℚ n (PlaneGF189.H*W*PlaneGF189.H) = extra n := by
  rw [marked,show PlaneGF189.H*(PlaneGF189.H^3 - C ℚ 3*PlaneGF189.H + C ℚ 2)*PlaneGF189.H =
      PlaneGF189.H^5 - C ℚ 3*PlaneGF189.H^3 + C ℚ 2*PlaneGF189.H^2 by ring]
  rw [map_add,map_sub,coeff_C_mul,coeff_C_mul,fifth,cube,PlaneGF189.sq,extra]
  ring

theorem extract (n : ℕ) :
    4*((n:ℚ)*(2*n-1)*coeff ℚ n PlaneGF189.H +
      coeff ℚ n (PlaneGF189.H*W*PlaneGF189.H) -
      (n:ℚ)*(2*n-1)) = three n := by
  rw [one_return,PlaneGF189.H,coeff_mk,three]
  ring

#print axioms initial
#print axioms run
#print axioms fifth
#print axioms marked
#print axioms one_return
#print axioms extract
end
end Meet189
