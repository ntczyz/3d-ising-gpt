import Shell188

/-! Summing one backwards step in all shortest-pair path counts.
All coefficient multiplicities start from binomial direction strings. -/
namespace Detour189
open Finset Shell188
open scoped BigOperators

theorem convolve (m l k : ℕ) :
    (∑ i ∈ range (k+1), m.choose i*l.choose (k-i))=(m+l).choose k := by
  induction m generalizing k with
  | zero =>
    rw [sum_range_succ']
    simp [Nat.choose_eq_zero_of_lt (Nat.succ_pos _)]
  | succ m ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [show m+1+l=m+l+1 by omega,Nat.choose_succ_succ' (m+l) k,←ih k,←ih (k+1)]
      rw [sum_range_succ']
      simp only [Nat.succ_eq_add_one,Nat.choose_succ_succ',add_mul,
                 Nat.add_sub_add_right,sum_add_distrib,Nat.choose_zero_right,Nat.sub_zero,one_mul]
      rw [sum_range_succ' (fun i => m.choose i*l.choose (k+1-i))]
      simp only [Nat.choose_zero_right,Nat.sub_zero,one_mul,add_assoc,Nat.add_sub_add_right]

def P (r a : ℕ) : ℚ := r.choose a

theorem all (r : ℕ) : (∑ i ∈ range (r+1), P r i * P r i) = B r := by
  have h := convolve r r r
  rw [←two_mul] at h
  unfold B P
  rw [←h]
  push_cast
  refine sum_congr rfl ?_
  intro i hi
  rw [Nat.choose_symm (Nat.le_of_lt_succ (mem_range.mp hi))]

def e (r a : ℕ) : ℚ := ((r:ℚ)-a+1)*P r a*P r (a+1)
def pair (r a : ℕ) : ℚ :=
  P r a*(((r:ℚ)-a+1)*P r (a+1)+((a:ℚ)+1)*P r (r-a+1))

theorem west (n : ℕ) :
    2*(∑ i ∈ range (n+1+1), e (n+1) i) =
     ((n:ℚ)+4)*P (2*(n+1)) n := by
  have end0 : e (n+1) (n+1)=0 := by
    simp only [e,P,Nat.choose_eq_zero_of_lt (Nat.lt_succ_self (n+1)),Nat.cast_zero,mul_zero]
  rw [sum_range_succ,end0,add_zero,two_mul]
  conv_lhs => rhs; rw [← sum_range_reflect (e (n+1)) (n+1)]
  have t : P (2*(n+1)) n =
      ∑ i ∈ range (n+1),P (n+1) i*P (n+1) (n-i) := by
    unfold P
    rw [two_mul,←convolve]
    push_cast
    rfl
  rw [←sum_add_distrib,t,mul_sum]
  refine sum_congr rfl ?_
  intro i hi
  have h := Nat.le_of_lt_succ (mem_range.mp hi)
  have a : P (n+1) (n-i)=P (n+1) (i+1) := by
    unfold P
    rw [Nat.choose_symm_of_eq_add (by omega : n+1=n-i+(i+1))]
  have b : P (n+1) (n-i+1)=P (n+1) i := by
    unfold P
    rw [Nat.choose_symm_of_eq_add (by omega : n+1=n-i+1+i)]
  simp only [e,Nat.add_sub_cancel,a,b,Nat.cast_sub h,Nat.cast_succ]
  ring

theorem both (n : ℕ) :
    (∑ i ∈ range (n+1+1), pair (n+1) i) = ((n:ℚ)+4)*P (2*(n+1)) n := by
  rw [←west,two_mul]
  conv_rhs => rhs; rw [← sum_range_reflect (e (n+1)) (n+1+1)]
  rw [←sum_add_distrib]
  refine sum_congr rfl ?_
  intro i hi
  have h := Nat.le_of_lt_succ (mem_range.mp hi)
  have a : P (n+1) (n+1-i)=P (n+1) i := by
    unfold P
    rw [Nat.choose_symm h]
  simp only [pair,e,Nat.add_sub_cancel,a,Nat.cast_sub h]
  ring

def horizontal (r : ℕ) : ℚ :=
  8*(((r:ℚ)+3)*P (2*r) (r-1)-(r:ℚ)*(r+1))

theorem subtract_axes (n : ℕ) :
    2*(4*(∑ i ∈ range (n+1+1), pair (n+1) i) -
           4*((n:ℚ)+1)*(n+2)) = horizontal (n+1) := by
  rw [both,horizontal,Nat.add_sub_cancel,Nat.cast_succ]
  ring

#print axioms convolve
#print axioms all
#print axioms west
#print axioms both
#print axioms subtract_axes
end Detour189
