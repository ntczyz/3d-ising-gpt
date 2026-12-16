import Cross188

/-! Exact all-k outer contribution to the zero-separation coefficient.
The radius index of shell r is r+1; the order index of J r is r+1. -/
namespace Zero188
open Shell188 Cross188 Finset
open scoped BigOperators

theorem height_two (j : ℕ) : heights 2 j = ((j:ℚ)+2)*(j+1)/2 := by
  unfold heights
  have h : (j+2:ℕ).choose j = (j+2:ℕ).choose 2 :=
    Nat.choose_symm_of_eq_add rfl
  rw [h]
  have u := Nat.succ_mul_choose_eq (j+1) 1
  have v : ((j:ℚ)+2)*(j+1) = ((Nat.choose (j+2) 2:ℚ)*2) := by
    rw [Nat.choose_one_right] at u
    exact_mod_cast u
  linarith only [v]

theorem collapse (r i : ℕ) (hi : i ≤ r) :
    B i * F (r-i)*(heights 2 (2*(r+1))-heights 2 (2*i+1)) =
    B i * B (r+1-i)*((r:ℚ)+1+i+2) := by
  have e : heights 2 (2*(r+1))-heights 2 (2*i+1) =
      (2*((r-i:ℕ):ℚ)+1)*((r:ℚ)+1+i+2) := by
    rw [height_two,height_two,Nat.cast_sub hi]
    push_cast
    ring
  rw [e,show r+1-i=r-i+1 by omega,← primitive (r-i)]
  ring

def fullSum (R : ℕ) := ∑ i ∈ range (R+1), B i*B (R-i)*((R:ℚ)+i+2)

theorem sum_eq (R : ℕ) : 4*fullSum R = (6*(R:ℚ)+8)*4^R := by
  have e : fullSum R = ((R:ℚ)+2)*Shell188.conv R + weighted R := by
    unfold fullSum Shell188.conv weighted
    rw [mul_sum,← sum_add_distrib]
    refine sum_congr rfl ?_
    intros
    ring
  rw [e,← convolution]
  linarith only [symmetry R]

theorem second (r : ℕ) :
    shell r 2 = (6*((r:ℚ)+1)+8)*4^(r+1) - 8*((r:ℚ)+2)*B (r+1)
       - 4*((r:ℚ)+1)-2 := by
  have e := sum_eq (r+1)
  unfold fullSum at e
  rw [sum_range_succ,Nat.sub_self,base,mul_one,Nat.cast_succ] at e
  unfold shell
  rw [sum_congr rfl (fun i hi => collapse r i (Nat.le_of_lt_succ (mem_range.mp hi))),
      height_two,height_two]
  push_cast
  linarith only [e]

def formula (k : ℕ) : ℚ :=
  (144*(k:ℚ)+160)*4^k-(192*(k:ℚ)+128)*B k-32*k-16

theorem at_root (r : ℕ) : J r 0 = formula (r+1) := by
  rw [recurrence,second,first,nzero,second,height_one,formula,
      pow_succ (4:ℚ) (r+1)]
  have e := central (r+1)
  push_cast at e ⊢
  linarith only [e]

#print axioms height_two
#print axioms collapse
#print axioms sum_eq
#print axioms second
#print axioms at_root
end Zero188
