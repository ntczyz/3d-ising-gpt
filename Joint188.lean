import ShellGF188
import Cross188

/-! Joint series of the first-reached fourth-band shells, with the
leading 24 included. The x and y in ℚ[[y]][[x]] eventually stand for
t^2 and t^4 z respectively. No division by either variable is used. -/
namespace Joint188
open PowerSeries Shell188 ShellGF188 Cross188
noncomputable section

def diff (k n : ℕ) : ℚ := shell k (n+2) - 2*shell k (n+1) + shell k n
def head (k : ℕ) : S := X * C ℚ (shell k 1)
def edge (k : ℕ) : S := (1-X)^2 * layer k - head k
def extra (k : ℕ) : S :=
  layer k - head k + X * (ladder (2*(k+1))-1)
def val : ℕ → ℕ → ℚ
  | 0, _ => 24
  | k+1, n => J k n
def row (k : ℕ) : S := mk (val k)
def full : T := mk row

theorem two_indices (k n : ℕ) :
    coeff ℚ n (coeff S k full) = val k n := by
  rw [full,coeff_mk,row,coeff_mk]

theorem initial_diff (n : ℕ) : 4 * diff 0 n = 24 := by
  have e (i : ℕ) : shell 0 i = 6*(heights i 2 - heights i 1) := by
    norm_num [shell,Finset.sum_range_succ,B,F,Nat.choose]
    ring
  have h := lower2 n 0
  have u : heights (n+2) 0 = 1 := by simp [heights]
  rw [u] at h
  rw [diff,e,e,e]
  linarith only [h,linear n]

theorem putBack (f : ℕ → ℚ) :
    X * mk (fun n => f (n+1)) = mk f - C ℚ (f 0) := by
  apply PowerSeries.ext
  intro n
  cases n with
  | zero =>
    rw [coeff_zero_eq_constantCoeff_apply (X*_),map_mul,constantCoeff_X,zero_mul,
        map_sub,coeff_mk,coeff_zero_C,sub_self]
  | succ n => rw [coeff_succ_X_mul,map_sub,coeff_mk,coeff_mk,coeff_succ_C,sub_zero]

theorem shift1 (k : ℕ) : X * mk (fun n => shell k (n+1)) = layer k := by
  rw [putBack (shell k),nzero,map_zero,sub_zero,layer]

theorem shift2 (k : ℕ) : X^2 * mk (fun n => shell k (n+2)) = layer k - head k := by
  rw [pow_two,mul_assoc,putBack (fun n => shell k (n+1)),mul_sub,shift1,head]

theorem shiftAxis (k : ℕ) : X^2 * mk (fun n => heights (n+1) k) =
    X * (ladder k - 1) := by
  rw [pow_two,mul_assoc,putBack (fun n => heights n k),ladder]
  simp [heights]

theorem second_diff (k : ℕ) : X^2 * mk (diff k) = edge k := by
  have t : mk (diff k) = mk (fun n => shell k (n+2)) -
      C ℚ 2 * mk (fun n => shell k (n+1)) + layer k := by
    apply PowerSeries.ext
    intro n
    rw [map_add,map_sub,coeff_C_mul,layer,coeff_mk,coeff_mk,coeff_mk,coeff_mk,diff]
  rw [t,mul_add,mul_sub,shift2,show X^2 * (C ℚ 2 * mk (fun n => shell k (n+1))) =
        C ℚ 2 * X * (X * mk (fun n => shell k (n+1))) by ring,
      shift1,edge]
  norm_num
  ring

theorem row_zero : X^2 * row 0 = 4 * edge 0 := by
  have t : row 0 = C ℚ 4 * mk (diff 0) := by
    apply PowerSeries.ext
    intro n
    rw [row,coeff_mk,val,coeff_C_mul,coeff_mk,initial_diff]
  rw [t,mul_left_comm,second_diff]
  norm_num

theorem row_step (k : ℕ) : X^2 * row (k+1) = 4 * edge (k+1) + 8 * extra k := by
  have t : row (k+1) = C ℚ 4 * mk (diff (k+1)) +
      C ℚ 8 * (mk (fun n => shell k (n+2)) +
        mk (fun n => heights (n+1) (2*(k+1)))) := by
    apply PowerSeries.ext
    intro n
    simp only [row,map_add,coeff_C_mul,coeff_mk,val,recurrence,diff]
    ring
  rw [t,mul_add,mul_left_comm,second_diff,
      mul_left_comm (X^2) (C ℚ 8),mul_add,shift2,shiftAxis,extra]
  norm_num


def firstGen : T := X * mk (fun r => C ℚ (shell r 1))
def axes : T := X * mk (fun r => ladder (2*(r+1))-1)
def edges : T := X * mk edge
def extras : T := X * mk extra
def Y : T := C S X

theorem none (f : T) : coeff S 0 (X*f) = 0 := by
  rw [coeff_zero_eq_constantCoeff_apply,map_mul,constantCoeff_X,zero_mul]

theorem assemble :
    X * (C S (X^2) * full) = C S 4 * edges + X * (C S 8 * extras) := by
  apply PowerSeries.ext
  intro k
  cases k with
  | zero => rw [none,map_add,coeff_C_mul,edges,none,none,mul_zero,zero_add]
  | succ k =>
    rw [coeff_succ_X_mul,coeff_C_mul,full,coeff_mk,map_add,coeff_C_mul,edges,
        coeff_succ_X_mul,coeff_mk,coeff_succ_X_mul,coeff_C_mul]
    cases k with
    | zero => rw [row_zero,extras,none,mul_zero,add_zero]
    | succ k => rw [row_step,extras,coeff_succ_X_mul,coeff_mk]

theorem edge_series : edges = C S ((1-X)^2) * H - Y * firstGen := by
  apply PowerSeries.ext
  intro k
  cases k with
  | zero => rw [edges,none,map_sub,coeff_C_mul,Y,coeff_C_mul,H,firstGen,
        none,none,mul_zero,mul_zero,sub_zero]
  | succ k =>
    simp only [edges,edge,head,H,Y,firstGen,map_sub,coeff_C_mul,coeff_succ_X_mul,coeff_mk]

theorem extra_series : extras = H - Y * firstGen + Y * axes := by
  apply PowerSeries.ext
  intro k
  cases k with
  | zero =>
    simp only [extras,H,Y,firstGen,axes,map_sub,map_add,coeff_C_mul,none,
       mul_zero,sub_zero,zero_add]
  | succ k =>
    simp only [extras,extra,head,H,Y,firstGen,axes,map_sub,map_add,coeff_C_mul,
       coeff_succ_X_mul,coeff_mk]

theorem first_series : firstGen = 4 * (L 2 - P 1) - 2 * (L 1 - 1) := by
  have e4 : (4:T) = C S 4 := by norm_num
  have e2 : (2:T) = C S 2 := by norm_num
  rw [e4,e2]
  apply PowerSeries.ext
  intro k
  cases k with
  | zero =>
    simp only [firstGen,none,map_sub,coeff_C_mul,L,P,coeff_mk,base,coeff_zero_one]
    norm_num
  | succ k =>
    simp only [firstGen,first,coeff_succ_X_mul,map_sub,coeff_C_mul,L,P,coeff_mk,
       coeff_one,if_neg (Nat.succ_ne_zero k),one_pow,mul_one]
    rw [pow_mul (2:S)]
    norm_num

theorem axes_series : axes = C S U * (L U - 1) - (L 1 - 1) := by
  apply PowerSeries.ext
  intro k
  cases k with
  | zero =>
    simp only [axes,none,map_sub,coeff_C_mul,L,coeff_mk,coeff_zero_one]
    norm_num
  | succ k =>
    simp only [axes,coeff_succ_X_mul,coeff_mk,ladder_pow,map_sub,coeff_C_mul,L,
       coeff_one,if_neg (Nat.succ_ne_zero k),one_pow,sub_zero]
    rw [pow_succ']
    simp


/-- Cleared form. x and y are non-units. The coefficient shift on the
left makes the formula determine every coefficient including n=0. -/
theorem joint :
    X * (Y^2 * full) =
      4 * ((1-Y)^2+2*X) * H - 4 * Y * (1+2*X) * firstGen +
      8*X*Y*axes := by
  have h := assemble
  rw [edge_series,extra_series] at h
  simp only [map_pow,map_ofNat,map_sub,map_one] at h
  unfold Y at *
  rw [h]
  ring

theorem closed :
    X * (Y^2 * full) =
      4 * ((1-Y)^2+2*X) *
        (4*C S U*(P U*(1-C S U*(1-root))-1) - 2*(C S U-1)*(L U-1)) -
      4 * Y * (1+2*X) * (4 * (L 2 - P 1) - 2 * (L 1 - 1)) +
      8 * X * Y * (C S U * (L U - 1) - (L 1 - 1)) := by
  rw [joint,ShellGF188.closed,first_series,axes_series]

theorem recover (k n : ℕ) :
    coeff ℚ (n+2) (coeff S (k+1) (X * (Y^2 * full))) = val k n := by
  rw [coeff_succ_X_mul,Y,← map_pow,coeff_C_mul,pow_two,mul_assoc,
        coeff_succ_X_mul,coeff_succ_X_mul,two_indices]

#print axioms initial_diff
#print axioms row_zero
#print axioms row_step
#print axioms assemble
#print axioms first_series
#print axioms axes_series
#print axioms joint
#print axioms closed
#print axioms recover

end
end Joint188
