import Scale188

/-! A bounded list of temperature series propagated directly in n.
Here X in S is the temperature variable x, and X in T is distance y. -/
namespace March188
open PowerSeries Shell188 ShellGF188 Joint188 Scale188
noncomputable section

def l (n : ℕ) := coeff S n spinD
def g (n : ℕ) := coeff S n geomD
def p (n : ℕ) := coeff S n tailsD
def h (n : ℕ) := coeff S n shellD
def answer (n : ℕ) := coeff S n (swap full)

theorem eliminate (D d f v : T) (e : D*(f*f) = 1)
    (de : (-(d+d))*(f*f)+D*(v*f+f*v)=0) :
    D*v=d*f := by
  have t : (2:T)*(D*v-d*f)=0 := by
    linear_combination D*f*de - 2*(D*v-d*f)*e
  have half : C S (C ℚ (1/2)) * (2:T) = 1 := by
    rw [show (2:T) = C S (C ℚ 2) by norm_num,← map_mul,← map_mul]
    norm_num
  have z := congrArg (fun r => C S (C ℚ (1/2))*r) t
  dsimp only at z
  rw [← mul_assoc,half,one_mul,mul_zero] at z
  exact sub_eq_zero.mp z

theorem differential (c : S) (f : T)
    (e : ((1-X)*(1-X)-C S c)*(f*f)=1) :
    ((1-X)*(1-X)-C S c)*derivative S f=(1-X)*f := by
  apply eliminate _ _ _ _ e
  have de := congrArg (derivative S) e
  have z : derivative S 1 = 0 := by rw [← map_one (C S),derivative_C]
  simp only [Derivation.leibniz,smul_eq_mul,map_sub,z,derivative_X,derivative_C] at de
  linear_combination de

theorem spinODE :
    (C S (1-4*X)-C S 2*X+X*X)*derivative S spinD=(1-X)*spinD := by
  have e : ((1-X)*(1-X)-C S (4*X))*(spinD*spinD)=1 := by
    rw [← pow_two,← pow_two,map_mul,map_ofNat]
    exact spinD_eq
  have d : C S (1-4*X)-C S 2*X+X*X = (1-X)*(1-X)-C S (4*X) := by
    rw [map_sub,map_one,map_ofNat]
    ring
  rw [d,differential _ _ e]

theorem zero_x (f : T) : coeff S 0 (X*f)=0 := Joint188.none f

theorem weighted (f : T) (n : ℕ) :
    coeff S n (X*derivative S f) = (n:S)*coeff S n f := by
  cases n with
  | zero => rw [zero_x,Nat.cast_zero,zero_mul]
  | succ n => rw [coeff_succ_X_mul,coeff_derivative,Nat.cast_succ,mul_comm]

theorem start : l 0=b ∧ (1-4*X)*l 1=l 0 := by
  refine ⟨spin0,?_⟩
  have E := spinODE
  rw [add_mul,sub_mul,mul_assoc,mul_assoc,sub_mul,one_mul] at E
  have v := congrArg (coeff S 0) E
  rw [map_add,map_sub,coeff_C_mul,coeff_C_mul,map_sub] at v
  simp only [zero_x,coeff_derivative,Nat.cast_zero,
    zero_add,mul_one,mul_zero,sub_zero,add_zero] at v
  exact v

theorem legendre (n : ℕ) :
    (1-4*X)*((n:S)+2)*l (n+2) = (2*(n:S)+3)*l (n+1)-((n:S)+1)*l n := by
  have E := spinODE
  rw [add_mul,sub_mul,mul_assoc,mul_assoc,sub_mul,one_mul] at E
  have v := congrArg (coeff S (n+1)) E
  rw [map_add,map_sub,coeff_C_mul,coeff_C_mul,map_sub] at v
  simp only [coeff_succ_X_mul,coeff_derivative,
     weighted,Nat.cast_succ] at v
  unfold l
  linear_combination v


theorem geomODE :
    C S (1-X)*geomD-C S 2*(X*geomD)+X*(X*geomD)=C S X := by
  have u : C S (1-X)-C S 2*X+X*X=(1-X)^2-Y := by
    rw [map_sub,map_one,map_ofNat,Y]
    ring
  rw [← mul_assoc,← mul_assoc X,← sub_mul,← add_mul,u,geomD_eq,Y]

theorem geom_start : (1-X)*g 0 = X ∧ (1-X)*g 1 = 2*g 0 := by
  have r := congrArg (coeff S 0) geomODE
  have s := congrArg (coeff S 1) geomODE
  rw [map_add,map_sub,coeff_C_mul,coeff_C_mul,zero_x,zero_x,coeff_zero_C,mul_zero,
    sub_zero,add_zero] at r
  rw [map_add,map_sub,coeff_C_mul,coeff_C_mul,coeff_succ_X_mul,coeff_succ_X_mul,
      zero_x,coeff_succ_C,add_zero] at s
  exact ⟨r,sub_eq_zero.mp s⟩

theorem geom_step (n : ℕ) : (1-X)*g (n+2) = 2*g (n+1) - g n := by
  have u := congrArg (coeff S (n+2)) geomODE
  rw [map_add,map_sub,coeff_C_mul,coeff_C_mul,coeff_succ_X_mul,
    coeff_succ_X_mul,coeff_succ_X_mul,coeff_succ_C] at u
  unfold g
  linear_combination u

theorem tails_start : p 0=g 0 := by
  have e := tailD_eq
  rw [sub_mul,one_mul] at e
  have u := congrArg (coeff S 0) e
  rw [map_sub,zero_x,sub_zero] at u
  exact u

theorem tails_step (n : ℕ) : p (n+1) = p n + g (n+1) := by
  have e := tailD_eq
  rw [sub_mul,one_mul] at e
  have u := congrArg (coeff S (n+1)) e
  rw [map_sub,coeff_succ_X_mul] at u
  unfold p g
  linear_combination u

theorem h_read (k n : ℕ) : coeff ℚ (k+1) (h n)=shell k n := by
  rw [h,shellD,coeff_swap,ShellGF188.two_indices]

theorem h_const (n : ℕ) : coeff ℚ 0 (h n)=0 := by
  rw [h,shellD,coeff_swap,H,zero_x,map_zero]

theorem shell_start : h 0=0 := by
  apply PowerSeries.ext
  intro k
  cases k with
  | zero => rw [h_const,map_zero]
  | succ k => rw [h_read,nzero,map_zero]

theorem shell_step (n : ℕ) :
    h (n+1)=h n+4*(a*l (n+1)-l n)-2*g n := by
  have e := shellD_eq
  rw [sub_mul,one_mul,sub_mul,show (4:T)=C S 4 by norm_num,
    show (2:T)=C S 2 by norm_num,mul_assoc (C S 2)] at e
  have u := congrArg (coeff S (n+1)) e
  rw [map_sub,coeff_succ_X_mul,map_sub,coeff_C_mul,coeff_C_mul,coeff_succ_X_mul,
     map_sub,map_sub,coeff_C_mul,coeff_succ_X_mul,coeff_one,if_neg (by omega)] at u
  unfold h l g
  linear_combination u


theorem p_const (n : ℕ) : coeff ℚ 0 (p n) = 0 := by
  rw [p,tailsD,coeff_swap,tails,geom,coeff_C_mul,map_sub,L,coeff_mk,
      Nat.mul_zero,pow_zero,coeff_zero_one,sub_self,mul_zero,map_zero]

theorem p_read (k n : ℕ) :
    coeff ℚ (k+1) (p n) = heights n (2*(k+1)) := by
  rw [p,tailsD,coeff_swap,tails,geom,coeff_C_mul,map_sub,L,coeff_mk,
    coeff_one,if_neg (Nat.succ_ne_zero k),sub_zero,← pow_succ',← ladder_pow,ladder,
    coeff_mk]

theorem output_read (k n : ℕ) : coeff ℚ k (answer n) = val k n := by
  rw [answer,coeff_swap,Joint188.two_indices]

/-- No division by x, which is not a unit in ℚ[[x]]. -/
theorem output (n : ℕ) :
    X * answer n = 4*(h (n+2)-2*h (n+1)+h n)+8*X*(h (n+2)+p (n+1)) := by
  have e2 : (2:S) = C ℚ 2 := by norm_num
  have e4 : (4:S) = C ℚ 4 := by norm_num
  have e8 : (8:S) = C ℚ 8 := by norm_num
  rw [mul_assoc (8:S),e4,e2,e8]
  apply PowerSeries.ext
  intro k
  cases k with
  | zero =>
    have z (f : S) : coeff ℚ 0 (X*f)=0 := by
      rw [coeff_zero_eq_constantCoeff_apply,map_mul,constantCoeff_X,zero_mul]
    simp only [map_add,map_sub,coeff_C_mul,z,h_const,mul_zero,sub_zero,zero_add]
  | succ k =>
    rw [coeff_succ_X_mul,output_read,map_add,coeff_C_mul,map_add,map_sub,h_read,
        coeff_C_mul,h_read,h_read,coeff_C_mul,coeff_succ_X_mul,map_add]
    cases k with
    | zero =>
      rw [h_const,p_const,zero_add,mul_zero,add_zero,val]
      exact (initial_diff n).symm
    | succ k =>
      rw [h_read,p_read,show val (k+1) n=Cross188.J k n by rfl,Cross188.recurrence]
      ring

theorem unique_read (u v : S) (e : X*u=X*v) : u=v := by
  apply PowerSeries.ext
  intro n
  have r := congrArg (coeff ℚ (n+1)) e
  rwa [coeff_succ_X_mul,coeff_succ_X_mul] at r

#print axioms spinODE
#print axioms start
#print axioms legendre
#print axioms geom_start
#print axioms geom_step
#print axioms tails_start
#print axioms tails_step
#print axioms shell_start
#print axioms shell_step
#print axioms output_read
#print axioms output
#print axioms unique_read

end
end March188
