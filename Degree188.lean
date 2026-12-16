import March188

/-! A rational function criterion for formal temperature series.
It refers to the outer part of the fourth band, not the Gibbs function. -/
namespace Degree188
open PowerSeries ShellGF188 Scale188 March188
noncomputable section

abbrev Poly := Polynomial ℚ
def castP : Poly →+* S := Polynomial.coeToPowerSeries.ringHom

/-- Admits a quotient of polynomials, allowing common powers of x. -/
def Rational (f : S) : Prop := ∃ p q : Poly, q ≠ 0 ∧ f * castP q = castP p

theorem inj : Function.Injective castP := Polynomial.coe_injective ℚ
theorem cast_ne {q : Poly} (h : q≠0) : castP q ≠ 0 := by
  rw [← map_zero castP]
  exact fun v => h (inj v)

theorem polynomial (p : Poly) : Rational (castP p) := by
  exact ⟨p,1,one_ne_zero,by rw [map_one,mul_one]⟩

theorem rx : Rational X := by
  have e : castP Polynomial.X = X := Polynomial.coe_X
  exact e ▸ polynomial Polynomial.X

theorem rn (n : ℕ) : Rational (n:S) := by
  rw [← map_natCast castP]
  exact polynomial _

theorem r0 : Rational 0 := by simpa using rn 0
theorem r1 : Rational 1 := by simpa using rn 1
theorem r2 : Rational 2 := by simpa using rn 2
theorem r3 : Rational 3 := by simpa using rn 3
theorem r4 : Rational 4 := by simpa using rn 4
theorem r8 : Rational 8 := by simpa using rn 8

section
variable {f g : S}

theorem Rational.add (a : Rational f) (b : Rational g) : Rational (f+g) := by
  obtain ⟨p,q,h,u⟩ := a
  obtain ⟨r,s,j,v⟩ := b
  refine ⟨p*s+r*q,q*s,mul_ne_zero h j,?_⟩
  rw [map_mul,map_add,map_mul,map_mul,← u,← v]
  ring

theorem Rational.sub (a : Rational f) (b : Rational g) : Rational (f-g) := by
  obtain ⟨p,q,h,u⟩ := a
  obtain ⟨r,s,j,v⟩ := b
  refine ⟨p*s-r*q,q*s,mul_ne_zero h j,?_⟩
  rw [map_mul,map_sub,map_mul,map_mul,← u,← v]
  ring

theorem Rational.mul (a : Rational f) (b : Rational g) : Rational (f*g) := by
  obtain ⟨p,q,h,u⟩ := a
  obtain ⟨r,s,j,v⟩ := b
  refine ⟨p*r,q*s,mul_ne_zero h j,?_⟩
  rw [map_mul,map_mul,← u,← v]
  ring

theorem Rational.solve (a : Rational f) (nz : f ≠ 0) (b : Rational (f*g)) :
    Rational g := by
  obtain ⟨p,q,h,u⟩ := a
  obtain ⟨r,s,j,v⟩ := b
  have t : p ≠ 0 := by
    intro e
    rw [e,map_zero] at u
    exact mul_ne_zero nz (cast_ne h) u
  refine ⟨r*q,p*s,mul_ne_zero t j,?_⟩
  rw [map_mul,map_mul,← u,← v]
  ring

end

def disc : Poly := 1 - Polynomial.C 4 * Polynomial.X

theorem degree : disc.natDegree=1 := by
  have h := Polynomial.natDegree_C_mul_X (4:ℚ) (by norm_num)
  rw [disc,Polynomial.natDegree_sub_eq_right_of_natDegree_lt,h]
  rw [h,Polynomial.natDegree_one]
  decide

theorem irrational : ¬ Rational b := by
  rintro ⟨p,q,h,u⟩
  have e : castP disc = 1-4*X := by
    rw [disc,map_sub,map_one,map_mul]
    change 1-(↑(Polynomial.C (4:ℚ)):S)*(↑(Polynomial.X:Poly):S)=_
    rw [Polynomial.coe_C,Polynomial.coe_X,map_ofNat]
  have t : disc*p^2=q^2 := by
    apply inj
    rw [map_mul,map_pow,e,← u,mul_pow,← mul_assoc,base_sq,one_mul,map_pow]
  have nd : disc ≠ 0 := by
    intro z
    have w := degree
    rw [z,Polynomial.natDegree_zero] at w
    omega
  have np : p^2 ≠ 0 := by
    intro z
    rw [z,mul_zero] at t
    exact pow_ne_zero 2 h t.symm
  have d := congrArg Polynomial.natDegree t
  rw [Polynomial.natDegree_mul nd np,degree,Polynomial.natDegree_pow,
      Polynomial.natDegree_pow] at d
  omega


def r (n : ℕ) := a * l n
theorem r_start : r 0 = 1 := by rw [r,start.1,Scale188.base_root.2]
theorem r_second : (1-4*X)*r 1 = 1 := by
  rw [r,mul_left_comm,start.2,← r,r_start]
theorem r_step (n : ℕ) :
    (1-4*X)*((n:S)+2)*r (n+2) = (2*(n:S)+3)*r (n+1)-((n:S)+1)*r n := by
  unfold r
  linear_combination a * legendre n

theorem r_b (n : ℕ) : r n * b = l n := by
  rw [r,mul_right_comm,Scale188.base_root.2,one_mul]

theorem nz4 : (1-4*X:S)≠0 := by
  intro h
  have v := base_sq
  rw [h,zero_mul] at v
  exact zero_ne_one v

theorem nz1 : (1-X:S)≠0 := by
  intro h
  have v := base_ladder
  rw [h,zero_mul] at v
  exact zero_ne_one v

theorem r_rat (n : ℕ) : Rational (r n) := by
  have u := r1.sub (r4.mul rx)
  induction n using Nat.twoStepInduction with
  | H1 => rw [r_start]; exact r1
  | H2 => apply u.solve nz4; rw [r_second]; exact r1
  | H3 n a b =>
    have t : (n:S)+2 ≠ 0 := by
      intro z
      have q := congrArg (constantCoeff ℚ) z
      rw [map_add,map_natCast,map_ofNat,map_zero] at q
      exact (by positivity : (n:ℚ)+2 ≠ 0) q
    apply (u.mul ((rn n).add r2)).solve (mul_ne_zero nz4 t)
    rw [r_step]
    exact (((r2.mul (rn n)).add r3).mul b).sub (((rn n).add r1).mul a)

theorem g_rat (n : ℕ) : Rational (g n) := by
  have u := r1.sub rx
  induction n using Nat.twoStepInduction with
  | H1 => apply u.solve nz1; rw [geom_start.1]; exact rx
  | H2 =>
    apply u.solve nz1
    rw [geom_start.2]
    apply r2.mul
    apply u.solve nz1
    rw [geom_start.1]
    exact rx
  | H3 n a b =>
    apply u.solve nz1
    rw [geom_step]
    exact (r2.mul b).sub a

theorem p_rat (n : ℕ) : Rational (p n) := by
  induction n with
  | zero => rw [tails_start]; exact g_rat 0
  | succ n e => rw [tails_step]; exact e.add (g_rat _)


/-- Split h into its rational and inverse-square-root coordinates. -/
def v : ℕ → S
  | 0 => 0
  | n+1 => v n - 4*r n
def u (n : ℕ) := h n - v n * b

theorem v_rat (n : ℕ) : Rational (v n) := by
  induction n with
  | zero => exact r0
  | succ n e => exact e.sub (r4.mul (r_rat n))

theorem u_step (n : ℕ) : u (n+1)=u n+4*r (n+1)-2*g n := by
  rw [u,u,shell_step,show v (n+1)=v n-4*r n from rfl,
      ← r,← r_b n]
  ring

theorem u_rat (n : ℕ) : Rational (u n) := by
  induction n with
  | zero => rw [u,shell_start,show v 0=0 from rfl,zero_mul,sub_zero]; exact r0
  | succ n e =>
    rw [u_step]
    exact (e.add (r4.mul (r_rat _))).sub (r2.mul (g_rat _))

def simple (n : ℕ) : S :=
  4*(u (n+2)-2*u (n+1)+u n) + 8*X*(u (n+2)+p (n+1))
def radical (n : ℕ) : S :=
  4*(v (n+2)-2*v (n+1)+v n) + 8*X*v (n+2)

theorem split (n : ℕ) :
    X * answer n = simple n + radical n * b := by
  rw [output]
  unfold simple radical u
  ring

theorem both (n : ℕ) : Rational (simple n) ∧ Rational (radical n) := by
  constructor
  · exact (r4.mul (((u_rat _).sub (r2.mul (u_rat _))).add (u_rat _))).add
      ((r8.mul rx).mul ((u_rat _).add (p_rat _)))
  · exact (r4.mul (((v_rat _).sub (r2.mul (v_rat _))).add (v_rat _))).add
      ((r8.mul rx).mul (v_rat _))

theorem quadratic (n : ℕ) :
    (1-4*X)*(X*answer n-simple n)^2=radical n^2 := by
  rw [split,add_sub_cancel_left,mul_pow,mul_left_comm,base_sq,mul_one]


open Shell188

theorem l_read (k n : ℕ) :
    coeff ℚ k (l n) = B k * heights n (2*k) := by
  rw [l,spinD,coeff_swap,spin,coeff_C_mul,P,coeff_mk,mul_left_comm,coeff_C_mul,
      ← pow_succ',← ladder_pow,ladder,coeff_mk]

theorem a0 : coeff ℚ 0 a = 1 := by
  rw [coeff_zero_eq_constantCoeff_apply,a,map_mul,map_sub,map_mul,constantCoeff_X,
    map_one,mul_zero,sub_zero,one_mul,← coeff_zero_eq_constantCoeff_apply,b,coeff_mk,base]

theorem l0 (n : ℕ) : coeff ℚ 0 (l n)=1 := by
  rw [l_read,base]
  simp [heights]

theorem r0_coeff (n : ℕ) : coeff ℚ 0 (r n)=1 := by
  rw [r,Scale188.productQ,Finset.sum_range_one,a0,Nat.sub_zero,l0,one_mul]

theorem first_difference (n : ℕ) :
    coeff ℚ 1 (r (n+1) - r n) = 2*((n:ℚ)+2) := by
  have B1 : B 1=2 := by norm_num [B,Nat.choose]
  have t := Cross188.lower n 1
  have e : heights (n+1) 1 = (n:ℚ)+2 := by
    rw [heights,Nat.choose_one_right]
    push_cast
    ring
  rw [e] at t
  have z (i : ℕ) : heights i 0 = 1 := by simp [heights]
  rw [map_sub,r,r,Scale188.productQ,Scale188.productQ]
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,Nat.sub_zero,
     Nat.sub_self,a0,l0,one_mul,mul_one,l_read,B1,base,z,Nat.mul_zero]
  linear_combination 2*t

theorem v_const (n : ℕ) : coeff ℚ 0 (v n) = -4*(n:ℚ) := by
  induction n with
  | zero => simp [v]
  | succ n ih =>
    rw [show v (n+1) = v n-4*r n from rfl,map_sub,ih,
        show (4:S)=C ℚ 4 by norm_num,coeff_C_mul,r0_coeff,Nat.cast_succ]
    ring

theorem radical_eq (n : ℕ) :
    radical n = -16*(r (n+1)-r n)+8*X*v (n+2) := by
  rw [radical,show v (n+2) = v (n+1)-4*r (n+1) from rfl,
       show v (n+1) = v n-4*r n from rfl]
  ring

theorem radical_first (n : ℕ) :
    coeff ℚ 1 (radical n) = -64*((n:ℚ)+2) := by
  rw [radical_eq,mul_assoc (8:S),show (-16:S)=C ℚ (-16) by norm_num,
     show (8:S)=C ℚ 8 by norm_num,map_add,coeff_C_mul,coeff_C_mul,
     first_difference,coeff_succ_X_mul,v_const]
  push_cast
  ring

theorem radical_ne (n : ℕ) : radical n ≠ 0 := by
  intro t
  have q := radical_first n
  rw [t,map_zero] at q
  exact mul_ne_zero (by norm_num) (by positivity) q.symm

theorem not_rational (n : ℕ) : ¬ Rational (answer n) := by
  intro r
  apply irrational
  apply (both n).2.solve (radical_ne n)
  have t := (rx.mul r).sub (both n).1
  rwa [split,add_sub_cancel_left] at t

#print axioms degree
#print axioms irrational
#print axioms r_rat
#print axioms g_rat
#print axioms u_rat
#print axioms v_rat
#print axioms split
#print axioms both
#print axioms quadratic
#print axioms first_difference
#print axioms radical_first
#print axioms radical_ne
#print axioms not_rational

end
end Degree188
