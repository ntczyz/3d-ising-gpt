import SquarePair136

namespace SquareDefect136
open SquarePair136

/-- The complement in the four-site face preserves the type of every pair. -/
theorem physical_response (a b : ℝ) (p : ℕ) (hp : p∈ports) :
    moment a b (Nat.xor 15 p)-moment a b 15*moment a b p =
      (1-b)*liftPair a b p := by
  simp only [ports,List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl
  all_goals simp (config := {decide := true}) [moment,liftPair,near]
  all_goals ring

/-- The two normal coordinates r*x±y preserve the physical inner product. -/
theorem physical_inner (r x y v w : ℝ) (rr : r^2=2) :
    (r*x+y)*(r*v+w)+(r*x-y)*(r*v-w)=4*x*v+2*y*w := by
  linear_combination 2*x*v*rr

theorem physical_mode (r H E x y : ℝ) (rr : r^2=2) :
    r*(H*x+E*y)+(2*E*x+H*y)=(H+r*E)*(r*x+y) ∧
    r*(H*x+E*y)-(2*E*x+H*y)=(H-r*E)*(r*x-y) := by
  constructor
  · linear_combination -E*x*rr
  · linear_combination E*x*rr

theorem mode_weights (a b r : ℝ) (law : 2*a^2=b*(1+b)) (rr : r^2=2) :
    (1-b)*(r*a+b)^2=b*(h b+r*e a b) ∧
    (1-b)*(r*a-b)^2=b*(h b-r*e a b) ∧
    (r*a+b)^2*(r*a-b)^2=b^2 := by
  have product : (r*a+b)*(r*a-b)=b := by
    linear_combination a^2*rr+law
  refine ⟨?_,?_,by rw [←mul_pow,product]⟩ <;>
    unfold h e <;> linear_combination (1-b)*(a^2*rr+law)

/-- The four-source response has equal residues b in the two resolvents. -/
theorem four_response (b s wp wm lp lm X Y : ℝ)
    (pw : (1-b)*wp=b*lp) (mw : (1-b)*wm=b*lm)
    (px : X=1+s*lp*X) (my : Y=1+s*lm*Y) :
    b+s*(1-b)*(wp*X+wm*Y)=b*(X+Y-1) := by
  linear_combination s*X*pw+s*Y*mw-b*px-b*my

/-- The central logarithmic subtraction exactly cancels the cross-mode
entries for independent left and right length resolvents. -/
theorem central_cancellation (b wp wm X Y V W : ℝ) (product : wp*wm=b^2) :
    (b*(X+Y-1))*(b*(V+W-1))-
    (wp^2*(2*X-1)*(2*V-1)+wm^2*(2*Y-1)*(2*W-1)+
      2*wp*wm*(X+Y-1)*(V+W-1))/2 =
    -(wp^2*(2*X-1)*(2*V-1)+wm^2*(2*Y-1)*(2*W-1))/2 := by
  linear_combination -(X+Y-1)*(V+W-1)*product

theorem all_pole_amplitudes (w P : ℝ) :
    -(w^2*(2*P-1)^2)/2= -(w^2)/2+2*w^2*P-2*w^2*P^2 ∧
    -(w^2*(2*P-2)^2)/2= -2*w^2+4*w^2*P-2*w^2*P^2 := by
  exact ⟨by ring,by ring⟩

def mult : ℕ → ℝ
  | 0 => 1
  | _+1 => 2

theorem position_trace (b wp wm lp lm : ℝ) (k l : ℕ)
    (pw : (1-b)*wp=b*lp) (mw : (1-b)*wm=b*lm) :
    2*(1-b)^2*(-(wp^2*(mult k*lp^k)*(mult l*lp^l)+
      wm^2*(mult k*lm^k)*(mult l*lm^l))/2) =
      -b^2*mult k*mult l*(lp^(k+l+2)+lm^(k+l+2)) := by
  have sqp := congrArg (fun x : ℝ => x^2) pw
  have sqm := congrArg (fun x : ℝ => x^2) mw
  simp only [mul_pow] at sqp sqm
  simp only [pow_add]
  linear_combination -(mult k)*(mult l)*lp^k*lp^l*sqp
    - (mult k)*(mult l)*lm^k*lm^l*sqm

#print axioms physical_response
#print axioms mode_weights
#print axioms central_cancellation
#print axioms all_pole_amplitudes
#print axioms position_trace
end SquareDefect136
