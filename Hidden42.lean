import Collective39
namespace Hidden42

theorem inverse_vertical (q a b : ℝ) :
    (a+q*b)-q*(q*a+b)=(1-q^2)*a ∧
    (q*a+b)-q*(a+q*b)=(1-q^2)*b := by constructor <;> ring

theorem vertical_sweep {X : Type*} (q : ℝ) (flip : X → X) (twice : ∀ x, flip (flip x)=x)
    (f : X → ℝ) (x : X) :
    (f x+q*f (flip x))-q*(f (flip x)+q*f (flip (flip x)))=(1-q^2)*f x := by
  rw [twice]; ring
theorem pow_gap (q : ℝ) (hq : 0<q) (h1 : q<1) (i j : Nat) (h : i≠j) :
    q^i ≠ q^j := by
  rcases lt_or_gt_of_ne h with h|h
  · exact ne_of_gt (pow_lt_pow_right_of_lt_one hq h1 h)
  · exact ne_of_lt (pow_lt_pow_right_of_lt_one hq h1 h)

-- The known local values are the marginal a+b and the deconvolved weighted one.
theorem recover (a b u v : ℝ) (h : u≠v) :
    ((u*a+v*b)-v*(a+b))/(u-v)=a ∧ (u*(a+b)-(u*a+v*b))/(u-v)=b := by
  constructor <;> apply (div_eq_iff (sub_ne_zero.mpr h)).2 <;> ring

theorem odd_degree (d k : Nat) (hd : d%2=1) (hk : k≤d) : k≠d-k := by omega

-- Opposite-pair coordinates of the four-neighbour zero-field shell in order
-- 12,13,14,23,24,34. A transform at a singleton reads its incident sum.
theorem incident (q s tot : ℝ) (h0 : q^2*tot=0) (hi : q*s+q^3*(tot-s)=0)
    (hq : 0<q) (h1 : q<1) : s=0 := by
  have ht : tot=0 := (mul_eq_zero.mp h0).resolve_left (by positivity)
  rw [ht] at hi
  have hh : q*(1-q^2)*s=0 := by nlinarith [hi]
  rcases mul_eq_zero.mp hh with z|z
  · have hq2 : q^2<1 := by nlinarith [mul_pos (sub_pos.mpr h1) (show 0<1+q by linarith)]
    have hh' : 0<q*(1-q^2) := mul_pos hq (by linarith)
    linarith
  · exact z

theorem shell (a b c d e f : ℝ) :
    (a+b+c=0 ∧ a+d+e=0 ∧ b+d+f=0 ∧ c+e+f=0) ↔
    (f=a ∧ e=b ∧ d=c ∧ c= -a-b) := by
  constructor
  · rintro ⟨w,x,y,z⟩
    exact ⟨by linarith,by linarith,by linarith,by linarith⟩
  · rintro ⟨rfl,rfl,rfl,rfl⟩
    exact ⟨by ring,by ring,by ring,by ring⟩

-- Zero-extended shell kernel, checked for all 16 targets and both basis vectors
-- coefficient by coefficient as polynomials in q, from the actual Hamming kernel.
def shells : List Nat := [3,5,9,6,10,12]
def xvec : List Int := [1,0,-1,-1,0,1]
def yvec : List Int := [0,1,-1,-1,1,0]
def shellTest (g : List Int) := (List.range 16).all fun i => (List.range 5).all fun k =>
  let data := shells.zip g
  let v := (data.map fun (s,c) => if Collective39.pop (s ^^^ i)==k then c else 0).sum
  let here := (data.map fun (s,c) => if i==s then c else 0).sum
  v == here*([1,0,-2,0,1] : List Int)[k]!
theorem shell_eigen : (shellTest xvec && shellTest yvec)=true := by native_decide

-- Companion elimination works for noncommuting block operators.
theorem companion {A : Type*} [Ring A] (p q r s inv x y : A) (hi : inv*q=1) :
    p*(p*x+q*y)+q*(r*x+s*y) =
    (p+q*s*inv)*(p*x+q*y)+(q*r-q*s*inv*p)*x := by
  have hall : q*s*inv*q=q*s := by rw [mul_assoc (q*s),hi,mul_one]
  simp only [add_mul, mul_add, sub_mul, ← mul_assoc, hall]
  abel
end Hidden42

