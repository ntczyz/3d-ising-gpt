import Chord92
import Mathlib.Algebra.CharP.Basic

namespace Gauss92
open BigOperators Finset

theorem character_sum {I : Type*} [Fintype I] [DecidableEq I] (f : I → Bool) :
    (∑ y : I → Bool, ∏ i, (if f i && y i then (-1:ℤ) else 1)) =
      if ∀ i, f i=false then (2:ℤ)^Fintype.card I else 0 := by
  have h := Finset.sum_prod_piFinset (univ : Finset Bool)
    (fun i : I => fun v : Bool => if f i && v then (-1:ℤ) else 1)
  simp only [Fintype.piFinset_univ] at h
  rw [h]
  simp only [Fintype.sum_bool]
  split_ifs with p
  · simp [p]
  · push_neg at p
    obtain ⟨j,hj⟩ := p
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    cases h : f j <;> simp_all

theorem half_cycle {R : Type*} [CommMonoid R] (x y : R) (q : ℕ)
    (inv : x*y=1) (hx : x^(2*q)=1) : x^q=y^q := by
  have h : x^q*y^q=1 := by rw [← mul_pow,inv,one_pow]
  calc
    x^q = x^q*(x^q*y^q) := by rw [h,mul_one]
    _ = x^(2*q)*y^q := by rw [← mul_assoc,← pow_add,two_mul]
    _ = y^q := by rw [hx,one_mul]

-- In the quotient by the binary cubic adjacency, z+z' is fixed by x,y.
-- The two transverse half-cycles agree with their own inverses.
theorem longitudinal_cycle {R : Type*} [CommRing R] [CharP R 2]
    (x xi y yi z zi : R) (m : ℕ) (inv : z*zi=1)
    (cx : x^(2^m)=xi^(2^m)) (cy : y^(2^m)=yi^(2^m))
    (cross : z+zi=(x+xi)+(y+yi)) :
    z^(2*(2^m))=1 := by
  have twice (w : R) : w+w=0 := by
    have h : (2:R)=0 := CharP.cast_eq_zero R 2
    simpa only [two_mul,zero_mul] using congrArg (fun a : R => a*w) h
  have h := congrArg (fun a : R => a^(2^m)) cross
  dsimp only at h
  simp only [add_pow_char_pow,cx,cy,twice,zero_add] at h
  have eq : z^(2^m)=zi^(2^m) := by
    calc
      _ = z^(2^m)+(zi^(2^m)+zi^(2^m)) := by rw [twice,add_zero]
      _ = _ := by rw [← add_assoc,h,zero_add]
  rw [two_mul,pow_add,eq]
  calc
    _ = z^(2^m)*zi^(2^m) := by rw [eq]
    _ = _ := by rw [← mul_pow,inv,one_pow]

-- A column pattern 0011 yields odd neighbor parity.
def bit4 (i : ℕ) : Bool := i%4≥2
theorem stripe (i : ℕ) : bit4 i ≠ bit4 (i+2) := by
  simp only [bit4, ne_eq, decide_eq_decide]
  omega

theorem cancellation {S : Type*} [Fintype S] (flip : S ≃ S)
    (w : S → ℤ) (toggles : ∀ s, w (flip s) = -w s) : ∑ s, w s = 0 := by
  have h := flip.sum_comp w
  simp only [toggles,Finset.sum_neg_distrib] at h
  omega

-- The longitudinal half-translate has a nonconstant z coefficient
-- in the rank-two transverse extension, even when z and z^-1 coincide
-- after taking the half power.
theorem power_coefficient {R : Type*} [CommRing R] [CharP R 2] (z h : R)
    (square : z^2=h*z+1) (m : ℕ) :
    ∃ c : R, z^(2^m)=h^(2^m-1)*z+c := by
  induction m with
  | zero => exact ⟨0,by simp⟩
  | succ m ih =>
    obtain ⟨c,hc⟩ := ih
    let a := h^(2^m-1)
    refine ⟨a^2+c^2, ?_⟩
    have key : (2^m-1)*2+1=2^(m+1)-1 := by
      have hp : 0<2^m := by positivity
      rw [pow_succ]; omega
    rw [pow_succ 2 m,pow_mul,hc]
    change (a*z+c)^2 = h^(2^m*2-1)*z+(a^2+c^2)
    rw [add_pow_char,mul_pow,square]
    have co : a^2*h=h^(2^m*2-1) := by
      dsimp [a]
      rw [← pow_mul,← pow_succ]
      rw [pow_succ] at key
      rw [key]
    rw [mul_add,← mul_assoc,co]
    ring

-- Six widely separated spins are a single image of the same nearest-
-- neighbor parity operator, via Frobenius in the group ring.
theorem octahedron {R : Type*} [CommRing R] [CharP R 2]
    (a b c d e f : R) (j : ℕ) :
    let h := a+b+c+d+e+f
    a^(2^j)+b^(2^j)+c^(2^j)+d^(2^j)+e^(2^j)+f^(2^j) =
      h * h^(2^j-1) := by
  dsimp only
  have hp : 0<(2:ℕ)^j := by positivity
  rw [← pow_succ',Nat.sub_add_cancel (show 1≤2^j by omega)]
  simp only [add_pow_char_pow]

-- When the transverse period exceeds the span, each nonzero remainder
-- coefficient survives pushforward to the finite torus.
theorem unaliased {I J R : Type*} [DecidableEq J] [AddCommMonoid R]
    (s : Finset I) (proj : I → J) (coef : I → R) (i : I) (hi : i∈s)
    (unique : ∀ j∈s, proj j=proj i → j=i) :
    (∑ j ∈ s, if proj j=proj i then coef j else 0)=coef i := by
  rw [Finset.sum_eq_single i]
  · simp
  · intro j hj ne
    exact if_neg (fun eq => ne (unique j hj eq))
  · intro hn
    exact (hn hi).elim

-- The longitudinal companion acts on coordinates in the free basis 1,z.
theorem companion_square {R : Type*} [CommRing R] (h a b : R) :
    let step := fun p : R×R => (p.2,p.1+h*p.2)
    step (step (a,b))=(a+h*b,b+h*(a+h*b)) := by rfl

theorem remainder_detected {R : Type*} [CommRing R] (h a b : R)
    (acts_zero : ∀ u v : R, (a*u+b*v,a*v+b*(u+h*v))=(0,0)) :
    a=0 ∧ b=0 := by
  have e := acts_zero 1 0
  simpa using e

-- Newton correction at a smooth odd-period mode: the residual is squared.
theorem smooth_lift {R : Type*} [CommRing R] [CharP R 2] (h z u : R)
    (unit : h*u=1) :
    let e := z^2+h*z+1
    let w := z+u*e
    w^2+h*w+1=(u*e)^2 := by
  dsimp only
  rw [add_pow_char]
  have two : (2:R)=0 := CharP.cast_eq_zero R 2
  linear_combination (z^2+h*z+1)*unit + (z^2+h*z+1)*two

end Gauss92
