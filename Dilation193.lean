import Shift193
/-! Stability under dilation: a monochromatic source, an adjacent translate
and a shift by one lattice spacing. Includes the arithmetic rigidity of
an eight-site perfect matching. -/
namespace Dilation193
open Gauss193 Shift193
open Frobenius193 (F vanish)
variable {U V : Type*} [Fintype U] [Fintype V]
noncomputable section

theorem dot_sum (x y z : Bits U) : dot (x+y) z=dot x z+dot y z := by
  simp [dot,add_mul,Finset.sum_add_distrib]
theorem swap (x y : Bits U) : dot x y=dot y x := by
  simp [dot,mul_comm]

theorem coupled (Q : Bits U → F) (A : Bits U → Bits U)
    (pol : ∀ x y,Q (x+y)=Q x+Q y+dot (A y) x)
    (T : Bits U → Bits U) (iso : ∀ x,Q (T x)=Q x)
    (y : Bits U) : Q (y+T y)=dot (A y) (T y) := by
  rw [add_comm,pol,iso,vanish,zero_add]

-- y is an original solution. The doubled solution is B(D y). On the even
-- sublattice the translated nearest-neighbour operator restricts to I+T.
theorem dilation (A T : Bits U → Bits U) (B S : Bits V → Bits V)
    (D : Bits U → Bits V) (y : Bits U)
    (sq : B (B (D y))=D (A y))
    (layer : ∀ a,dot (D a) (S (B (D y)))=dot a (y+T y))
    (alt : dot (A y) y=0) :
    dot (B (B (D y))) (S (B (D y)))=dot (A y) (T y) := by
  rw [sq,layer,dot_add,alt,zero_add]

theorem rescale (A T : Bits U → Bits U) (B S : Bits V → Bits V)
    (D : Bits U → Bits V) (Q : Bits U → F) (R : Bits V → F)
    (y : Bits U) (sq : B (B (D y))=D (A y))
    (layer : ∀ a,dot (D a) (S (B (D y)))=dot a (y+T y))
    (alt : dot (A y) y=0)
    (pol : ∀ x z,Q (x+z)=Q x+Q z+dot (A z) x)
    (iso : ∀ x,Q (T x)=Q x)
    (pol' : ∀ x z,R (x+z)=R x+R z+dot (B z) x)
    (iso' : ∀ x,R (S x)=R x) :
    R (B (D y)+S (B (D y)))=Q (y+T y) := by
  rw [coupled R B pol' S iso',coupled Q A pol T iso]
  exact dilation A T B S D y sq layer alt

-- The syndrome of at most 8 inputs is too small to be a nonzero
-- constant on a side-2^(d+2) coarse torus.
theorem sparse (d : ℕ) :
    8*6^(d+1)<(2^(d+2))^3 := by
  have z : (6:ℕ)^(d+1)<8^(d+1) :=
    Nat.pow_lt_pow_left (by decide : 6<8) (by omega)
  rw [←pow_mul, Nat.mul_comm (d+2) 3, pow_mul, show (2:ℕ)^3=8 by rfl,
    show d+2=d+1+1 by omega, pow_succ' 8]
  omega

-- A close pair of lifted coordinates is determined when their residues
-- are equal or adjacent.
theorem nearby (a b : ℤ) (bd : -6≤a-b ∧ a-b≤6)
    (eq : a%8=b%8 ∨ a%8=(b+1)%8) : a=b ∨ a=b+1 := by omega

-- After halving, the eight chosen axial bonds may each move the point
-- down by 0 or 1. Axis type fixes its coordinate sum modulo 8.
theorem rigid (walked fromSum toSum period err : ℤ)
    (size : 0≤walked ∧ walked≤8)
    (motion : toSum=fromSum-walked+period*err)
    (div : 8∣period)
    (cong : fromSum%8=toSum%8) : walked=0 ∨ walked=8 := by
  obtain ⟨q,hq⟩ := div
  rw [hq,mul_assoc] at motion
  omega

-- The four classes, each occupied an even number of times.
theorem types (a b c d : ℕ) (sorted : a≤b ∧ b≤c ∧ c≤d)
    (total : a+b+c+d=8) (ev : a%2=0 ∧ b%2=0 ∧ c%2=0 ∧ d%2=0) :
    (a,b,c,d)=(0,0,0,8) ∨ (a,b,c,d)=(0,0,2,6) ∨ (a,b,c,d)=(0,0,4,4) ∨
    (a,b,c,d)=(0,2,2,4) ∨ (a,b,c,d)=(2,2,2,2) := by
  simp only [Prod.mk.injEq]
  by_cases h : a=0
  · by_cases g : b=0
    · have t : c=0 ∨ c=2 ∨ c=4 := by omega
      rcases t with t|t|t
      · left; omega
      · right; left; omega
      · right; right; left; omega
    · right; right; right; left; omega
  · right; right; right; right; omega

#print axioms coupled
#print axioms dilation
#print axioms rescale
#print axioms sparse
#print axioms nearby
#print axioms rigid
#print axioms types
end
end Dilation193
