import Joint36Height
namespace Mirror37
open Joint36Mirror
open scoped BigOperators

def weight (q : ℝ) (a b : Bool) := if a=b then 1 else q
def char (m a : Bool) : ℝ := if m then sgn a else 1
def U (q : ℝ) (m z t : Bool) :=
  if t=z then (if m then 1-q^2 else 1+q^2) else (if m then 0 else 2*q)
-- The orientation Fourier block of the two actual vertical bonds.
theorem vertical (q : ℝ) (m z t a : Bool) :
    weight q a false*weight q (xor a t) (xor false z)*char m false+
    weight q a true*weight q (xor a t) (xor true z)*char m true=U q m z t*char m a := by
  cases m <;> cases z <;> cases t <;> cases a <;> norm_num [weight,char,U,sgn] <;> ring
noncomputable def same (q : ℝ) := (1+q^2)/2
noncomputable def toggle (q : ℝ) := (1-q^2)/2
-- The two mirror images of a horizontal edge.
theorem two_horizontal (q : ℝ) (a b z t : Bool) :
    weight q a b*weight q (xor a z) (xor b t) =
      if z=t then same q+toggle q*(sgn a*sgn b) else q := by
  cases a <;> cases b <;> cases z <;> cases t <;> norm_num [weight,same,toggle,sgn] <;> ring
theorem coefficients (q : ℝ) (hp : 0<q) (ho : q<1) :
    0<same q ∧ 0<toggle q ∧ (∀ m z t, 0≤U q m z t) := by
  have h : 0<1-q^2 := by nlinarith [mul_pos (sub_pos.mpr ho) (by linarith : 0<1+q)]
  constructor
  · unfold same; positivity
  constructor
  · unfold toggle; positivity
  · intro m z t
    cases m <;> cases z <;> cases t <;> simp [U,abs_of_pos hp] <;> first | positivity | linarith
theorem fourier_toggle (a b m n : Bool) : (sgn a*sgn b)*(char m a*char n b)=
    char (!m) a*char (!n) b := by
  cases a <;> cases b <;> cases m <;> cases n <;> norm_num [sgn,char]
-- A nonnegative occupation basis plus Schur complement.
-- Test a left-positive Perron vector against a (possibly zero-extended) sub-eigenvector.
theorem collatz_dot {ι : Type*} [Fintype ι] (A : ι → ι → ℝ) (l v : ι → ℝ) (r b : ℝ)
    (left : ∀ j, ∑ i, l i*A i j=r*l j) (nonneg : ∀ i,0≤l i)
    (pos : 0<∑ i,l i*v i) (test : ∀ i,b*v i≤∑ j,A i j*v j) : b≤r := by
  have h : b*(∑ i,l i*v i)≤r*(∑ i,l i*v i) := calc
    b*(∑ i,l i*v i)=∑ i,l i*(b*v i) := by rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring
    _ ≤ ∑ i,l i*(∑ j,A i j*v j) := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (test i) (nonneg i)
    _ = ∑ j,(∑ i,l i*A i j)*v j := by
      simp_rw [Finset.mul_sum,Finset.sum_mul,mul_assoc]
      rw [Finset.sum_comm]
    _ = r*(∑ i,l i*v i) := by simp_rw [left,mul_assoc]; rw [Finset.mul_sum]
  exact le_of_mul_le_mul_right h pos

-- Any nonnegative correction from excursions into the discarded coordinates adds.
theorem return_two {R : Type} [LinearOrderedRing R] (a s b : R) (hs : 0<s) (hb : 0<b) :
    a*a < a*a+s*b := lt_add_of_pos_right _ (mul_pos hs hb)

-- Physical moves of labels; a hole can have either mirror parity.
inductive Token where | hole | red | blue deriving Inhabited,DecidableEq,BEq
open Token
abbrev Square := Token × Token × Token × Token
-- 0,1 top row; 2,3 bottom row. An edge may exchange a mark with a hole.
inductive Move : Square → Square → Prop
 | downL (a b d : Token) : Move (a,b,hole,d) (hole,b,a,d)
 | leftT (b c d : Token) : Move (hole,b,c,d) (b,hole,c,d)
 | rightB (a b c : Token) : Move (a,b,c,hole) (a,b,hole,c)
 | upR (a c d : Token) : Move (a,hole,c,d) (a,d,c,hole)
theorem exchange (a b : Token) :
    ∃ s t u, Move (a,b,hole,hole) s ∧ Move s t ∧ Move t u ∧ Move u (b,a,hole,hole) :=
  ⟨_,_,_,Move.downL _ _ _,Move.leftT _ _ _,Move.rightB _ _ _,Move.upR _ _ _⟩
end Mirror37

