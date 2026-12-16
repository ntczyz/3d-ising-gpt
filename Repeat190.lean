import Fast190
import Jet190

/-! Twice and thrice accelerated hits at a fixed spin. Neighbours
are held constant. z is the eigenvalue on the centred single spin. -/
namespace Repeat190
open Fast190
noncomputable section

variable {R : Type*} [CommRing R]

theorem factor (a b : R) :
    4 - (3-a*b)*(a+b) = (1-a*b)^2+(3-a*b)*(1-a)*(1-b) := by ring

theorem vanish (q : R) (i : ℕ) : (1-q) ∣ (1-q^i) := by
  induction i with
  | zero => simp
  | succ i ih =>
    obtain ⟨u,e⟩ := ih
    exact ⟨u+q^i,by rw [pow_succ]; linear_combination e⟩

theorem vanishes (q : R) (i j : ℕ) :
    (1-q)^2 ∣ (4-(3-q^(i+j))*(q^i+q^j)) := by
  rw [pow_add,factor]
  have a := vanish q (i+j)
  rw [pow_add] at a
  obtain ⟨u,hu⟩ := vanish q i
  obtain ⟨v,hv⟩ := vanish q j
  apply dvd_add (pow_dvd_pow_of_dvd a 2)
  refine ⟨(3-q^i*q^j)*u*v,?_⟩
  rw [hu,hv]
  ring

def rep (z d x : R) : ℕ → R
  | 0 => x
  | m+1 => z*rep z d x m+d

theorem deviation {z d h : R} (e : d=(1-z)*h) (x : R) (m : ℕ) :
    rep z d x m = h + z^m*(x-h) := by
  induction m with
  | zero => simp [rep]
  | succ m ih => rw [rep,ih,e,pow_succ]; ring

theorem shadow {z d h t : R} (e : d=(1-z)*h) (lo : t^2 ∣ z) (x : R) (m : ℕ) :
    t^(2*m) ∣ rep z d x m - h := by
  rw [deviation e,add_sub_cancel_left,pow_mul]
  exact dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd lo m) _

/-- a = q to the number of plus neighbours, b for minus neighbours.
The sign here is the mean of the new spin. -/
def z (a b : ℝ) := 1-gain (a*b)*(a+b)
def offset (a b : ℝ) := gain (a*b)*(b-a)
theorem means (a b : ℝ) :
    1-2*gain (a*b)*a = z a b*1+offset a b ∧
    -1+2*gain (a*b)*b = z a b*(-1)+offset a b := by
  unfold z offset
  constructor <;> ring

theorem conditional (a b h : ℝ) (e : (a+b)*h=b-a) (x : ℝ) (m : ℕ) :
    rep (z a b) (offset a b) x m = h+(z a b)^m*(x-h) := by
  apply deviation
  unfold z offset
  linear_combination -gain (a*b)*e

/-- The product of elementary symmetric spin sums. fS is the spin sum,
f2 and f3 are the unordered pair and triple sums. -/
theorem triple {d S f2 f3 : ℝ} (a : S^2=d+2*f2)
    (b : S^3=(3*d-2)*S+6*f3) :
    f3-S*f2= -((d-1)*S+2*f3) := by
  linear_combination S/2*a-b/2

#print axioms factor
#print axioms vanishes
#print axioms deviation
#print axioms shadow
#print axioms means
#print axioms conditional
#print axioms triple
end
end Repeat190
