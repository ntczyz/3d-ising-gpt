import Mathlib.Tactic.Ring

/-! Parallel two-terminal bonds represented by numerator and denominator.
The variable x can be the formal variable in Z[[x]]. No division required. -/
namespace Mixed179.Signed
variable {R : Type*} [CommRing R]

def join (a b : R × R) : R × R :=
  (a.1*b.2+a.2*b.1,a.2*b.2+a.1*b.1)

def copies (v : R) : ℕ → R × R
  | 0 => (0,1)
  | k+1 => join (copies v k) (v,1)

theorem chain (x s : R) (n k : ℕ) :
    ∃ a b : R,
      copies (s*x^(n+1)) k = (x^(n+1)*((k:R)*s+x*a),1+x*b) := by
  induction k with
  | zero => exact ⟨0,0,by simp [copies]⟩
  | succ k ih =>
    obtain ⟨a,b,ha⟩ := ih
    refine ⟨a+b*s,x^n*((k:R)*s+x*a)*s*x^(n+1)+b,?_⟩
    rw [copies,ha]
    simp only [join,Nat.cast_succ]
    congr 1 <;> ring

theorem correct (x s H P Q : R) (n k : ℕ) (r z : R)
    (res : H*Q-P=x^(n+1)*((k:R)*s+x*r)) (unit : Q-H*P=1+x*z) :
    ∃ w : R, let t := join (P,Q) (copies (s*x^(n+1)) k)
             H*t.2-t.1=x^(n+2)*w := by
  obtain ⟨a,b,h⟩ := chain x s n k
  refine ⟨r-a+b*((k:R)*s+x*r)-z*((k:R)*s+x*a),?_⟩
  rw [h]
  simp only [join]
  calc
    _ = (H*Q-P)*(1+x*b)-(Q-H*P)*(x^(n+1)*((k:R)*s+x*a)) := by ring
    _ = _ := by rw [res,unit]; ring

/-- First nonlinear interference term when one length-8 path is
placed in parallel with an effective branch x^10*(b+x*c). -/
theorem interference (x b c : R) :
    let a := x^8
    let y := x^10*(b+x*c)
    a+y-(a+y-b*x^26)*(1+a*y) =
      x^27*(-c-x*(b+x*c)^2+b*x^17*(b+x*c)) := by
  dsimp
  ring

#print axioms chain
#print axioms correct
#print axioms interference
end Mixed179.Signed
