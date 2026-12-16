import Green194
import Mathlib.Algebra.BigOperators.Module
/-! Superposition of the binary impulse responses for arbitrary right
hand sides. Start with two adjacent zero planes. The first source is on
plane 1, yielding plane 2. -/
namespace Response194
open Green194 Finset
open scoped BigOperators
noncomputable section
variable {R U : Type*} [CommRing R] [AddCommGroup U] [Module R U]
variable (h : R) (s : ℕ → U)

def atPlane (n : ℕ) :=
   ∑ i∈range (n+1), impulse h (n-i) • s i

theorem law (n : ℕ) :
    atPlane h s (n+2)=h • atPlane h s (n+1)+atPlane h s n+s (n+2) := by
  unfold atPlane
  rw [sum_range_succ _ (n+2),sum_range_succ _ (n+1),sum_range_succ
    (fun i => impulse h (n+1-i) • s i) (n+1)]
  rw [Nat.sub_self,Nat.sub_self,show n+2-(n+1)=1 by omega,
    show impulse h 0=1 by rfl,show impulse h 1=h by rfl,one_smul,one_smul,
    smul_add,add_right_comm (h • ∑ i∈range (n+1), impulse h (n+1-i) • s i),
    Finset.smul_sum,←sum_add_distrib]
  have v : (∑ i∈range (n+1),impulse h (n+2-i) • s i)=
      ∑ i∈range (n+1),(h • impulse h (n+1-i) • s i+impulse h (n-i) • s i) := by
    apply sum_congr rfl
    intro i hi
    rw [mem_range] at hi
    rw [show n+2-i=n-i+2 by omega,show n+1-i=n-i+1 by omega,
       impulse,add_smul,mul_smul]
  rw [v]

theorem planes (y : ℕ → U) (a : y 0=0) (b : y 1=0)
    (rule : ∀ n,y (n+2)=h • y (n+1)+y n+s n) (n : ℕ) :
    y (n+2)=atPlane h s n := by
  revert n
  refine Nat.twoStepInduction ?_ ?_ ?_
  · simpa [atPlane,impulse,a,b] using rule 0
  · rw [rule 1,rule 0]
    simp [a,b,atPlane,sum_range_succ,impulse]
  · intro n j k
    rw [rule (n+2),j,k,law]

theorem digits (dbl : ∀ a:R,a+a=0) (y : ℕ → U) (a : y 0=0) (b : y 1=0)
    (rule : ∀ n,y (n+2)=h • y (n+1)+y n+s n)
    (r n : ℕ) (small : n<2^r) :
    y (n+2)=∑ i∈range (n+1), (P h r).coeff (n-i) • s i := by
  rw [planes h s y a b rule n,atPlane]
  refine sum_congr rfl ?_
  intro i _
  rw [kernel h dbl r (n-i) (by omega)]
#print axioms law
#print axioms planes
#print axioms digits
end
end Response194
