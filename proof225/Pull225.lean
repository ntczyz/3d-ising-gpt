import Energy225
set_option autoImplicit false
namespace Certificate225
open Finset
theorem pullPinned (u b v : ℕ→ℝ) (n : ℕ) (z : u 0=0)
    (p : b n=∑i∈range (n+1),v i*((if n=i then 1 else 0)-u (n-i))) :
    v n=b n+∑i∈range n,v i*u (n-i) := by
  rw [sum_range_succ] at p
  have t : (∑i∈range n,v i*((if n=i then 1 else 0)-u (n-i)))=
      -(∑i∈range n, v i*u (n-i)) := by
    rw [←sum_neg_distrib]
    apply sum_congr rfl
    intro i j
    have a := (mem_range.mp j).ne'
    simp only [if_neg a]
    ring
  rw [t,Nat.sub_self, z] at p
  simp only [if_true,sub_zero,mul_one] at p
  linarith only [p]

theorem uniquePinned (u b v w : ℕ→ℝ) (n : ℕ)
    (h : ∀i≤n,v i=b i+∑j∈range i,v j*u (i-j))
    (k : ∀i≤n,w i=b i+∑j∈range i,w j*u (i-j)) : v n=w n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [h n le_rfl,k n le_rfl]
    apply congrArg (fun a=>b n+a)
    apply sum_congr rfl
    intro i j
    have a := mem_range.mp j
    rw [ih i a (fun t l=>h t (l.trans a.le)) (fun t l=>k t (l.trans a.le))]

#print axioms pullPinned
#print axioms uniquePinned
end Certificate225
