import Mathlib.Analysis.Normed.Field.InfiniteSum
import Mathlib.Tactic.Ring

namespace EvalWall130
open scoped BigOperators
variable {K : Type*} [NormedField K] [CompleteSpace K]

noncomputable def value (c : Nat → K) (z : K) := ∑' k,c k*z^k

theorem cauchy (q r d : Nat → K) (z : K)
    (hq : Summable (fun i => ‖q i*z^i‖)) (hr : Summable (fun i => ‖r i*z^i‖))
    (identity : ∀ n,d n = ∑ p ∈ Finset.antidiagonal n,q p.1*r p.2) :
    value q z*value r z=value d z := by
  unfold value
  rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hq hr]
  congr 1
  funext n
  rw [identity,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro p hp
  rw [←Finset.mem_antidiagonal.mp hp,pow_add]
  ring

theorem deletion (q r d : Nat → K) (z : K)
    (hq : Summable (fun i => ‖q i*z^i‖)) (hr : Summable (fun i => ‖r i*z^i‖))
    (identity : ∀ n,d n = ∑ p ∈ Finset.antidiagonal n,q p.1*r p.2)
    (nonzero : value d z≠0) :
    value q z≠0 ∧ value r z=value d z/value q z := by
  have eq := cauchy q r d z hq hr identity
  have h : value q z ≠ 0 := by intro h; rw [h,zero_mul] at eq; exact nonzero eq.symm
  exact ⟨h,(eq_div_iff h).2 ((mul_comm _ _).trans eq)⟩

theorem finite_polynomials (q r d : Nat → K) (N M : Nat) (z : K)
    (hq : ∀ n,N≤n → q n=0) (hd : ∀ n,M≤n → d n=0)
    (hr : Summable (fun n => ‖r n*z^n‖))
    (identity : ∀ n,d n = ∑ p ∈ Finset.antidiagonal n,q p.1*r p.2)
    (nonzero : (∑ i ∈ Finset.range M,d i*z^i) ≠ 0) :
    (∑ i ∈ Finset.range N,q i*z^i) ≠ 0 ∧
    value r z=(∑ i ∈ Finset.range M,d i*z^i)/(∑ i ∈ Finset.range N,q i*z^i) := by
  have vanish (c : Nat → K) (k : Nat) (hc : ∀ n,k≤n → c n=0) (n : Nat)
      (hn : n ∉ Finset.range k) : c n*z^n=0 := by
    simp [hc n (by simpa only [Finset.mem_range,not_lt] using hn)]
  have hq' : Summable (fun i => ‖q i*z^i‖) := summable_of_ne_finset_zero (s:=Finset.range N)
    (fun _ hn => by rw [vanish q N hq _ hn,norm_zero])
  have qv : value q z=∑ i ∈ Finset.range N,q i*z^i := tsum_eq_sum (vanish q N hq)
  have dv : value d z=∑ i ∈ Finset.range M,d i*z^i := tsum_eq_sum (vanish d M hd)
  simpa only [qv,dv] using deletion q r d z hq' hr identity (dv ▸ nonzero)

end EvalWall130
