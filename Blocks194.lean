import Minors194
/-! Coefficients of a power series in T=t^L with values in fixed columns.
A common Laurent shift can first be removed. The proof works even when
the whole array of scalar coefficients changes with L. -/
namespace Blocks194
open Finset Filter Minors194
open scoped BigOperators
noncomputable section
variable {I : Type*} [DecidableEq I]

def mixed (s : Finset I) (L : ℕ) (v c : Table I) (n : ℕ) : ℂ :=
  ∑ q ∈ range (n+1), if q*L≤n then ∑ i ∈ s,c q i*v (n-q*L) i else 0

theorem block (s : Finset I) (L q j : ℕ) (hj : j<L) (v c : Table I)
    (earlier : ∀ r<q, ∀ i∈s, c r i=0) :
    mixed s L v c (q*L+j)=∑ i ∈ s, c q i*v j i := by
  have hq : q≤q*L := by simpa using Nat.mul_le_mul_left q (show 1≤L by omega)
  unfold mixed
  rw [sum_eq_single q]
  · simp
  · intro r _ ne
    rcases ne.lt_or_lt with h|h
    · split
      · exact sum_eq_zero fun i hi => by rw [earlier r h i hi,zero_mul]
      · rfl
    · have m := Nat.mul_le_mul_right L (show q+1≤r by omega)
      rw [Nat.add_mul,one_mul] at m
      rw [if_neg (by omega)]
  · intro h
    exact (h (mem_range.mpr (by omega))).elim

theorem no_relation (s : Finset I) (L : ℕ) (v c : Table I) (h : window s L v)
    (zero : ∀ n,mixed s L v c n=0) : ∀ q,∀ i∈s,c q i=0 := by
  intro q
  induction q using Nat.strong_induction_on with
  | h q ih =>
    apply h (c q)
    intro j hj
    rw [←block s L q j hj v c ih,zero]

theorem unscale (s : Finset I) (L : ℕ) (v : Table I) (row : ℕ → ℂ) (col : I → ℂ)
    (nc : ∀ i∈s,col i≠0)
    (h : window s L (fun j i => row j*col i*v j i)) : window s L v := by
  intro c hc i hi
  have e (j) (hj : j<L) :
      ∑ k ∈ s, c k/col k*(row j*col k*v j k)=0 := by
    rw [←mul_zero (row j),←hc j hj,mul_sum]
    apply sum_congr rfl
    intro k hk
    field_simp [nc k hk]
    ring
  exact (div_eq_zero_iff.mp (h (fun k => c k/col k) e i hi)).resolve_right (nc i hi)

theorem exclude (s : Finset I) (v : Table I) (u : ℕ → Table I) (h : free s v)
    (row : ℕ → ℕ → ℂ) (col : ℕ → I → ℂ)
    (nc : ∀ᶠ L in atTop,∀ i∈s,col L i≠0)
    (conv : ∀ j i,Tendsto (fun L => row L j*col L i*u L j i) atTop (nhds (v j i))) :
    ∀ᶠ L in atTop,∀ c : Table I, (∀ n,mixed s L (u L) c n=0) → ∀ q,∀ i∈s,c q i=0 := by
  have e := eventual_full s v (fun L j i => row L j*col L i*u L j i) h conv
  filter_upwards [nc,e] with L ne hw
  intro c
  exact no_relation s L (u L) c (unscale s L (u L) (row L) (col L) ne hw)

#print axioms block
#print axioms no_relation
#print axioms unscale
#print axioms exclude
end
end Blocks194
