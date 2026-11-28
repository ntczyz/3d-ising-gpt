import Place131
import EndpointCost131

namespace SmallBox131
open Sparse57 (Point)
open Linked131 CubicSupport131 PowerSeries
open scoped BigOperators
noncomputable section

def count (s : Finset Point) (k : Nat) :=
  (s.powerset.filter (fun t => k=per t)).card
theorem count_Q (s : Finset Point) (k : Nat) :
    coeff ℝ k (Q per s)=(count s k:ℝ) := by
  simp only [coeff_Q,zeta,atom,count,Finset.sum_boole]

def advance (z : Nat → Nat) (prev : List ℤ) (k : Nat) :=
  2*(k:ℤ)*(z k:ℤ)-∑ j∈Finset.range k,(z (k-j):ℤ)*prev.getD j 0
def series (z : Nat → Nat) : Nat → List ℤ
  | 0 => []
  | k+1 => let xs := series z k; xs++[advance z xs k]
theorem length_series (z : Nat → Nat) (n : Nat) : (series z n).length=n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [series,ih]
theorem append_at (s : List ℤ) (x : ℤ) : (s++[x]).getD s.length 0=x := by
  induction s with
  | nil => rfl
  | cons _ _ ih => exact ih

theorem exact (s : Finset Point) (z : Nat → Nat) (n : Nat) (h : ∀ k<n,z k=count s k) :
    ∀ k<n,coeff ℝ k (F per s)=((series z n).getD k 0 : ℤ) := by
  induction n with
  | zero => intro k hk; omega
  | succ n ih =>
    have prev := ih (fun k hk => h k (by omega))
    intro k hk
    by_cases small : k<n
    · rw [series,List.getD_append _ _ _ _ (by rw [length_series];exact small)]
      exact prev _ small
    · have eq : k=n := by omega
      subst k
      have endAt (x : ℤ) : (series z n++[x]).getD n 0=x := by
        simpa only [length_series] using append_at (series z n) x
      change coeff ℝ n (F per s)=(((series z n++[advance z (series z n) n]).getD n 0:ℤ):ℝ)
      rw [endAt]
      have idn := congrArg (coeff ℝ n) (normalized per s (fun q _ => ground q))
      rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk _ n,Finset.sum_range_succ,
        Nat.sub_self,coeff_zero_eq_constantCoeff_apply,Qunit per s (fun q _ => ground q),mul_one,
        coeff_energy,←coeff_Q,count_Q] at idn
      unfold advance
      push_cast
      rw [h n (by omega),eq_sub_iff_add_eq,add_comm]
      convert idn using 2
      apply Finset.sum_congr rfl
      intro j hj
      rw [count_Q,←h _ (by omega),prev _ (Finset.mem_range.mp hj),mul_comm]

def table (s : Finset Point) (p : Nat) : List ℤ :=
  let costs := s.powerset.val.map EndpointCost131.tally
  let part := List.ofFn (fun i : Fin (p+1) => costs.count i.val)
  series (fun i => part.getD i 0) (p+1)
theorem actual_table (s : Finset Point) (p k : Nat) (hk : k≤p) :
    coeff ℝ k (F per s)=((table s p).getD k 0 : ℤ) := by
  apply exact _ _ _ _ _ (Nat.lt_succ_of_le hk)
  intro n hn
  rw [List.getD_eq_get _ _ (by simpa using hn),List.get_ofFn]
  simpa only [←EndpointCost131.cardinal] using
    (Multiset.count_map EndpointCost131.tally s.powerset.val n)

def energyBox (p a b c k : Nat) := (table (Place131.brick a b c) p).getD k 0
theorem coeff_brick (p a b c k : Nat) (hk : k≤p) :
    coeff ℝ k (F per (Place131.brick a b c))=(energyBox p a b c k:ℝ) :=
  actual_table _ _ _ hk
end
end SmallBox131
