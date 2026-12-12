import Words156Physical
import Flip156Trace
open Finset Mirror150 Words155 Corner156 Bridge155 Tile148 Flip156
open scoped Matrix BigOperators
noncomputable section
namespace Words156
variable {I : Type*} [Fintype I] [DecidableEq I] {t α β : ℝ}
variable {F : Finset (I×I)} {c : Config I} {m : ℕ}

theorem pack_traces (ht : 0<t) (lt : t<1)
    (p : Packing c F univ m) (n : ℕ) (k : ℕ) (hk : 1≤k) :
    Matrix.trace (dressed t F c (n+1) ^ k) ≤
      ((low t/high t)^m)^k*Matrix.trace (dressed t F plus (n+1) ^ k) := by
  cases k with
  | zero => omega
  | succ k =>
    have z := trace_pack t ht.le lt.le p n k
    rw [←pow_mul,div_pow,div_mul_eq_mul_div,le_div_iff (pow_pos (high_pos ht.le) _),mul_comm]
    exact (le_abs_self _).trans z

theorem pack_pf (ht : 0<t) (lt : t<1) (p : Packing c F univ m) (n : ℕ)
    {h v : Line (Config I) (n+1) → ℝ}
    (u : Pair (dressed t F plus (n+1)) h α) (w : Pair (dressed t F c (n+1)) v β) :
    β ≤ (low t/high t)^m*α :=
  dressed_compare ht lt _ _ _ _ u w (pack_traces ht lt p n)

theorem strict_pf (ht : 0<t) (lt : t<1)
    (p : Packing c F univ m) (mp : 0<m) (n : ℕ)
    {h v : Line (Config I) (n+1) → ℝ}
    (u : Pair (dressed t F plus (n+1)) h α) (w : Pair (dressed t F c (n+1)) v β) :
    β < α := by
  have nn := div_nonneg (low_nonneg ht.le lt.le) (high_pos ht.le).le
  have l : low t/high t<1 := (div_lt_one (high_pos ht.le)).mpr (by
    unfold low high
    linarith only [pow_pos ht 3])
  exact (pack_pf ht lt p n u w).trans_lt
    (mul_lt_of_lt_one_left u.ap (pow_lt_one nn l (Nat.ne_of_gt mp)))

theorem extreme (ht : 0<t) (lt : t<1)
    (p : Packing c F univ m) (n : ℕ) :
    ∃ α β h v, Pair (dressed t F plus (n+1)) h α ∧ Pair (dressed t F c (n+1)) v β ∧
      β ≤ (low t/high t)^m*α ∧ (0<m → β<α) := by
  obtain ⟨a,h,u⟩ := dressed_pair ht lt F plus (n+1)
  obtain ⟨b,v,w⟩ := dressed_pair ht lt F c (n+1)
  exact ⟨a,b,h,v,u,w,pack_pf ht lt p n u w,fun mp => strict_pf ht lt p mp n u w⟩

#print axioms pack_traces
#print axioms pack_pf
#print axioms strict_pf
#print axioms extreme
end Words156
