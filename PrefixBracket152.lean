import PrefixSeries152
import Words152One
open Finset Mirror150 Tile148 Return150 Restart151 Real Fold151Rank
open Pauli149 (Mat plus compatible T)
open scoped Matrix BigOperators
noncomputable section
namespace PrefixRoot152
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {t q x y : ℝ} {E : Finset (I × I)} {n : ℕ}

def allowance (q : ℝ) (D n j : ℕ) :=
  let c := q^(D+2)
  let L := loss c (n+1)
  min (Words152.error (factor q D) L j) (Words152.tau c n ^ j * log L)

/-- The two end-points are specified separately. Only the second is a scalar root. -/
theorem full_bracket (ht : 0<t) (lt : t<1) (hq : 1≤q) (hc : compatible q t)
    (D : ℕ) (hd : ∀ i, degree E i ≤ D)
    (u w : List I) (nd : (u++w).Nodup) (all : ∀ i,i∈u++w)
    (early : Root (n+2) u (T t q E) x) (late : IsRoot (T t q E) (u++w) (n+2) y) :
    debt (q^(D+2)) n u.length-debt (q^(D+2)) n (u++w).length ≤ log y-log x ∧
    log y-log x ≤ allowance q D n u.length := by
  obtain ⟨z,p⟩ := exists_root ht lt hq E (u++w) (n+1)
  have e := unique_root _ (entry_pos t q ht lt hq E) (n+1) (u++w) p.1 late.1
    (terminal all p).2 late.2
  subst z
  obtain ⟨a,b⟩ := both_bounds ht lt hq hc D hd u w nd all early p
  have k := Words152.tau_bound ht lt hq hc D hd u w nd all n late early
  rw [log_div late.1.ne' early.1.ne'] at k
  exact ⟨a,le_min b k⟩

theorem absolute_cost (ht : 0<t) (lt : t<1) (hq : 1≤q) (hc : compatible q t)
    (D : ℕ) (hd : ∀ i, degree E i ≤ D)
    (w : List I) (nd : w.Nodup) (all : ∀ i,i∈w)
    {α : ℝ} {h : Config I → ℝ} (eig : IsingPair150.PositivePair t q E α h)
    (late : IsRoot (T t q E) w (n+2) y) :
    debt (q^(D+2)) n 0 - debt (q^(D+2)) n w.length ≤ log (α*y) ∧
    log (α*y) ≤ allowance q D n 0 := by
  have k := full_bracket ht lt hq hc D hd [] w nd all (empty eig) late
  rw [log_mul eig.root.ne' late.1.ne',add_comm (log α),←sub_neg_eq_add,←log_inv]
  exact k

theorem order_bound (ht : 0<t) (lt : t<1) (hq : 1≤q) (hc : compatible q t)
    (D : ℕ) (hd : ∀ i, degree E i ≤ D)
    (u w v : List I) (nd : (u++w).Nodup) (all : ∀ i,i∈u++w)
    (nv : (u++v).Nodup) (av : ∀ i,i∈u++v)
    (a : IsRoot (T t q E) (u++w) (n+2) x)
    (b : IsRoot (T t q E) (u++v) (n+2) y) :
    |log y-log x| ≤ allowance q D n u.length := by
  obtain ⟨z,early⟩ := exists_root ht lt hq E u (n+1)
  have ha := (full_bracket ht lt hq hc D hd u w nd all early a).2
  have hb := (full_bracket ht lt hq hc D hd u v nv av early b).2
  have lb (l : List I) (c : ℝ) (al : ∀ i,i∈u++l) (r : IsRoot (T t q E) (u++l) (n+2) c) :
      log z≤log c := by
    obtain ⟨e,p⟩ := exists_root ht lt hq E (u++l) (n+1)
    have k := unique_root _ (entry_pos t q ht lt hq E) (n+1) (u++l)
      p.1 r.1 (terminal al p).2 r.2
    exact log_le_log early.1 ((prefix_mono ht lt hq early p).trans_eq k)
  exact abs_le.mpr ⟨by linarith [lb v y av b],by linarith [lb w x all a]⟩

#print axioms full_bracket
#print axioms absolute_cost
#print axioms order_bound
end PrefixRoot152
