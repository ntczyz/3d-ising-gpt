import Intertwine153
import Bridge153Order
open Mirror150 Tile148 Return150 PrefixRoot152 Real IsingPair150
open Bridge153 (tensor order order_nodup order_all degree_bound)
open Pauli149 (Mat plus compatible T)
open scoped Matrix BigOperators
noncomputable section
namespace Disjoint153
variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable {t q α x y : ℝ} {E : Finset (I × I)} {G : Finset (J × J)}
variable {h : Config J → ℝ} {u : List I} {w : List J} {n : ℕ}

theorem recover (ht : 0<t) (lt : t<1) (hq : 1≤q)
    (hu : ∀ i, i∈u) (aux : IsRoot (T t q E) u (n+2) x) :
    Root (n+2) u (T t q E) x := by
  obtain ⟨z,p⟩ := exists_root ht lt hq E u (n+1)
  have e := unique_root _ (entry_pos t q ht lt hq E) (n+1) u p.1 aux.1
    (terminal hu p).2 aux.2
  exact e ▸ p

theorem product_root (ht : 0<t) (lt : t<1) (hq : 1≤q)
    (hu : ∀ i, i∈u) (aux : IsRoot (T t q E) u (n+2) x)
    (eig : PositivePair t q G α h) :
    Root (n+2) (u.map Sum.inl) (T t q (Bridge153.union E G)) (x/α) := by
  have ev : T t q G *ᵥ h=α • h := funext eig.eigen
  have a := start eig.root ev (tensor t q (zero_lt_one.trans_le hq) E G) x
  exact lift_root u (n+2) eig.root eig.positive a (recover ht lt hq hu aux)

/-- Ratio of scalar roots, same K and same finite R on each component. -/
theorem cancel (ht : 0<t) (lt : t<1) (hq : 1≤q) (hc : compatible q t)
    (D : ℕ) (he : ∀ i,degree E i≤D) (hg : ∀ i,degree G i≤D)
    (nu : u.Nodup) (nw : w.Nodup) (hu : ∀ i,i∈u) (hw : ∀ j,j∈w)
    (aux : IsRoot (T t q E) u (n+2) x)
    (joined : IsRoot (T t q (Bridge153.union E G)) (order u w) (n+2) y)
    (eig : PositivePair t q G α h) :
    debt (q^(D+2)) n u.length - debt (q^(D+2)) n (u.length+w.length) ≤
      log α - log (x/y) ∧ log α - log (x/y) ≤ allowance q D n u.length := by
  have e := product_root ht lt hq hu aux eig
  have k := full_bracket ht lt hq hc D (degree_bound he hg) (u.map Sum.inl) (w.map Sum.inr)
    (order_nodup nu nw) (order_all hu hw) e joined
  rw [List.length_append,List.length_map,List.length_map,
    log_div aux.1.ne' eig.root.ne'] at k
  rw [log_div aux.1.ne' joined.1.ne',show log α-(log x-log y)=log y-(log x-log α) by ring]
  exact k

theorem bound (ht : 0<t) (lt : t<1) (hq : 1≤q) (hc : compatible q t)
    (D : ℕ) (he : ∀ i,degree E i≤D) (hg : ∀ i,degree G i≤D)
    (nu : u.Nodup) (nw : w.Nodup) (hu : ∀ i,i∈u) (hw : ∀ j,j∈w)
    (aux : IsRoot (T t q E) u (n+2) x)
    (joined : IsRoot (T t q (Bridge153.union E G)) (order u w) (n+2) y)
    (eig : PositivePair t q G α h) :
    x/y ≤ α ∧ α ≤ exp (allowance q D n u.length) * (x/y) := by
  have early := product_root ht lt hq hu aux eig
  have late := recover ht lt hq (order_all hu hw) joined
  have m := prefix_mono ht lt hq (u:=w.map Sum.inr) early late
  have k := (cancel ht lt hq hc D he hg nu nw hu hw aux joined eig).2
  have zp := div_pos aux.1 joined.1
  rw [←log_div eig.root.ne' zp.ne'] at k
  refine ⟨(div_le_iff joined.1).mpr (by rw [mul_comm]; exact (div_le_iff eig.root).mp m),?_⟩
  have eq := exp_le_exp.mpr k
  rw [exp_log (div_pos eig.root zp)] at eq
  exact (div_le_iff zp).mp eq

#print axioms product_root
#print axioms cancel
#print axioms bound
end Disjoint153
