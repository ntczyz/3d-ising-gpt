import Cancel153
open Mirror150 Tile148 Return150 PrefixRoot152 Real IsingPair150 Filter
open Bridge153 (order)
open Pauli149 (Mat plus compatible T)
open scoped Matrix BigOperators Topology
noncomputable section
namespace Disjoint153
variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
variable {t q α x y : ℝ} {E : Finset (I × I)} {G : Finset (J × J)}
variable {h : Config J → ℝ} {u : List I} {w : List J} {n : ℕ}

def dots (m : ℕ) : Finset (Fin m × Fin m) := ∅
theorem dots_degree (m D : ℕ) (i : Fin m) : degree (dots m) i ≤ D := by
  simp [degree,dots,Pauli149.cut]

def Pair (t q : ℝ) (G : Finset (J × J)) (w : List J) (n m : ℕ) (x y : ℝ) :=
  IsRoot (T t q (dots m)) (List.finRange m) (n+2) x ∧
  IsRoot (T t q (Bridge153.union (dots m) G)) (order (List.finRange m) w) (n+2) y

theorem make_pair (ht : 0<t) (lt : t<1) (hq : 1≤q)
    (G : Finset (J × J)) (hw : ∀ j, j∈w) (n m : ℕ) :
    ∃ x y, Pair t q G w n m x y ∧ ∀ a b, Pair t q G w n m a b → a=x ∧ b=y := by
  obtain ⟨x,p⟩ := exists_root ht lt hq (dots m) (List.finRange m) (n+1)
  obtain ⟨y,r⟩ := exists_root ht lt hq (Bridge153.union (dots m) G)
    (order (List.finRange m) w) (n+1)
  have k := terminal List.mem_finRange p
  have l := terminal (Bridge153.order_all List.mem_finRange hw) r
  refine ⟨x,y,⟨k,l⟩,fun a b pair => ?_⟩
  exact ⟨unique_root _ (entry_pos t q ht lt hq _) (n+1) _ pair.1.1 k.1 pair.1.2 k.2,
    unique_root _ (entry_pos t q ht lt hq _) (n+1) _ pair.2.1 l.1 pair.2.2 l.2⟩

theorem rate (ht : 0<t) (lt : t<1) (hq : 1≤q) (hc : compatible q t)
    (D : ℕ) (hg : ∀ i,degree G i≤D) (nw : w.Nodup) (hw : ∀ j,j∈w)
    {m : ℕ} (p : Pair t q G w n m x y) (eig : PositivePair t q G α h) :
    0 ≤ log α-log (x/y) ∧ log α-log (x/y) ≤ allowance q D n m := by
  have a := cancel ht lt hq hc D (dots_degree m D) hg (List.nodup_finRange m) nw
    List.mem_finRange hw p.1 p.2 eig
  have b := (bound ht lt hq hc D (dots_degree m D) hg (List.nodup_finRange m) nw
    List.mem_finRange hw p.1 p.2 eig).1
  rw [List.length_finRange] at a
  exact ⟨sub_nonneg.mpr (log_le_log (div_pos p.1.1 p.2.1) b),a.2⟩

theorem cost_limit (hq : 1≤q) (D n : ℕ) :
    Tendsto (allowance q D n) atTop (𝓝 0) := by
  let c := q^(D+2)
  let L := loss c (n+1)
  have l : 1≤L := (loss_spec _ _).elim le_of_lt (fun k => k.1.le)
  have a := (Fold151Rank.factor_spec q D (zero_lt_one.trans_le hq)).1
  have p := Words152.ratio_range a l
  have k := Words152.tau_spec (pow_pos (zero_lt_one.trans_le hq) (D+2)) n
  have z := (tendsto_pow_atTop_nhds_zero_of_lt_one p.2.1.le p.2.2).const_mul
    (log (2*Fold151Rank.factor q D*L))
  have r := (tendsto_pow_atTop_nhds_zero_of_lt_one k.1 k.2.1).mul_const (log L)
  simpa only [mul_zero,zero_mul,min_self] using z.min r

theorem solve_fixed (ht : 0<t) (lt : t<1) (hq : 1≤q) (hc : compatible q t)
    (D : ℕ) (hg : ∀ i,degree G i≤D) (nw : w.Nodup) (hw : ∀ j,j∈w) (n : ℕ) :
    ∃ α h, PositivePair t q G α h ∧
    ∃ x y : ℕ → ℝ, (∀ m, Pair t q G w n m (x m) (y m) ∧
      (∀ a b, Pair t q G w n m a b → a=x m ∧ b=y m) ∧
      0 ≤ log α-log (x m/y m) ∧ log α-log (x m/y m) ≤ allowance q D n m) ∧
      Tendsto (fun m => x m/y m) atTop (𝓝 α) := by
  obtain ⟨α,h,eig⟩ := exists_pair t q ht lt (zero_lt_one.trans_le hq) G
  choose x y pair using make_pair ht lt hq G hw n
  have b := fun m => rate ht lt hq hc D hg nw hw (pair m).1 eig
  refine ⟨α,h,eig,x,y,fun m => ⟨(pair m).1,(pair m).2,b m⟩,?_⟩
  have z : Tendsto (fun m => log α-log (x m/y m)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (cost_limit hq D n)
      (fun m => (b m).1) (fun m => (b m).2)
  have k := continuous_exp.continuousAt.tendsto.comp (z.const_sub (log α))
  have p (i : ℕ) : 0<x i/y i := div_pos (pair i).1.1.1 (pair i).1.2.1
  simpa only [Function.comp_def,sub_zero,sub_sub_cancel,exp_log eig.root,exp_log (p _)] using k

#print axioms make_pair
#print axioms rate
#print axioms cost_limit
#print axioms solve_fixed
end Disjoint153
