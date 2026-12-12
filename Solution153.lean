import Block153
open Finset Mirror150 Tile148 Return150 PrefixRoot152 Real IsingPair150 Fold151Rank Filter
open Bridge153 (order ratio scalar response)
open Pauli149 (Mat plus compatible T)
open scoped Matrix BigOperators Topology
noncomputable section
namespace Disjoint153
variable {J : Type*} [Fintype J] [DecidableEq J]
variable {x y t q α : ℝ} {G : Finset (J × J)}
variable {h : Config J → ℝ} {w : List J} {n k b m : ℕ}

def ScalarSystem (t q : ℝ) (G : Finset (J × J)) (w : List J) (n m : ℕ) (x y : ℝ) :=
  (0<x ∧ Bridge153.scalar t (n+2) m x=1) ∧ (0<y ∧
    process (n+2) (Bridge153.iterate t (n+2) m (y • T t q G)) w plus plus=1)

theorem compression (hq : 1≤q) : Pair t q G w n m x y ↔ ScalarSystem t q G w n m x y := by
  unfold Pair IsRoot ScalarSystem dots
  rw [Bridge153.auxiliary_test _ _ List.mem_finRange (List.nodup_finRange m),
    Bridge153.isolated_readout _ _ List.mem_finRange (List.nodup_finRange m) _ _ _ _
      (zero_lt_one.trans_le hq) _,List.length_finRange]

theorem scalar_exists (ht : 0<t) (lt : t<1) (hq : 1≤q) (G : Finset (J × J))
    (hw : ∀ j,j∈w) (n m : ℕ) :
    ∃ x y, ScalarSystem t q G w n m x y ∧
      (∀ a b, ScalarSystem t q G w n m a b → a=x ∧ b=y) ∧
      0 < deriv (response (n+2) m t (T t q G) y w (fun _ _ => 1)) 0 := by
  obtain ⟨x,y,p,u⟩ := make_pair ht lt hq G hw n m
  exact ⟨x,y,(compression hq).mp p,fun a b h => u a b ((compression hq).mpr h),
    (Bridge153.pair_response ht lt hq p).1⟩

def cylinder (t q : ℝ) (G : Finset (J × J)) (α : ℝ) (h : Config J → ℝ)
    (d : ℕ) (f : List (Config J) → ℝ) :=
  avg (square h) (ahead (transition (T t q G) α h) (d+1) f)

def answer (t q : ℝ) (G : Finset (J × J)) (w : List J) (n m : ℕ) (y : ℝ)
    (d : ℕ) (f : List (Config J) → ℝ) :=
  readBlock (ratio (n+2) m t (T t q G) y w) d f

/-- d+2 consecutive layers. The observable may ignore any number of sites. -/
theorem block_uniform (ht : 0<t) (lt : t<1) (hq : 1≤q) (hc : compatible q t)
    (D : ℕ) (hg : ∀ i,degree G i≤D) (nw : w.Nodup) (hw : ∀ j,j∈w)
    (hb : q^4*theta q D n^b ≤ 1)
    (p : ScalarSystem t q G w n (2*(b*Fintype.card J+k)) x y)
    (eig : PositivePair t q G α h)
    (d : ℕ) (f : List (Config J) → ℝ) (hf : ∀ l, |f l|≤1) :
    |answer t q G w n (2*(b*Fintype.card J+k)) y d f - cylinder t q G α h d f| ≤
      (2*d+1:ℝ)*(3*coeff q D n*theta q D n^k) := by
  have a := (compression hq).mpr p
  have qf := law_report ht lt hq a
  have eq : report t q G w n (2*(b*Fintype.card J+k)) y =
      ratio (n+2) (2*(b*Fintype.card J+k)) t (T t q G) y w :=
    funext ((Bridge153.pair_response ht lt hq a).2 0)
  rw [eq] at qf
  exact block_accuracy qf (genuine ht lt hq hc eig)
    (fun g h => by rw [joint_value eig]; exact uniform_edge ht lt hq hc D hg nw hw hb a eig g h)
    d f hf

theorem cylinder_solution (ht : 0<t) (lt : t<1) (hq : 1≤q) (hc : compatible q t)
    (D : ℕ) (hg : ∀ i,degree G i≤D) (nw : w.Nodup) (hw : ∀ j,j∈w) (n : ℕ) :
    ∃ b : ℕ, q^4*theta q D n^b ≤ 1 ∧
    ∃ α h, PositivePair t q G α h ∧
    ∃ x y : ℕ → ℝ, (∀ k, ScalarSystem t q G w n (2*(b*Fintype.card J+k)) (x k) (y k)) ∧
    ∀ d (f : List (Config J) → ℝ), (∀ l,|f l|≤1) →
      Tendsto (fun k => answer t q G w n (2*(b*Fintype.card J+k)) (y k) d f)
        atTop (𝓝 (cylinder t q G α h d f)) := by
  obtain ⟨b,hb⟩ := slope_exists hq D n
  obtain ⟨α,h,eig⟩ := exists_pair t q ht lt (zero_lt_one.trans_le hq) G
  choose x y p using fun k => scalar_exists ht lt hq G hw n (2*(b*Fintype.card J+k))
  refine ⟨b,hb,α,h,eig,x,y,fun k => (p k).1,fun d f hf => ?_⟩
  let c := cylinder t q G α h d f
  let B := fun k : ℕ => (2*d+1:ℝ)*(3*coeff q D n*theta q D n^k)
  have th := theta_spec hq D n
  have t0 := tendsto_pow_atTop_nhds_zero_of_lt_one th.1.le th.2
  have tz : Tendsto B atTop (𝓝 0) := by
    simpa only [mul_zero] using (t0.const_mul (3*coeff q D n)).const_mul (2*d+1:ℝ)
  have lo : Tendsto (fun k => c-B k) atTop (𝓝 c) := by simpa only [sub_zero] using tz.const_sub c
  have hi : Tendsto (fun k => c+B k) atTop (𝓝 c) := by simpa only [add_zero] using tz.const_add c
  have e := fun k => abs_le.mp (block_uniform ht lt hq hc D hg nw hw hb (p k).1 eig d f hf)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le lo hi
    (fun k => by dsimp only [c,B]; linarith [(e k).1])
    (fun k => by dsimp only [c,B]; linarith [(e k).2])

#print axioms compression
#print axioms scalar_exists
#print axioms block_uniform
#print axioms cylinder_solution
end Disjoint153
