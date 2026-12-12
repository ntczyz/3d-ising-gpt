import Bridge154Moment
open scoped Matrix BigOperators Topology
open Finset Tile148 Mirror150 Return150 Words151 Fold151Rank Disjoint153 IsingPair150 Filter
open Pauli149 (Mat plus T compatible)
open Bridge153 (response)
noncomputable section
namespace Bridge154
variable {J : Type*} [Fintype J] [DecidableEq J]
variable {t q x y a : ℝ} {G : Finset (J × J)} {h : Config J → ℝ} {w : List J}
variable {n k b : ℕ}
local notation "W" => Config J

def trueMoment (t q : ℝ) (G : Finset (J × J)) (a : ℝ) (h : W → ℝ)
    (d : ℕ) (C : ℕ → Finset J) :=
  avg (square h) (ahead (transition (T t q G) a h) d (spinProduct d C))

theorem direct_error (ht : 0<t) (lt : t<1) (hq : 1≤q) (hc : compatible q t)
    (D : ℕ) (hg : ∀ i,degree G i≤D) (nw : w.Nodup) (hw : ∀ j,j∈w)
    (p : ScalarSystem t q G w n (2*k) x y) (eig : PositivePair t q G a h)
    (d : ℕ) (C : ℕ → Finset J) :
    |moment t q G w n (2*k) y d C - trueMoment t q G a h d C| ≤
      edgeError q D n (Fintype.card J) k + d*(coeff q D n * theta q D n ^ k) := by
  rw [moment,direct_eq (zero_lt_one.trans_le hq)]
  exact estimate_bound ht lt hq hc D hg nw hw ((compression hq).mpr p) eig
    (spinProduct d C) (spin_norm d C) (window_pref _ _)

theorem direct_uniform (ht : 0<t) (lt : t<1) (hq : 1≤q) (hc : compatible q t)
    (D : ℕ) (hg : ∀ i,degree G i≤D) (nw : w.Nodup) (hw : ∀ j,j∈w)
    (hb : q^4*theta q D n^b ≤ 1)
    (p : ScalarSystem t q G w n (2*(b*Fintype.card J+k)) x y) (eig : PositivePair t q G a h)
    (d : ℕ) (C : ℕ → Finset J) :
    |moment t q G w n (2*(b*Fintype.card J+k)) y d C - trueMoment t q G a h d C| ≤
      ((d:ℝ)+3)*coeff q D n * theta q D n ^ k := by
  have e := direct_error ht lt hq hc D hg nw hw p eig d C
  have th := theta_spec hq D n
  have a := pow_le_one (b*Fintype.card J) th.1.le th.2.le
  have m := mul_le_mul_of_nonneg_right a (pow_nonneg th.1.le k)
  rw [one_mul,←pow_add] at m
  have u := mul_le_mul_of_nonneg_left m (coeff_pos hq D n).le
  exact e.trans ((add_le_add (reduce_error hq D n hb _ _)
    (mul_le_mul_of_nonneg_left u (Nat.cast_nonneg d))).trans_eq (by ring))

theorem direct_solution (ht : 0<t) (lt : t<1) (hq : 1≤q) (hc : compatible q t)
    (D : ℕ) (hg : ∀ i,degree G i≤D) (nw : w.Nodup) (hw : ∀ j,j∈w) (n : ℕ) :
    ∃ a h, PositivePair t q G a h ∧
    ∃ x y : ℕ → ℝ, (∀ k, ScalarSystem t q G w n (2*k) (x k) (y k) ∧
      0 < deriv (response (n+2) (2*k) t (T t q G) (y k) w (fun _ _ => 1)) 0) ∧
    ∀ d (C : ℕ → Finset J),
      Tendsto (fun k => moment t q G w n (2*k) (y k) d C) atTop
        (𝓝 (trueMoment t q G a h d C)) := by
  obtain ⟨a,h,eig⟩ := exists_pair t q ht lt (zero_lt_one.trans_le hq) G
  choose x y p using fun k => scalar_exists ht lt hq G hw n (2*k)
  refine ⟨a,h,eig,x,y,fun k => ⟨(p k).1,(p k).2.2⟩,fun d C => ?_⟩
  let c := trueMoment t q G a h d C
  let B := fun k => edgeError q D n (Fintype.card J) k + d*(coeff q D n * theta q D n ^ k)
  have th := theta_spec hq D n
  have t0 := tendsto_pow_atTop_nhds_zero_of_lt_one th.1.le th.2
  have tz : Tendsto B atTop (𝓝 0) := by
    simpa only [mul_zero,add_zero] using (error_limit hq D n (Fintype.card J)).add
      ((t0.const_mul (coeff q D n)).const_mul (d:ℝ))
  have lo : Tendsto (fun k => c-B k) atTop (𝓝 c) := by simpa only [sub_zero] using tz.const_sub c
  have hi : Tendsto (fun k => c+B k) atTop (𝓝 c) := by simpa only [add_zero] using tz.const_add c
  have e := fun k => abs_le.mp (direct_error ht lt hq hc D hg nw hw (p k).1 eig d C)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le lo hi
    (fun k => by dsimp only [c,B]; linarith [(e k).1])
    (fun k => by dsimp only [c,B]; linarith [(e k).2])

#print axioms direct_error
#print axioms direct_uniform
#print axioms direct_solution
end Bridge154
