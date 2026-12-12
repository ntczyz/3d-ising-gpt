import Accuracy153
open Finset Mirror150 Tile148 Return150 PrefixRoot152 Real IsingPair150 Fold151Rank Filter
open Bridge153 (order)
open Pauli149 (Mat plus compatible T)
open scoped Matrix BigOperators Topology
noncomputable section
namespace Disjoint153
variable {J : Type*} [Fintype J] [DecidableEq J]
variable {x y t q α : ℝ} {G : Finset (J × J)}
variable {h : Config J → ℝ} {w : List J} {n k : ℕ}

def theta (q : ℝ) (D n : ℕ) :=
  Words152.ratio (factor q D) (loss (q^(D+2)) (n+1))
def coeff (q : ℝ) (D n : ℕ) :=
  4*log (2*factor q D*loss (q^(D+2)) (n+1)) + 2

theorem theta_spec (hq : 1≤q) (D n : ℕ) :
    0<theta q D n ∧ theta q D n<1 :=
  (Words152.ratio_range (factor_spec q D (zero_lt_one.trans_le hq)).1
    ((loss_spec _ _).elim le_of_lt (fun k => k.1.le))).2

theorem calibration (hq : 1≤q) (D n k : ℕ) :
    let s := theta q D n ^ k/2
    0<s ∧ s≤1/2 ∧ error (allowance q D n (2*k)) s ≤ coeff q D n * theta q D n^k := by
  let L := loss (q^(D+2)) (n+1)
  let C := log (2*factor q D*L)
  let b := theta q D n^k
  have a := theta_spec hq D n
  have b1 : b≤1 := pow_le_one _ a.1.le a.2.le
  have pos : 0<b := pow_pos a.1 k
  have h : allowance q D n (2*k) ≤ C*b^2 := by
    rw [show b^2=(theta q D n)^(2*k) by rw [mul_comm 2, pow_mul]]
    exact min_le_left _ _
  change 0<b/2 ∧ b/2≤1/2 ∧ 2*(allowance q D n (2*k)+2*(b/2)^2)/(b/2) ≤ (4*C+2)*b
  refine ⟨by positivity,by linarith,(div_le_iff (by positivity : 0<b/2)).mpr ?_⟩
  linarith

def joint (M : Mat J) (α : ℝ) (h : Config J → ℝ) (f : Config J → Config J → ℝ) :=
  ∑ i,∑ j,h i*M i j*h j*f i j/α

theorem joint_value (eig : PositivePair t q G α h) (f : Config J → Config J → ℝ) :
    avg (square h) (row (transition (T t q G) α h) f) = joint (T t q G) α h f := by
  unfold avg joint row
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  have a := eig.root
  have b := eig.positive i
  unfold square transition
  field_simp
  ring

def edgeError (q : ℝ) (D n N k : ℕ) := (1+2*cover q N)*coeff q D n*theta q D n^k

theorem read_edge (ht : 0<t) (lt : t<1) (hq : 1≤q) (hc : compatible q t)
    (D : ℕ) (hg : ∀ i,degree G i≤D) (nw : w.Nodup) (hw : ∀ j,j∈w)
    (p : Pair t q G w n (2*k) x y) (eig : PositivePair t q G α h)
    (f : Config J → Config J → ℝ) (hf : ∀ i j,|f i j|≤1) :
    |report t q G w n (2*k) y f - joint (T t q G) α h f| ≤
      edgeError q D n (Fintype.card J) k := by
  obtain ⟨sp,sm,hb⟩ := calibration hq D n k
  have e := residual_bound ht lt hq hc D hg nw hw p eig sp sm
  have ee : Accurate (report t q G w n (2*k) y) (transition (T t q G) α h)
      (coeff q D n*theta q D n^k) := fun g hg => (e g hg).trans hb
  have b := edge_accuracy (law_report ht lt hq p) (genuine ht lt hq hc eig) ee f hf
  rw [joint_value eig,div_div_eq_mul_div,div_one] at b
  exact b.trans_eq (by unfold edgeError; ring)

theorem error_limit (hq : 1≤q) (D n N : ℕ) :
    Tendsto (edgeError q D n N) atTop (𝓝 0) := by
  have a := theta_spec hq D n
  have z := tendsto_pow_atTop_nhds_zero_of_lt_one a.1.le a.2
  simpa only [mul_zero] using z.const_mul ((1+2*cover q N)*coeff q D n)

theorem all_edges (ht : 0<t) (lt : t<1) (hq : 1≤q) (hc : compatible q t)
    (D : ℕ) (hg : ∀ i,degree G i≤D) (nw : w.Nodup) (hw : ∀ j,j∈w) (n : ℕ) :
    ∃ α h, PositivePair t q G α h ∧
    ∃ x y : ℕ → ℝ, (∀ k, Pair t q G w n (2*k) (x k) (y k)) ∧
    ∀ f : Config J → Config J → ℝ, (∀ i j,|f i j|≤1) →
      Tendsto (fun k => report t q G w n (2*k) (y k) f) atTop (𝓝 (joint (T t q G) α h f)) := by
  obtain ⟨α,h,eig⟩ := exists_pair t q ht lt (zero_lt_one.trans_le hq) G
  choose x y a using fun k => make_pair ht lt hq G hw n (2*k)
  refine ⟨α,h,eig,x,y,fun k => (a k).1,fun f hf => ?_⟩
  let c := joint (T t q G) α h f
  have g := error_limit hq D n (Fintype.card J)
  have lo : Tendsto (fun k => c-edgeError q D n (Fintype.card J) k) atTop (𝓝 c) := by
    simpa only [sub_zero] using g.const_sub c
  have hi : Tendsto (fun k => c+edgeError q D n (Fintype.card J) k) atTop (𝓝 c) := by
    simpa only [add_zero] using g.const_add c
  have b := fun k => abs_le.mp (read_edge ht lt hq hc D hg nw hw (a k).1 eig f hf)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le lo hi
    (fun k => by dsimp only [c]; linarith [(b k).1])
    (fun k => by dsimp only [c]; linarith [(b k).2])

#print axioms calibration
#print axioms read_edge
#print axioms error_limit
#print axioms all_edges
end Disjoint153
