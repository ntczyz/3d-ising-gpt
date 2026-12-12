import Read153
import Bridge153Response
open Finset Mirror150 Tile148 Return150 PrefixRoot152 Real IsingPair150 Fold151Rank Filter
open Bridge153 (order ratio)
open Pauli149 (Mat plus compatible T)
open scoped Matrix BigOperators Topology
noncomputable section
namespace Disjoint153
variable {J : Type*} [Fintype J] [DecidableEq J]
variable {x y t q α : ℝ} {G : Finset (J × J)}
variable {h : Config J → ℝ} {w : List J} {n k : ℕ}

theorem coeff_pos (hq : 1≤q) (D n : ℕ) : 0<coeff q D n := by
  have a := (factor_spec q D (zero_lt_one.trans_le hq)).1
  have l : 1 ≤ loss (q^(D+2)) (n+1) := (loss_spec _ _).elim le_of_lt (fun k => k.1.le)
  unfold coeff
  linarith [(Words152.ratio_range a l).1]

theorem slope_exists (hq : 1≤q) (D n : ℕ) : ∃ b : ℕ, q^4*theta q D n^b ≤ 1 := by
  have t := theta_spec hq D n
  have p := (tendsto_pow_atTop_nhds_zero_of_lt_one t.1.le t.2).const_mul (q^4)
  rw [mul_zero] at p
  exact (p.eventually (gt_mem_nhds zero_lt_one)).exists.imp fun _ h => h.le

theorem reduce_error (hq : 1≤q) (D n : ℕ) {b : ℕ} (hb : q^4*theta q D n^b ≤ 1)
    (N k : ℕ) :
    edgeError q D n N (b*N+k) ≤ 3*coeff q D n*theta q D n^k := by
  have eq : cover q N=(q^4)^N := by
    simp only [cover,←pow_mul]
    rw [show 2*N*2=4*N by ring]
  have p := theta_spec hq D n
  have g : cover q N*theta q D n^(b*N)≤1 := by
    rw [eq,pow_mul,←mul_pow]
    exact pow_le_one _ (mul_nonneg (by positivity) (pow_nonneg p.1.le _)) hb
  have h : (1+2*cover q N)*theta q D n^(b*N)≤3 := by
    nlinarith only [g,pow_le_one (b*N) p.1.le p.2.le]
  rw [edgeError,pow_add]
  convert mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right h (coeff_pos hq D n).le) (pow_nonneg p.1.le k) using 1
  ring

theorem uniform_edge (ht : 0<t) (lt : t<1) (hq : 1≤q) (hc : compatible q t)
    (D : ℕ) (hg : ∀ i,degree G i≤D) (nw : w.Nodup) (hw : ∀ j,j∈w)
    {b : ℕ} (hb : q^4*theta q D n^b ≤ 1)
    (p : Pair t q G w n (2*(b*Fintype.card J+k)) x y) (eig : PositivePair t q G α h)
    (f : Config J → Config J → ℝ) (hf : ∀ i j,|f i j|≤1) :
    |ratio (n+2) (2*(b*Fintype.card J+k)) t (T t q G) y w f - joint (T t q G) α h f| ≤
      3*coeff q D n*theta q D n^k := by
  have a := (read_edge ht lt hq hc D hg nw hw p eig f hf).trans (reduce_error hq D n hb _ _)
  rw [←(Bridge153.pair_response ht lt hq p).2 0 f]
  exact a

#print axioms slope_exists
#print axioms reduce_error
#print axioms uniform_edge
end Disjoint153
