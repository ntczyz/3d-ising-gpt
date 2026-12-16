import LebowitzPairs136
import GibbsCap28

namespace Response201
open GraphSources105 Finset
open scoped BigOperators
noncomputable section

variable {V I : Type*} [Fintype V] [DecidableEq V] [DecidableEq I]
variable (E : Finset I) (a b : I → V)
def energy (σ : V → Bool) := ∑ e ∈ E, chi (ends (a e) (b e)) σ
def obs (p : V → ℕ) := GibbsCap28.avg (fun _ => 1) (energy E a b) (chi p)
def pair (x y : V) := obs E a b (ends x y)
def resp (x y : V) (K : ℝ) := ∑ e ∈ E, GibbsCap28.cov (fun _ => 1) (energy E a b)
  (chi (ends x y)) (chi (ends (a e) (b e))) K

theorem physical (p : V → ℕ) (K : ℝ) :
    obs E a b p K = gibbs E a b K p / gibbs E a b K (fun _ => 0) := by
  have hz (σ : V → Bool) : chi (fun _ => 0) σ=1 := by simp [chi]
  simp only [obs,GibbsCap28.avg,GibbsCap28.mass,energy,gibbs,one_edge,hz,one_mul]

theorem bond_derivative (x y : V) (K : ℝ) :
    HasDerivAt (pair E a b x y) (resp E a b x y K) K := by
  have d := GibbsCap28.davg (fun _ => 1) (energy E a b) (chi (ends x y))
    (by intro σ;norm_num) K
  have h := GibbsCap28.cov_sum (fun _ => 1) (energy E a b) (chi (ends x y))
    E (fun e => chi (ends (a e) (b e))) K
  unfold energy at *
  rw [h] at d
  exact d

def squares (x : V) (K : ℝ) := ∑ e ∈ E,
  ((pair E a b x (a e) K)^2+(pair E a b x (b e) K)^2)

theorem response (x y : V) (K : ℝ) (hk : 0≤K) :
    2*resp E a b x y K ≤ squares E a b x K+squares E a b y K := by
  unfold resp squares
  rw [mul_sum,←sum_add_distrib]
  apply sum_le_sum
  intro e _
  have h := LebowitzPairs136.gibbs_four E a b x y (a e) (b e) K hk
  have eq : (fun σ => chi (ends x y) σ * chi (ends (a e) (b e)) σ) =
      chi (fun v => ends x y v+ends (a e) (b e) v) := by
    funext σ
    simp only [chi,pow_add,prod_mul_distrib]
  rw [GibbsCap28.cov,eq]
  change 2*(obs E a b (fun v => ends x y v+ends (a e) (b e) v) K -
    pair E a b x y K*pair E a b (a e) (b e) K)≤_
  have l := sq_nonneg (pair E a b x (a e) K - pair E a b y (b e) K)
  have r := sq_nonneg (pair E a b x (b e) K - pair E a b y (a e) K)
  simp only [pair,physical] at l r ⊢
  dsimp only at h
  linarith only [h,l,r]

#print axioms physical
#print axioms bond_derivative
#print axioms response
end
end Response201
