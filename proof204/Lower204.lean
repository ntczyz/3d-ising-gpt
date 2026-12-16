import Gauge204

namespace Rim204
open MovingPole148 PowerSeries Temp186
open scoped BigOperators
noncomputable section
variable {F I : Type*} [Field F]

abbrev Rows (F : Type*) [Field F] := PowerSeries (Polynomial F)
def quadratic (f : Rows F) := ∀ n, 4*(coeff _ n f).natDegree ≤ n^2

variable [Fintype I] [DecidableEq I]

/-- For a polynomial relation, each fixed deficit in the initial gradient
    applied to row 2r vanishes eventually. Its threshold may depend on k. -/
theorem large_row (f : I → Rows F) (hf : ∀ i, quadratic (f i))
    (p : Temp186.Relation (Polynomial F) I) (hb : bounded (gauge F) p)
    (rel : ev f p = 0) (d k : ℕ)
    (lo : ∀ i, ∀ m < d, coeff _ m (grad f p i) = 0) :
    ∃ N : ℕ, ∀ r ≥ N,
      (∑ i, coeff _ d (grad f p i)*coeff _ (2*r) (f i)).coeff (r^2-k) = 0 := by
  have jets : jetBound (gauge F) weight f := by
    intro i
    refine ⟨1,0,one_pos,fun n => ?_⟩
    simpa only [pow_zero,one_mul] using degree_gauge _ (hf i n)
  obtain ⟨C,D,hC,rest⟩ := remainder squareMoment jets p hb
  obtain ⟨N,hN⟩ := gap C hC D d k
  refine ⟨N+d+k+2,fun r hr => ?_⟩
  let t := 2*r-1
  have he : t+1 = 2*r := by dsimp [t]; omega
  have bound := rest t (d+(t+1)) (by omega)
  have eqn := first_pole_equation p f (fun i => tail (f i) (t+1)) (t+1) d
    (by omega) rel lo
  simp only [tail,coeff_mk,add_zero] at eqn
  have lhs := congrArg (gauge F).w (eq_neg_of_add_eq_zero_left eqn)
  rw [(gauge F).neg] at lhs
  change (gauge F).w (coeff _ _ (ev (fun i => cut (f i) t) p)) = _ at lhs
  rw [lhs,Growth148.cap,min_eq_left (by omega),show d+(t+1)-t=d+1 by omega,he] at bound
  let P := ∑ i, coeff _ d (grad f p i)*coeff _ (2*r) (f i)
  change mass P ≤ _ at bound
  have ht : (t:ℝ) + 1 = 2*(r:ℝ) := by exact_mod_cast he
  have ht' : (t:ℝ) = 2*(r:ℝ)-1 := by linarith
  rw [ht,weight,weight,ht',Nat.cast_add,Nat.cast_one,← mul_assoc] at bound
  have small := bound.trans_lt (hN r (by omega))
  change P.coeff _ = 0
  by_contra live
  have hp : P ≠ 0 := by intro h; exact live (by simp [h])
  rw [mass,if_neg hp, Real.exp_lt_exp] at small
  have hk : k ≤ r^2 := by have := Nat.le_self_pow (by decide : 2 ≠ 0) r; omega
  have le : ((r^2-k:ℕ):ℝ) ≤ P.natDegree :=
    Nat.cast_le.mpr (Polynomial.le_natDegree_of_ne_zero live)
  rw [Nat.cast_sub hk, Nat.cast_pow] at le
  linarith

#print axioms large_row
end
end Rim204
