import Double105
import LebowitzPairs136

/-! A bound for the fourth connected tensor on an actual finite
zero-field ferromagnetic Ising graph, with coinciding sites allowed.
The lower inequality uses LebowitzPairs136. The upper inequality
comes from summing (1-q_x q_z)(1-q_y q_z) over the replica spins. -/
namespace Cross189
open GraphSources105 Double105
open scoped BigOperators
noncomputable section
variable {V I : Type*} [Fintype V] [DecidableEq V] [DecidableEq I]

theorem sector (E : Finset I) (a b : I → V) (K : ℝ) (p q : V → ℕ) :
    gibbs E a b K p * gibbs E a b K q =
    ∑ η : V → Bool, chi q η * gibbs (active E a b η) a b (2*K) (fun v => p v+q v) := by
  let f := fun (σ τ : V → Bool) => chi p σ*W E a b K σ*(chi q τ*W E a b K τ)
  calc
    _ = ∑ σ, ∑ τ, f σ τ := by
      simp only [f,← Finset.mul_sum,← Finset.sum_mul,gibbs,W]
    _ = ∑ η, ∑ σ, f σ (twist σ η) := by
      rw [Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ) (f:=fun η σ => f σ (twist σ η))]
      exact Finset.sum_congr rfl fun σ _ => (Equiv.sum_comp (twist σ) _).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro η _
      rw [gibbs,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro σ _
      change f σ (twist σ η) = _ * (_ * W _ _ _ _ σ)
      dsimp only [f]
      rw [←duplicate,chi_twist,chi_mul]
      ring

theorem local_pos (x y z : V) (q : V → Bool) :
    0 ≤ 1+chi (ends x y) q-chi (ends x z) q-chi (ends y z) q := by
  rw [one_edge,one_edge,one_edge]
  cases q x <;> cases q y <;> cases q z <;> norm_num [Incident102.sign]

theorem sharpen (E : Finset I) (a b : I → V) (K : ℝ) (hk : 0≤K) (x y z w : V) :
    gibbs E a b K (ends y w)*gibbs E a b K (ends x z) +
    gibbs E a b K (ends x w)*gibbs E a b K (ends y z)
    ≤ gibbs E a b K (fun v => ends x y v+ends z w v)*gibbs E a b K (fun _ => 0) +
        gibbs E a b K (ends z w)*gibbs E a b K (ends x y) := by
  let four := fun v => ends x y v+ends z w v
  have wa : (fun v => ends z w v+ends x y v)=four := by funext v; dsimp [four]; omega
  have wb : (fun v => ends y w v+ends x z v)=four := by funext v; simp only [four,ends]; omega
  have wc : (fun v => ends x w v+ends y z v)=four := by funext v; simp only [four,ends]; omega
  simp only [sector,wa,wb,wc,add_zero,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro η _
  have vac : chi (fun _ : V => 0) η=1 := by simp [chi]
  rw [vac]
  have pos := positive (active E a b η) a b (2*K) four (by linarith)
  have h := mul_nonneg (local_pos x y z η) pos
  dsimp [four] at *
  linarith only [h]

def spin (E : Finset I) (a b : I → V) (K : ℝ) (p : V → ℕ) :=
  gibbs E a b K p/gibbs E a b K (fun _ => 0)
def J (E : Finset I) (a b : I → V) (K : ℝ) (x y z w : V) :=
  let g := spin E a b K
  (g (ends z w)*g (ends x y)+g (ends y w)*g (ends x z)+g (ends x w)*g (ends y z)-
   g (fun v => ends x y v+ends z w v))/2

theorem physical (E : Finset I) (a b : I → V) (K : ℝ) (hk : 0≤K) (x y z w : V) :
    0 ≤ J E a b K x y z w ∧
    J E a b K x y z w ≤ spin E a b K (ends z w)*spin E a b K (ends x y) := by
  have lower := LebowitzPairs136.gibbs_four E a b x y z w K hk
  have den : 0<gibbs E a b K (fun _ => 0) := by
    simp only [gibbs,chi,pow_zero,Finset.prod_const_one,one_mul]
    exact Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty
  have upper := div_le_div_of_nonneg_right (sharpen E a b K hk x y z w) (mul_pos den den).le
  rw [add_div,add_div,mul_div_mul_right _ _ den.ne'] at upper
  dsimp only [J,spin] at *
  rw [mul_comm (gibbs E a b K (ends y z) / _) (gibbs E a b K (ends x w) / _)] at lower
  simp only [div_mul_div_comm] at *
  constructor <;> linarith only [lower,upper]

#print axioms sector
#print axioms sharpen
#print axioms physical
end
end Cross189
