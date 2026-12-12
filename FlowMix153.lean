import Flow153
open Finset Real Filter
open scoped BigOperators Topology
noncomputable section
namespace Disjoint153
variable {U : Type*} [Fintype U] {A : (U → U → ℝ) → ℝ}
variable {P : U → U → ℝ} {π : U → ℝ} {r d : ℝ}

def Accurate (A : (U → U → ℝ) → ℝ) (P : U → U → ℝ) (d : ℝ) :=
  ∀ f : U → U → ℝ, (∀ i j,|f i j|≤1) → |A f - leftLaw A (row P f)| ≤ d

theorem step_mix (a : FlowLaw A) (m : Mixing P π r) (e : Accurate A P d)
    {k : ℝ} (hk : ∀ g : U → ℝ, (∀ i,|g i|≤1) → |leftLaw A g-avg π g| ≤ k)
    (g : U → ℝ) (hg : ∀ i, |g i|≤1) :
    |leftLaw A g-avg π g| ≤ d + (1-r)*k := by
  obtain ⟨v,hv,eq,ev⟩ := m.recenter g hg
  have b := e (fun _ j => g j) (fun _ j => hg j)
  rw [←a.balance g] at b
  have val : leftLaw A (row P (fun _ j => g j)) = (1-r)*leftLaw A v+r*avg π g := by
    unfold leftLaw
    rw [show row P (fun _ j => g j)=(fun i => (1-r)*v i+r*avg π g) from funext ev]
    rw [a.add (fun i _ => (1-r)*v i) (fun _ _ => r*avg π g),
      a.scale (1-r) (fun i _ => v i),a.constant]
  change |leftLaw A g - _| ≤ _ at b
  rw [val] at b
  have c := hk v hv
  rw [eq] at c
  have p := mul_le_mul_of_nonneg_left c (sub_nonneg.mpr m.lt.le)
  rw [←abs_of_nonneg (sub_nonneg.mpr m.lt.le),←abs_mul] at p
  rw [abs_of_nonneg (sub_nonneg.mpr m.lt.le)] at p
  rcases abs_le.mp b with ⟨b₀,b₁⟩
  rcases abs_le.mp p with ⟨p₀,p₁⟩
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem single_accuracy (a : FlowLaw A) (m : Mixing P π r) (e : Accurate A P d)
    (g : U → ℝ) (hg : ∀ i, |g i|≤1) :
    |leftLaw A g-avg π g| ≤ d/r := by
  have b : 0≤d := (abs_nonneg _).trans
    (e (fun _ _ => 0) (by intro _ _; simp))
  have all (n : ℕ) (g : U → ℝ) (hg : ∀ i, |g i|≤1) :
      |leftLaw A g-avg π g| ≤ d/r + 2*(1-r)^n := by
    induction n generalizing g with
    | zero =>
      have l := a.bounded (fun i _ => g i) (fun i _ => hg i)
      have t := (avg_abs m.nonneg hg).trans_eq m.sum
      have c := div_nonneg b m.pos.le
      change |leftLaw A g|≤1 at l
      rw [pow_zero]
      exact (abs_sub _ _).trans (by linarith)
    | succ n ih =>
      apply (step_mix a m e ih g hg).trans_eq
      rw [pow_succ]
      have h := m.pos.ne'
      field_simp
      ring
  have p := tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr m.lt.le)
    (sub_lt_self 1 m.pos)
  have k : Tendsto (fun n : ℕ => d/r + 2*(1-r)^n) atTop (𝓝 (d/r)) := by
    simpa only [mul_zero,add_zero] using (p.const_mul 2).const_add (d/r)
  exact ge_of_tendsto' k (fun n => all n g hg)

theorem edge_accuracy (a : FlowLaw A) (m : Mixing P π r) (e : Accurate A P d)
    (f : U → U → ℝ) (hf : ∀ i j,|f i j|≤1) :
    |A f-avg π (row P f)| ≤ d+d/r := by
  have b := single_accuracy a m e _ (m.row_bound hf)
  exact (abs_sub_le _ _ _).trans (add_le_add (e f hf) b)

#print axioms step_mix
#print axioms single_accuracy
#print axioms edge_accuracy
end Disjoint153
