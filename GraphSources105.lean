import Incident102
import Mathlib.Algebra.BigOperators.Ring
import Mathlib.Data.Fintype.Pi

namespace GraphSources105
open BigOperators Finset
noncomputable section
variable {V I : Type*} [Fintype V] [DecidableEq V] [DecidableEq I]

def ends (a b v : V) := (if v=a then 1 else 0 : ℕ)+(if v=b then 1 else 0)
def deg (a b : I → V) (H : Finset I) (v : V) := H.sum (fun e => ends (a e) (b e) v)
def chi (d : V → ℕ) (σ : V → Bool) := ∏ v, Incident102.sign (σ v)^d v

theorem one_edge (a b : V) (σ : V → Bool) :
    chi (ends a b) σ = Incident102.sign (σ a)*Incident102.sign (σ b) := by
  simp only [chi,ends,pow_add,Finset.prod_mul_distrib]
  simp [apply_ite]

theorem edges (a b : I → V) (H : Finset I) (σ : V → Bool) :
    H.prod (fun e => Incident102.sign (σ (a e))*Incident102.sign (σ (b e))) =
      chi (deg a b H) σ := by
  simp_rw [←one_edge]
  unfold chi deg
  rw [Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro v _
  rw [Finset.prod_pow_eq_pow_sum]

theorem average (d : V → ℕ) :
    ∑ σ : V → Bool,chi d σ =
      if ∀ v,Even (d v) then (2:ℝ)^Fintype.card V else 0 := by
  unfold chi
  have prod := Finset.prod_univ_sum (fun _ : V => (Finset.univ : Finset Bool))
    (fun v b => Incident102.sign b^d v)
  simp only [Fintype.piFinset_univ] at prod
  rw [←prod]
  have localSum (v : V) : ∑ b : Bool, Incident102.sign b ^ d v =
      if Even (d v) then 2 else 0 := by
    rw [Fintype.sum_bool]
    by_cases h : Even (d v)
    · simp [Incident102.sign,h,h.neg_one_pow]; norm_num
    · have odd := Nat.odd_iff_not_even.mpr h
      simp [Incident102.sign,h,odd.neg_one_pow]
  simp_rw [localSum]
  split_ifs with h
  · simp [h]
  · push_neg at h
    obtain ⟨v,hv⟩ := h
    exact Finset.prod_eq_zero (Finset.mem_univ v) (if_neg hv)

def raw (E : Finset I) (a b : I → V) (u : ℝ) (τ : V → ℕ) :=
  ∑ σ : V → Bool,chi τ σ * E.prod (fun e =>
    u*(Incident102.sign (σ (a e))*Incident102.sign (σ (b e))) + 1)

def source (E : Finset I) (a b : I → V) (u : ℝ) (τ : V → ℕ) :=
  E.powerset.sum (fun H => if ∀ v,Even (τ v+deg a b H v) then u^H.card else 0)

theorem expansion (E : Finset I) (a b : I → V) (u : ℝ) (τ : V → ℕ) :
    raw E a b u τ = (2:ℝ)^Fintype.card V * source E a b u τ := by
  unfold raw source
  simp only [Finset.prod_add,Finset.prod_const_one,mul_one,Finset.prod_mul_distrib,
    Finset.prod_const,edges,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro H _
  have eq (σ : V → Bool) :
      chi τ σ*(u^H.card*chi (deg a b H) σ) =
        u^H.card*chi (fun v => τ v+deg a b H v) σ := by
    simp only [chi,pow_add,Finset.prod_mul_distrib]; ring
  simp_rw [←Finset.prod_mul_distrib,edges]
  simp only [eq,←Finset.mul_sum,average]
  split_ifs <;> ring

def gibbs (E : Finset I) (a b : I → V) (K : ℝ) (τ : V → ℕ) :=
  ∑ σ : V → Bool,chi τ σ * Real.exp (K*E.sum (fun e =>
    Incident102.sign (σ (a e))*Incident102.sign (σ (b e))))

theorem physical_bond (K : ℝ) (a b : Bool) :
    Real.exp (K*(Incident102.sign a*Incident102.sign b))=
      Real.cosh K*(Real.tanh K*(Incident102.sign a*Incident102.sign b)+1) := by
  rw [Real.tanh_eq_sinh_div_cosh]
  have pos := (Real.cosh_pos K).ne'
  cases a <;> cases b <;> simp [Incident102.sign] <;>
    field_simp [pos] <;> rw [Real.cosh_eq,Real.sinh_eq] <;> ring

theorem gibbs_source (E : Finset I) (a b : I → V) (K : ℝ) (τ : V → ℕ) :
    gibbs E a b K τ =
      (Real.cosh K^E.card*2^Fintype.card V)*source E a b (Real.tanh K) τ := by
  rw [mul_assoc,←expansion]
  unfold gibbs raw
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  rw [Finset.mul_sum,Real.exp_sum]
  simp only [physical_bond,Finset.prod_mul_distrib,Finset.prod_const]
  ring

theorem exact_correlation (E : Finset I) (a b : I → V) (K : ℝ) (τ : V → ℕ) :
    gibbs E a b K τ/gibbs E a b K (fun _ => 0) =
      source E a b (Real.tanh K) τ/source E a b (Real.tanh K) (fun _ => 0) := by
  simp only [gibbs_source]
  apply mul_div_mul_left
  positivity

theorem vacuum_ge_one (E : Finset I) (a b : I → V) (u : ℝ) (hu : 0≤u) :
    1 ≤ source E a b u (fun _ => 0) := by
  unfold source
  have x := Finset.single_le_sum
    (s:=E.powerset)
    (f:=fun H => if ∀ v,Even (0+deg a b H v) then u^H.card else 0)
    (fun i (_ : i∈E.powerset) => by dsimp only; split_ifs <;> positivity)
    (show (∅ : Finset I) ∈ E.powerset by simp)
  simpa [deg] using x

theorem two_point (E : Finset I) (a b : I → V) (K : ℝ) (x y : V) :
    (∑ σ : V → Bool, Incident102.sign (σ x)*Incident102.sign (σ y)*
       Real.exp (K*E.sum (fun e => Incident102.sign (σ (a e))*Incident102.sign (σ (b e))))) /
      (∑ σ : V → Bool,Real.exp (K*E.sum (fun e => Incident102.sign (σ (a e))*Incident102.sign (σ (b e))))) =
    source E a b (Real.tanh K) (ends x y)/source E a b (Real.tanh K) (fun _ => 0) := by
  have ch (σ : V → Bool) : chi (fun _ => 0) σ=1 := by simp [chi]
  simpa only [gibbs,one_edge,ch,one_mul] using exact_correlation E a b K (ends x y)

end
end GraphSources105





