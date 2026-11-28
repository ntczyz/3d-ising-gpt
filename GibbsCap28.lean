import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
namespace GibbsCap28
open scoped BigOperators
variable {Ω : Type*} [Fintype Ω] [Nonempty Ω]

noncomputable def mass (w E F : Ω → ℝ) (s : ℝ) : ℝ := ∑ i, F i*(w i*Real.exp (s*E i))
noncomputable def avg (w E F : Ω → ℝ) (s : ℝ) := mass w E F s / mass w E (fun _ => 1) s
noncomputable def cov (w E F G : Ω → ℝ) (s : ℝ) :=
  avg w E (fun i => F i*G i) s - avg w E F s * avg w E G s

theorem pos_mass (w E : Ω → ℝ) (hw : ∀ i, 0<w i) (s : ℝ) :
    0<mass w E (fun _ => 1) s := by
  unfold mass
  exact Finset.sum_pos (fun i _ => by simpa using mul_pos (hw i) (Real.exp_pos _)) Finset.univ_nonempty

theorem dmass (w E F : Ω → ℝ) (s : ℝ) :
    HasDerivAt (mass w E F) (mass w E (fun i => F i*E i) s) s := by
  unfold mass
  apply HasDerivAt.sum
  intro i _
  convert (((((hasDerivAt_id s).mul_const (E i)).exp).const_mul (w i)).const_mul (F i)) using 1; simp; ring

theorem davg (w E F : Ω → ℝ) (hw : ∀ i, 0<w i) (s : ℝ) :
    HasDerivAt (avg w E F) (cov w E F E s) s := by
  have hz := (pos_mass w E hw s).ne'
  have h := (dmass w E F s).div (dmass w E (fun _ => 1) s) hz
  simp only [one_mul] at h
  convert h using 1
  unfold cov avg
  field_simp [hz]; ring

variable {I : Type*}
theorem avg_sum (w E : Ω → ℝ) (S : Finset I) (B : I → Ω → ℝ) (s : ℝ) :
    avg w E (fun i => ∑ j ∈ S, B j i) s = ∑ j ∈ S, avg w E (B j) s := by
  unfold avg mass
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  rw [Finset.sum_div]

theorem cov_sum (w E F : Ω → ℝ) (S : Finset I) (B : I → Ω → ℝ) (s : ℝ) :
    cov w E F (fun i => ∑ j ∈ S, B j i) s = ∑ j ∈ S, cov w E F (B j) s := by
  unfold cov
  simp_rw [Finset.mul_sum]
  rw [avg_sum, avg_sum, Finset.mul_sum, Finset.sum_sub_distrib]

theorem endpoints (w F : Ω → ℝ) (S : Finset I) (B : I → Ω → ℝ)
    (hw : ∀ i, 0<w i) (L : ℝ)
    (hb : ∀ s ∈ Set.Ico (0:ℝ) 1,
      |∑ j ∈ S, cov w (fun i => ∑ k ∈ S, B k i) F (B j) s| ≤ L) :
    |avg w (fun i => ∑ k ∈ S, B k i) F 1 -
     avg w (fun i => ∑ k ∈ S, B k i) F 0| ≤ L := by
  let E := fun i => ∑ k ∈ S, B k i
  apply norm_image_sub_le_of_norm_deriv_le_segment_01' (f' := fun s => ∑ j ∈ S, cov w E F (B j) s)
  · intro s _
    have h := davg w E F hw s
    change HasDerivAt (avg w E F) (cov w E F (fun i => ∑ j ∈ S, B j i) s) s at h
    rw [cov_sum] at h
    exact h.hasDerivWithinAt
  · exact hb
theorem endpoints_by_bond (w F : Ω → ℝ) (S : Finset I) (B : I → Ω → ℝ)
    (hw : ∀ i, 0<w i) (K : ℝ) (bound : I → ℝ)
    (hb : ∀ s ∈ Set.Ico (0:ℝ) 1, ∀ j ∈ S,
      |cov w (fun i => ∑ l ∈ S, B l i) F (B j) s| ≤ K*bound j) :
    |avg w (fun i => ∑ j ∈ S, B j i) F 1 -
     avg w (fun i => ∑ j ∈ S, B j i) F 0| ≤ K*∑ j ∈ S, bound j := by
  apply endpoints w F S B hw
  intro s hs
  rw [Finset.mul_sum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (hb s hs))

theorem cap_budget (w F : Ω → ℝ) (S : Finset I) (B : I → Ω → ℝ)
    (hw : ∀ i, 0<w i) (k L : ℝ) (hk : 0≤k) (hL : 0≤L)
    (response : ∀ s ∈ Set.Ico (0:ℝ) 1, ∀ j ∈ S,
      ∃ a b f g : ℝ, a≤L ∧ 0≤b ∧ b≤L ∧ f≤L ∧ 0≤g ∧ g≤L ∧
        |cov w (fun i => ∑ l ∈ S, B l i) F (B j) s| ≤ k*(a*b+f*g)) :
    |avg w (fun i => ∑ j ∈ S, B j i) F 1 -
     avg w (fun i => ∑ j ∈ S, B j i) F 0| ≤ S.card*(2*k*L^2) := by
  apply endpoints w F S B hw
  intro s hs
  calc
    _ ≤ ∑ j ∈ S, |cov w (fun i => ∑ l ∈ S, B l i) F (B j) s| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j ∈ S, 2*k*L^2 := by
      apply Finset.sum_le_sum
      intro j hj
      obtain ⟨a,b,f,g,ha,hb,hb',hf,hg,hg',h⟩ := response s hs j hj
      apply h.trans
      have h' := add_le_add (mul_le_mul ha hb' hb hL) (mul_le_mul hf hg' hg hL)
      calc
        _ ≤ k*(L*L+L*L) := mul_le_mul_of_nonneg_left h' hk
        _ = _ := by ring
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul]

-- Real nearest-neighbour Ising inputs. Keys may be indexed in any order.
def pair {V : Type*} (edge : V × V) (spin : V → Bool) : ℝ :=
  if spin edge.1 = spin edge.2 then 1 else -1

noncomputable def gibbsWeight {V A : Type*} (edges : Finset A)
    (ends : A → V × V) (J : A → ℝ) (spin : V → Bool) : ℝ :=
  Real.exp (∑ j ∈ edges, J j * pair (ends j) spin)

theorem weight_pos {V A : Type*} (edges : Finset A)
    (ends : A → V × V) (J : A → ℝ) (spin : V → Bool) :
    0 < gibbsWeight edges ends J spin := Real.exp_pos _
theorem dlogZ (w E : Ω → ℝ) (hw : ∀ i, 0<w i) (s : ℝ) :
    HasDerivAt (fun x => Real.log (mass w E (fun _ => 1) x)) (avg w E E s) s := by
  have h := (dmass w E (fun _ => 1) s).log (pos_mass w E hw s).ne'
  simpa only [one_mul,avg] using h

theorem avg_scale (w E F : Ω → ℝ) (s c : ℝ) :
    avg w E (fun i => c * F i) s = c * avg w E F s := by
  unfold avg mass
  simp_rw [mul_assoc,← Finset.mul_sum]
  ring

theorem cov_scale (w E F G : Ω → ℝ) (s K : ℝ) :
    cov w E F (fun i => K*G i) s = K*cov w E F G s := by
  unfold cov
  simp_rw [mul_left_comm (F _) K, avg_scale]
  ring

theorem ising_cap {V A : Type*} [Fintype V] [DecidableEq V]
    (base : Finset A) (ends : A → V × V) (J : A → ℝ)
    (S : Finset I) (edge : I → V × V) (target : V × V)
    (K : ℝ) (hK : 0≤K) (envelope : I → ℝ)
    (hb : ∀ s ∈ Set.Ico (0:ℝ) 1, ∀ j ∈ S,
      |cov (gibbsWeight base ends J) (fun i => ∑ k ∈ S, K*pair (edge k) i)
        (pair target) (pair (edge j)) s| ≤ envelope j) :
    let w := gibbsWeight base ends J
    let E := fun i => ∑ j ∈ S, K*pair (edge j) i
    |avg w E (pair target) 1-avg w E (pair target) 0| ≤ K*∑ j ∈ S, envelope j := by
  apply endpoints_by_bond (gibbsWeight base ends J) (pair target) S
    (fun f i => K*pair (edge f) i) (weight_pos base ends J)
  intro s hs f hf
  rw [cov_scale,abs_mul,abs_of_nonneg hK]
  exact mul_le_mul_of_nonneg_left (hb s hs f hf) hK
end GibbsCap28




