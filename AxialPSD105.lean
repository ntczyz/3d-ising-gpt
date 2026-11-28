import Translate105
namespace AxialPSD105
open CubicMirror105 CubicSquare105 Translate105
open Sparse57 (Point)
open Incident102 (sign)
open FreeState105 HankelTail105 Filter BigOperators
noncomputable section

theorem rearrange {X : Type*} [Fintype X] (r : ℕ) (a : Fin r → ℝ)
    (w : X → ℝ) (lo hi : Fin r → X → ℝ) :
    (∑ i,a i*∑ j,a j*((∑ σ,lo j σ*hi i σ*w σ)/(∑ σ,w σ))) =
    (∑ σ,(∑ i,a i*hi i σ)*(∑ j,a j*lo j σ)*w σ)/(∑ σ,w σ) := by
  simp only [←mul_div_assoc,←Finset.sum_div,Finset.mul_sum]
  congr 1
  simp only [Finset.sum_mul,Finset.mul_sum]
  have rev (t : Fin r → Fin r → X → ℝ) :
      (∑ i,∑ j,∑ x,t i j x)=∑ x,∑ j,∑ i,t i j x := by
    calc
      _=∑ j,∑ i,∑ x,t i j x := Finset.sum_comm
      _=∑ j,∑ x,∑ i,t i j x := Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
      _=_ := Finset.sum_comm
  rw [rev]
  apply Finset.sum_congr rfl
  intro σ _
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  ring
theorem finite_psd (D : Finset Point) (r : ℕ) (k : Fin r → ℕ) (a : Fin r → ℝ) (K : ℝ)
    (hz : point 0∈symmetric D) (has : ∀ i,point (k i)∈symmetric D) :
    0 ≤ ∑ i,a i*∑ j,a j*entry (symmetric D) (k j) (k i) K := by
  let o : Site D := ⟨point 0,hz⟩
  let v : Fin r → Site D := fun i => ⟨point (k i),has i⟩
  let p : Fin r → Boundary D ⊕ Interior D := fun i => halfAddr (v i) (Int.natCast_nonneg _)
  let lo := fun i (σ : Site D → Bool) => sign (σ (mirrorSite (v i)))
  let hi := fun i (σ : Site D → Bool) => sign (σ (v i))
  let w := weight (symmetric D) o K
  have same (i j : Fin r) : entry (symmetric D) (k j) (k i) K = (∑ σ,lo j σ*hi i σ*w σ)/(∑ σ,w σ) := by
    have neg : point (-(k j:ℤ))∈symmetric D := (invariant D _).2 (has j)
    simp only [entry,dif_pos hz,dif_pos neg,dif_pos (has i)]; rfl
  simp only [same,rearrange]
  apply div_nonneg _ (Finset.sum_nonneg (fun _ _ => (Real.exp_pos _).le))
  let A := fun σ : (Boundary D ⊕ Interior D) → Bool => ∑ i,a i*sign (σ (p i))
  have refl := reflection_positive D o K A
  simpa only [A,Function.comp_apply,p,right_is_mirror,half_loc,hi,lo,w,weight,extension,CubicMirror105.pair] using refl

theorem physical (K : ℝ) (hk : 0≤K) : PSD (correlation K) := by
  intro r k a
  let sumD := fun D : Finset Point => ∑ i,a i*∑ j,a j*entry (symmetric D) (k j) (k i) K
  have limit : Tendsto sumD atTop (nhds (form (correlation K) k a)) := by
    apply tendsto_finset_sum
    intro i _
    apply Filter.Tendsto.const_mul
    apply tendsto_finset_sum
    intro j _
    exact (symmetric_limit (k j) (k i) K hk).const_mul _
  apply le_of_tendsto_of_tendsto tendsto_const_nhds limit
  let S := insert (point 0) (Finset.univ.image (fun i => point (k i)))
  filter_upwards [eventually_ge_atTop S] with D h
  apply finite_psd
  · exact contains D (h (Finset.mem_insert_self _ _))
  · intro i
    exact contains D (h (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i))))

theorem exclude (r : ℕ) : ∃ ε : ℝ,0<ε ∧ ∀ K,0<K → K<ε →
    ¬∃ (B : ℕ) (c : Fin (r+1) → ℝ),∀ n,B≤n → correlation K (n+(r+1))=
      ∑ i,c i*correlation K (n+i.val) := by
  obtain ⟨ε,hε,ob⟩ := physical_if_psd r
  exact ⟨ε,hε,fun K hk he => ob K hk he (physical K hk.le)⟩

theorem over_fields (r : ℕ) : ∃ ε : ℝ,0<ε ∧ ∀ K,0<K → K<ε →
    ∀ (F : Type*) [Field F] [Algebra ℝ F],
    ¬∃ (B : ℕ) (c : Fin (r+1) → F),∀ n,B≤n →
      algebraMap ℝ F (correlation K (n+(r+1)))=∑ i,c i*algebraMap ℝ F (correlation K (n+i.val)) := by
  obtain ⟨ε,hε,obs⟩ := exclude r
  refine ⟨ε,hε,fun K hk he F _ _ h => ?_⟩
  obtain ⟨B,c,rec⟩ := h
  let m := Algebra.linearMap ℝ F
  obtain ⟨L,hl⟩ := m.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr (algebraMap ℝ F).injective)
  have section' (x : ℝ) : L (algebraMap ℝ F x)=x := LinearMap.congr_fun hl x
  have prod (x : ℝ) (y : F) : L (y*algebraMap ℝ F x)=L y*x := by
    rw [mul_comm,←Algebra.smul_def,map_smul,smul_eq_mul,mul_comm]
  apply obs K hk he
  refine ⟨B,fun i => L (c i),fun n hn => ?_⟩
  simpa only [section',map_sum,prod] using congrArg L (rec n hn)

end
end AxialPSD105
#print axioms AxialPSD105.over_fields


