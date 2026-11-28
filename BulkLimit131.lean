import InteriorBulk131
import Mathlib.Analysis.SpecificLimits.Basic

namespace BulkLimit131
open scoped BigOperators
open InteriorBulk131 JetDisk130 RectGas130 LexThermo130 CubicBranch130 Filter
noncomputable section
def rim (m l : ℕ) := by classical exact (sites l l l).filter (fun e => ¬Interior m l e)

private def miss (m l i : ℕ) := if i<m ∨ l<i+m+1 then (1:ℕ) else 0

theorem line_bound (m l : ℕ) :
    (∑ i∈Finset.range (l+1),miss m l i)≤2*m+1 := by
  let bad := (Finset.range (l+1)).filter (fun i => i<m ∨ l<i+m+1)
  have count : (∑ i∈Finset.range (l+1),miss m l i)=bad.card :=
    (Finset.card_filter _ _).symm
  rw [count]
  have sub : bad⊆Finset.range m ∪ (Finset.range (m+1)).image (l-·) := by
    intro i hi
    obtain ⟨h,small|big⟩:=Finset.mem_filter.mp hi
    · exact Finset.mem_union_left _ (Finset.mem_range.mpr small)
    · have hl:=Finset.mem_range.mp h
      exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨l-i,Finset.mem_range.mpr (by omega),by omega⟩)
  have h := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  have h2 := Finset.card_image_le (s:=Finset.range (m+1)) (f:=(l-·))
  rw [Finset.card_range] at h h2
  omega

theorem rim_bound (m l : ℕ) : (rim m l).card≤9*(2*m+1)*(l+1)^2 := by
  classical
  unfold rim
  rw [Finset.card_filter,EvenWall130.sum_sites]
  let f := fun i j k : ℕ => miss m l i+miss m l j+miss m l k
  have dom (i j k : ℕ) : (if ¬(margin m l i ∧ margin m l j ∧ margin m l k) then 1 else 0)≤f i j k := by
    unfold margin; simp only [f,miss]; split_ifs <;> omega
  have box (n p q : ℕ) (hn : n≤l+1) (hp : p≤l+1) (hq : q≤l+1)
      (g : ℕ→ℕ→ℕ→ℕ) (h : ∀ i j k,g i j k≤f i j k) :
      (∑ i∈Finset.range n,∑ j∈Finset.range p,∑ k∈Finset.range q,g i j k)≤
        ∑ i∈Finset.range (l+1),∑ j∈Finset.range (l+1),∑ k∈Finset.range (l+1),f i j k := by
    apply (Finset.sum_le_sum _).trans (Finset.sum_le_sum_of_subset (Finset.range_subset.mpr hn))
    intro i _
    apply (Finset.sum_le_sum _).trans (Finset.sum_le_sum_of_subset (Finset.range_subset.mpr hp))
    intro j _
    exact (Finset.sum_le_sum (fun k _ => h i j k)).trans (Finset.sum_le_sum_of_subset (Finset.range_subset.mpr hq))
  let T := ∑ i∈Finset.range (l+1),∑ j∈Finset.range (l+1),∑ k∈Finset.range (l+1),f i j k
  have evalT : T=3*(l+1)^2*(∑ i∈Finset.range (l+1),miss m l i) := by
    simp only [T,f,Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_id,←Finset.mul_sum]
    ring
  have transfer (i j k : ℕ) (con : ℕ→ℕ→ℕ→Bond) (eq : RectMono130.lower (con i j k)=(i,j,k)) :
      (if ¬Interior m l (con i j k) then 1 else 0)≤f i j k := by
    by_cases h : margin m l i ∧ margin m l j ∧ margin m l k
    · simp [Interior,eq,h]
    · simpa [Interior,eq,h] using dom i j k
  have scale : 3*(l+1)^2*(∑ i∈Finset.range (l+1),miss m l i)≤3*(l+1)^2*(2*m+1) :=
    Nat.mul_le_mul_left _ (line_bound m l)
  apply (add_le_add (add_le_add (box l (l+1) (l+1) (by omega) le_rfl le_rfl _ (fun i j k => transfer i j k .x rfl))
    (box (l+1) l (l+1) le_rfl (by omega) le_rfl _ (fun i j k => transfer i j k .y rfl)))
    (box (l+1) (l+1) l le_rfl le_rfl (by omega) _ (fun i j k => transfer i j k .z rfl))).trans
  change T+T+T≤_
  rw [evalT]; nlinarith only [scale]

theorem sites_card (l : ℕ) : (sites l l l).card=3*l*(l+1)^2 := by
  have id:=EvenWall130.sum_sites l l l (fun _ => 1)
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_id,mul_one] at id
  rw [id]; ring

def bound (k : ℕ) := (2/25:ℝ)/radius^k
theorem point_bound {b : ℕ→ℝ} (h : LimitWall130.Budget b radius (2/25)) (k : ℕ) :
    |b k|≤bound k := by
  apply (le_div_iff (pow_pos (by norm_num : 0<radius) _)).mpr
  have s := (Finset.single_le_sum (fun j _ => mul_nonneg (norm_nonneg (b j))
    (pow_nonneg (by norm_num : 0≤radius) j)) (Finset.mem_range.mpr (Nat.lt_succ_self k))).trans (h (k+1))
  simpa only [Real.norm_eq_abs] using s

def total (l k : ℕ) (u : Finset Bond) := c (Pressure131.energy l l l u) k
def volume (l : ℕ) : ℝ := ((l:ℝ)+1)^3

theorem true_free (l k : ℕ) :
    total l k (sites l l l)=∑ e∈sites l l l,item l e k := by
  unfold total c
  rw [←Pressure131.total,map_sum]
  exact Finset.sum_congr rfl (fun e _ => IntegerWall130.coefficient_integer _ _ _ _)

theorem free_surface (k : ℕ) : ∃ M : ℝ,∀ l,
    |total l k (sites l l l)-volume l*(3*av k)|≤M*((l:ℝ)+1)^2 := by
  classical
  obtain ⟨m,deep⟩:=interior_jet k
  let B:=bound k
  have pos : 0≤B := by dsimp [B,bound]; positivity
  have a : |av k|≤B := point_bound (LimitWall130.budget_limit
    (LexStable130.stable_map stable (Int.cast (R:=ℝ))) (fun n => budget (boxes n))) k
  refine ⟨9*(2*(m:ℝ)+1)*(2*B)+3*B,?_⟩
  intro l
  let S:=sites l l l
  let R:=rim m l
  have reindex : total l k S-(S.card:ℝ)*av k = ∑ e∈R,(item l e k-av k) := by
    rw [true_free]
    have const : (S.card:ℝ)*av k=∑ _∈S,av k := by simp
    rw [const,←Finset.sum_sub_distrib]
    apply (Finset.sum_subset (s₁:=R) (s₂:=S) (Finset.filter_subset _ _) _).symm
    intro e he outside
    have good : Interior m l e := by
      by_contra bad
      exact outside (Finset.mem_filter.mpr ⟨he,bad⟩)
    rw [deep l e he good,sub_self]
  have surface : |total l k S-(S.card:ℝ)*av k|≤(R.card:ℝ)*(2*B) := by
    rw [reindex]
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    rw [show (R.card:ℝ)*(2*B)=∑ _∈R,2*B by simp]
    apply Finset.sum_le_sum
    intro e _
    have v : |item l e k|≤B := point_bound (budget ⟨l,l,l,e⟩) k
    exact (abs_sub _ _).trans (by linarith)
  have card : (S.card:ℝ)=3*l*((l:ℝ)+1)^2 := by exact_mod_cast sites_card l
  have split : total l k S-volume l*(3*av k)=
    (total l k S-(S.card:ℝ)*av k) + (-(3*((l:ℝ)+1)^2))*av k := by rw [card]; unfold volume; ring
  rw [split]
  apply (abs_add _ _).trans
  rw [abs_mul,abs_neg,abs_of_nonneg (by positivity : 0≤3*((l:ℝ)+1)^2)]
  have rimc : (R.card:ℝ)≤9*(2*m+1)*((l:ℝ)+1)^2 := by exact_mod_cast rim_bound m l
  nlinarith only [surface,mul_le_mul_of_nonneg_right rimc (by positivity : 0≤2*B),
    mul_le_mul_of_nonneg_left a (by positivity : 0≤3*((l:ℝ)+1)^2)]

theorem fixed_surface (k : ℕ) : ∃ M : ℝ,∀ l,
    |total l k (inside l l l)-volume l*(3*av k)|≤M*((l:ℝ)+1)^2 := by
  obtain ⟨M,hM⟩:=free_surface k
  refine ⟨M+k/radius^k,?_⟩
  intro l
  let f:=total l k (sites l l l)
  let g:=total l k (inside l l l)
  let A:=Pressure131.energy l l l (sites l l l)-Pressure131.energy l l l (inside l l l)
  have abs0 : |c A k| * radius^k ≤ N k radius A := Finset.single_le_sum
    (fun j _ => mul_nonneg (abs_nonneg (c A j)) (pow_nonneg (by norm_num : 0≤radius) j))
    (Finset.mem_range.mpr (Nat.lt_succ_self k))
  have eq : c A k=f-g := by simp [A,f,g,c,total]
  rw [eq] at abs0
  have bounded := abs0.trans (Pressure131.surface_energy k l)
  have rp : 0<radius^k := pow_pos (by norm_num) _
  have q := (le_div_iff rp).2 bounded
  change |g-volume l*(3*av k)|≤_
  rw [show g-volume l*(3*av k)=(g-f)+(f-volume l*(3*av k)) by ring]
  apply (abs_add _ _).trans
  rw [abs_sub_comm g f]
  calc
    _≤(k*((l:ℝ)+1)^2)/radius^k+M*((l:ℝ)+1)^2 := add_le_add q (hM l)
    _=_ := by ring

theorem fixed_limit (k : ℕ) :
    Tendsto (fun l => total l k (inside l l l)/volume l) atTop (nhds (3*av k)) := by
  obtain ⟨M,h⟩:=fixed_surface k
  have z : Tendsto (fun l : ℕ => M/((l:ℝ)+1)) atTop (nhds 0) := by
    simpa [Function.comp_def] using (tendsto_const_div_atTop_nhds_zero_nat M).comp (tendsto_add_atTop_nat 1)
  have small (l : ℕ) : |total l k (inside l l l)/volume l-3*av k|≤M/((l:ℝ)+1) := by
    have vol : 0<volume l := by dsimp [volume]; positivity
    have id : total l k (inside l l l)/volume l-3*av k=
        (total l k (inside l l l)-volume l*(3*av k))/volume l := by
      field_simp [vol.ne']
    rw [id,abs_div,abs_of_pos vol]
    apply (le_div_iff (by positivity : 0<(l:ℝ)+1)).2
    rw [div_mul_eq_mul_div,div_le_iff vol]
    have m := mul_le_mul_of_nonneg_right (h l) (by positivity : 0≤(l:ℝ)+1)
    simpa only [volume,pow_succ,mul_assoc,mul_comm,mul_left_comm,one_mul] using m
  have ll := (tendsto_const_nhds (x:=3*av k)).sub z
  have rr := (tendsto_const_nhds (x:=3*av k)).add z
  rw [sub_zero] at ll
  rw [add_zero] at rr
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' ll rr
  · exact eventually_of_forall (fun l => by linarith only [(abs_le.mp (small l)).1])
  · exact eventually_of_forall (fun l => by linarith only [(abs_le.mp (small l)).2])

end
end BulkLimit131

