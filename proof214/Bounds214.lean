import Roots214
namespace Boundary214
open Kernel202 Filter Finset
open scoped Topology
noncomputable section

theorem radii (n : ℕ) (hn : 2 ≤ n) : 0 < 1-1/(n:ℝ) ∧ 1-1/(n:ℝ)<1 := by
  have a : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have p : 0 < (n:ℝ) := by linarith
  exact ⟨sub_pos.mpr ((div_lt_one p).mpr (by linarith)),sub_lt_self _ (by positivity)⟩

theorem publicB (u : ℕ → ℝ) (M : ℝ → ℝ) (h : realises u M) (n : ℕ) (hn : 2≤n) :
    0 ≤ meanB u n ∧ meanB u n ≤ 5/2*M (1-1/n) := by
  obtain ⟨p,q⟩ := radii n hn
  have near (d : ℝ) (hd : 0 < d) : 0 ≤ meanB u n ∧ meanB u n ≤ 5/2*(M (1-1/n)+d) := by
    obtain ⟨s,e,w⟩ := h n _ p q d hd
    have t := capB _ _ _ n hn s.unit s.pos
    rw [rootB _ _ _ _ e le_rfl] at t
    change _ ∧ _ ≤ 5/2*s.field _ at t
    exact ⟨t.1,by linarith only [t.2,(abs_le.mp w).2]⟩
  refine ⟨(near 1 (by norm_num)).1,?_⟩
  by_contra! j
  linarith only [(near ((meanB u n-5/2*M (1-1/n))/5) (by linarith)).2,j]

theorem publicJ (u : ℕ → ℝ) (M : ℝ → ℝ) (h : realises u M) (n : ℕ) (hn : 2≤n) :
    M (1-1/n) ≤ 4*window u n (1-1/n) ∧ window u n (1-1/n) ≤ 9/4*M (1-1/n) := by
  obtain ⟨p,q⟩ := radii n hn
  have near (d : ℝ) (hd : 0 < d) :
      M (1-1/n) ≤ 4*window u n (1-1/n)+d ∧ window u n (1-1/n) ≤ 9/4*(M (1-1/n)+d) := by
    obtain ⟨s,e,w⟩ := h n _ p q d hd
    have t := capR _ _ _ n _ s.pos s.unit p.le q (half_r n hn)
    rw [rootJ _ _ _ _ e le_rfl] at t
    change s.field (1-1/n) ≤ _ ∧ _ ≤ 9/4*s.field (1-1/n) at t
    constructor <;> linarith only [t,abs_le.mp w]
  constructor
  · by_contra! j
    linarith only [j,(near ((M (1-1/n)-4*window u n (1-1/n))/2) (by linarith)).1]
  · by_contra! j
    linarith only [j,(near ((window u n (1-1/n)-9/4*M (1-1/n))/5) (by linarith)).2]

theorem trivial_bound (u : ℕ → ℝ) (M : ℝ → ℝ) (h : realises u M)
    (cap : ∀ r : ℝ,0<r → r<1 → M r ≤ 1) (n : ℕ) : 0≤meanB u n ∧ meanB u n≤3 := by
  by_cases hn : 2≤n
  · have v := publicB u M h n hn
    have a := radii n hn
    exact ⟨v.1,by linarith only [v.2,cap _ a.1 a.2]⟩
  interval_cases n <;> norm_num [meanB,linearB]

theorem cappedGap (u : ℕ → ℝ) (M : ℝ → ℝ) (h : realises u M) (p : ℝ)
    (lim : Tendsto (upper u) atTop (𝓝 p)) (l : AntitoneOn M (Set.Ioo 0 1))
    (n : ℕ) (hn : 2 ≤ n) :
    0 ≤ upper u n-p ∧ upper u n-p ≤ 10*window u n (1-1/n)*mass n := by
  have a : 1 ≤ n := by omega
  have top : Tendsto (fun k : ℕ => n+k) atTop atTop :=
    tendsto_atTop_mono (fun k => Nat.le_add_left k n) tendsto_id
  have d : Tendsto (fun k => ∑ j ∈ range k,loss (meanB u) n j)
      atTop (𝓝 (upper u n-p)) := by
    simp_rw [endpoint _ _ (fromRoots _ _ h).2 n _ a]
    exact tendsto_const_nhds.sub (lim.comp top)
  apply certificate (meanB u) n a _ _ d (fun j => M (1-1/(j:ℝ)))
    (fun j => publicB u M h _ (by omega)) _ (publicJ u M h n hn).1
  intro m hm
  apply l (radii _ hn) (radii m (by omega))
  have v : (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  exact sub_le_sub_left (one_div_le_one_div_of_le v (by exact_mod_cast hm.le)) _

#print axioms radii
#print axioms publicB
#print axioms publicJ
#print axioms trivial_bound
#print axioms cappedGap
end
end Boundary214
