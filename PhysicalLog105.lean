import RecipTest105
namespace PhysicalLog105
open Filter RecipTest105 FreeState105 FieldRank105
open scoped Topology
noncomputable section

def measured (K : ℝ) (j : ℕ) := 100^j/
    (correlation K (stride K*j)/(Real.tanh K)^(stride K*j))

theorem moment (j : ℕ) (hj : 0<j) :
    Tendsto (fun K => measured K j) (𝓝[>] (0:ℝ)) (nhds (obs j)) := by
  let L := 𝓝[>] (0:ℝ)
  let k := fun K => stride K*j
  obtain ⟨hn,hu,hs,pos⟩ := Interval105.floor_data
  have ht : Tendsto (fun K => k K+1) L atTop := by
    apply tendsto_atTop_mono (f:=stride) _ hn
    intro K; exact (Nat.le_mul_of_pos_right _ hj).trans (Nat.le_succ _)
  have cv : Tendsto (fun K => ((k K+1:ℕ):ℝ)*Real.tanh K) L (nhds (j:ℝ)) := by
    convert (hs.mul_const (j:ℝ)).add hu using 1
    · funext K; dsimp [k,stride]; push_cast; ring
    · ring
  have phy := PhysicalScale105.scaling L k id (fun K => correlation K (k K)) j (j+1) ht hu cv
    (by filter_upwards [pos,cv.eventually (gt_mem_nhds (show (j:ℝ)<j+1 by linarith))] with z p h using ⟨p,h.le⟩)
    (by filter_upwards [self_mem_nhdsWithin (a:=(0:ℝ)) (s:=Set.Ioi 0)] with z h using exists_free z (le_of_lt h) _)
  have z := le_tsum (RealGram104.atoms (j:ℝ)) 0 (fun n _ => sq_nonneg _)
  have ge : (1:ℝ)≤mass j := by simpa [CutBessel104.atom,mass] using z
  have non : RealGram104.value j ≠ 0 := (sq_pos_of_pos (zero_lt_one.trans_le ge)).ne'
  exact tendsto_const_nhds.div phy non

theorem unique_shape (K A b q : ℝ) (A0 : A≠0) (q0 : q≠0)
    (formula : ∀ n : ℕ,0<n → correlation K n=A*q^n/((n:ℝ)+b))
    (n : ℕ) (idn : n=stride K) (hn : 0<n) :
    plus (measured K)=minus (measured K) := by
  let h := 100*((Real.tanh K)^n/q^n)
  have eq (j : ℕ) (hj : 0<j) :
      measured K j=(b/A+(n:ℝ)/A*(j:ℝ))*h^j := by
    rw [measured,←idn,formula _ (Nat.mul_pos hn hj)]
    simp only [Nat.cast_mul,pow_mul,h,mul_pow,div_pow]
    rw [div_div_eq_mul_div,div_div_eq_mul_div]
    field_simp [q0,A0] <;> ring
  simpa only [plus,minus,eq 1 (by decide),eq 2 (by decide),eq 3 (by decide),eq 4 (by decide),eq 5 (by decide)] using
    (show plus (measured K)=minus (measured K) from by
      simp only [plus,minus,eq 1 (by decide),eq 2 (by decide),eq 3 (by decide),eq 4 (by decide),eq 5 (by decide)]
      exact affine _ _ _)

theorem exclude : ∃ ε : ℝ,0<ε ∧ ∀ K,0<K → K<ε →
    ¬ ∃ A b q : ℝ,A≠0 ∧ q≠0 ∧ ∀ n : ℕ,0<n → correlation K n=A*q^n/((n:ℝ)+b) := by
  have a := moment 1 (by decide)
  have b := moment 2 (by decide)
  have c := moment 3 (by decide)
  have d := moment 4 (by decide)
  have e := moment 5 (by decide)
  have p := (a.mul c |>.mul e).add ((((b.const_mul 2).mul c).mul d))
  have m := (((a.mul d |>.mul d).add (e.mul b |>.mul b))).add (c.mul c |>.mul c)
  have bigger := m.eventually_lt p actual
  have large := (Interval105.floor_data.1).eventually (eventually_gt_atTop 0)
  obtain ⟨ε,he,h⟩ := mem_nhdsWithin_Ioi_iff_exists_Ioo_subset.mp (bigger.and large)
  refine ⟨ε,he,fun K hk heK hyp => ?_⟩
  obtain ⟨A,b,q,pa,pq,form⟩ := hyp
  have hm := h (show K∈Set.Ioo (0:ℝ) ε from ⟨hk,heK⟩)
  exact hm.1.ne (unique_shape K A b q pa pq form _ rfl hm.2).symm

end
end PhysicalLog105
#print axioms PhysicalLog105.exclude
