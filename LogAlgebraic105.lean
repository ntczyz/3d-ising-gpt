import Radial105
namespace LogAlgebraic105
open Filter BigOperators
noncomputable section

abbrev Mon := ℕ × ℕ
def leading (S : Finset Mon) (i j : ℕ) :=
  (i,j)∈S ∧ ∀ p∈S,i≤p.1 ∧ (p.1=i → p.2≤j)

theorem pivot (S : Finset Mon) (ne : S.Nonempty) : ∃ i j,leading S i j := by
  let I := S.image Prod.fst
  let i := I.min' (ne.image _)
  have hi : i∈I := Finset.min'_mem _ _
  obtain ⟨p,hp,eq⟩ := Finset.mem_image.mp hi
  let R := S.filter (fun q => q.1=i)
  have hr : R.Nonempty := ⟨p,Finset.mem_filter.mpr ⟨hp,eq⟩⟩
  let J := R.image Prod.snd
  let j := J.max' (hr.image _)
  obtain ⟨v,hv,e⟩ := Finset.mem_image.mp (show j∈J from Finset.max'_mem _ _)
  have vs := Finset.mem_filter.mp hv
  refine ⟨i,j,?_,fun q hq => ⟨Finset.min'_le _ _ (Finset.mem_image_of_mem _ hq),fun qq =>
    Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hq,qq⟩))⟩⟩
  simpa [←vs.2,←e] using vs.1

def unitTerm (y : ℝ → ℝ) (i j : ℕ) (p : Mon) (t : ℝ) :=
  Real.exp (-t)^(p.1-i)*(y t)^p.2/(y t)^j

theorem smaller (y : ℝ → ℝ) (grow : Tendsto y atTop atTop)
    (slow : ∀ k : ℕ,Tendsto (fun t => Real.exp (-t)*(y t)^k) atTop (nhds 0))
    (i j : ℕ) (p : Mon) (hpp : i≤p.1) (lt : p.1=i → p.2<j) :
    Tendsto (unitTerm y i j p) atTop (nhds 0) := by
  have event := grow.eventually (eventually_ge_atTop (1:ℝ))
  by_cases eq : p.1=i
  · have l := lt eq
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds (x:=(0:ℝ))) (tendsto_inv_atTop_zero.comp grow)
    · filter_upwards [event] with t h
      dsimp [unitTerm]; positivity
    · filter_upwards [event] with t h
      have hy : 0<y t := by linarith
      simp only [unitTerm,eq,Nat.sub_self,pow_zero,one_mul]
      change y t ^ p.2 / y t ^ j ≤ (y t)⁻¹
      rw [inv_eq_one_div,div_le_div_iff (pow_pos hy j) hy,one_mul,←pow_succ]
      exact pow_le_pow_right h l
  · have lt' : 0<p.1-i := by omega
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (tendsto_const_nhds (x:=(0:ℝ))) (slow p.2)
    · filter_upwards [event] with t h
      dsimp [unitTerm]; positivity
    · filter_upwards [event,eventually_ge_atTop (0:ℝ)] with t h ht
      have ez := (Real.exp_pos (-t)).le
      have e1 : Real.exp (-t)≤1 := Real.exp_le_one_iff.mpr (by linarith)
      have le : Real.exp (-t)^(p.1-i)≤Real.exp (-t) := by
        simpa using pow_le_pow_of_le_one ez e1 (show 1≤p.1-i from lt')
      apply (div_le_iff (pow_pos (show 0<y t by linarith) j)).2
      exact (mul_le_mul_of_nonneg_right le (pow_nonneg (by linarith) _)).trans
        (le_mul_of_one_le_right (by positivity) (one_le_pow_of_one_le h _))

theorem rules_out (S : Finset Mon) (ne : S.Nonempty) (c : Mon → ℝ) (nz : ∀ p∈S,c p≠0)
    (y : ℝ → ℝ) (grow : Tendsto y atTop atTop)
    (slow : ∀ k : ℕ,Tendsto (fun t => Real.exp (-t)*(y t)^k) atTop (nhds 0)) :
    ¬∀ᶠ t in atTop, ∑ p∈S,c p * (Real.exp (-t)^p.1*(y t)^p.2)=0 := by
  obtain ⟨i,j,mem,ord⟩ := pivot S ne
  intro ev
  have pointwise (p : Mon) (hp : p∈S) : Tendsto (fun t => c p*unitTerm y i j p t) atTop
      (nhds (if p=(i,j) then c p else 0)) := by
    by_cases eq : p=(i,j)
    · subst p
      apply tendsto_const_nhds.congr'
      filter_upwards [grow.eventually (eventually_gt_atTop (0:ℝ))] with t h
      simp [unitTerm,(pow_ne_zero j h.ne')]
    · have lt (e : p.1=i) : p.2<j := lt_of_le_of_ne ((ord _ hp).2 e) (fun h => eq (Prod.ext e h))
      simpa [eq] using (smaller y grow slow i j p (ord _ hp).1 lt).const_mul (c p)
  have cv := tendsto_finset_sum S pointwise
  have zero : ∀ᶠ t in atTop, (∑ p∈S,c p*unitTerm y i j p t)=0 := by
    filter_upwards [ev,grow.eventually (eventually_gt_atTop (0:ℝ))] with t h ht
    have z := congrArg (fun x => x/(Real.exp (-t)^i*(y t)^j)) h
    simp only [Finset.sum_div,zero_div] at z
    apply Eq.trans _ z
    apply Finset.sum_congr rfl
    intro p hp
    have pw := pow_add (Real.exp (-t)) (p.1-i) i
    rw [Nat.sub_add_cancel (ord p hp).1] at pw
    unfold unitTerm
    rw [pw]
    field_simp [(Real.exp_pos (-t)).ne',ht.ne']; ring
  have v := tendsto_nhds_unique cv ((tendsto_const_nhds (x:=(0:ℝ))).congr' (zero.mono fun _ h => h.symm))
  simp [mem] at v
  exact nz _ mem v

end
end LogAlgebraic105

