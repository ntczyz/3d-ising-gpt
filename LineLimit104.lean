import Pinned103

namespace LineLimit104
open FourFunctions102 (Cube total)
open BigOperators Filter
noncomputable section

theorem above (n : ℕ) (f : Cube n → ℝ) (s : Cube n) (pos : ∀ x,0≤f x) :
    f s ≤ total n f := by
  induction n with
  | zero => cases s; rfl
  | succ n ih =>
    apply le_trans _ (ih _ s.2 (fun x => add_nonneg (pos _) (pos _)))
    rcases s with ⟨b,t⟩
    cases b
    · exact le_add_of_nonneg_right (pos _)
    · exact le_add_of_nonneg_left (pos _)

def low (K : ℝ) (n : ℕ) := Real.exp (-K*n-6*K*(n+1))

theorem exp_low (K : ℝ) (hk : 0≤K) (n : ℕ) (h : PathSum102.fields n)
    (hf : ∀ i, |h i|≤6*K) (s : Fin (n+1) → Bool) :
    low K n ≤ Real.exp (PathEnergy103.exponent K n h s) := by
  unfold low PathEnergy103.exponent
  apply Real.exp_le_exp.mpr
  have a (i : Fin n) : (-1:ℝ)≤Incident102.sign (s i.castSucc)*Incident102.sign (s i.succ) := by
    cases s i.castSucc <;> cases s i.succ <;> norm_num [Incident102.sign]
  have b (i : Fin (n+1)) : h i*Incident102.sign (s i)≤6*K := by
    have hb := abs_le.mp (hf i)
    cases s i <;> simp [Incident102.sign] <;> linarith
  have aa := Finset.sum_le_sum (fun i (_ : i∈Finset.univ) => a i)
  have bb := Finset.sum_le_sum (fun i (_ : i∈Finset.univ) => b i)
  simp at aa bb
  nlinarith only [mul_le_mul_of_nonneg_left aa hk,bb]

def ratio (K : ℝ) (n : ℕ) := StrictOdds103.upper K n/low K n

theorem compare (r : ℕ) (hr : 1≤r) (E : Finset Incident102.Edge)
    (mem : ∀ i, PathEnergy103.edge r i∈E) (out : Sparse57.Point → Bool)
    (K : ℝ) (hk : 0<K) (a b c d : Bool) :
    PathEnergy103.cubicCell r E out K a b ≤ ratio K (r+3)*PathEnergy103.cubicCell r E out K c d := by
  let n := r+3
  let h := PathEnergy103.inducedField r E out K
  let w := PathSum102.weight K n h c d
  have hf (i) : |h i|≤6*K := by
    change |-K*_|≤6*K
    rw [abs_mul,abs_neg,abs_of_pos hk]
    nlinarith [mul_le_mul_of_nonneg_left (Degree103.magnitude r hr E out i) hk.le]
  have floor : low K n ≤ PathSum102.partition K n h c d := by
    apply le_trans _ (above n w (StrictOdds103.constant n c) (fun x => (PathSum102.micros_bound _ hk.le _ _ hf _ _ x).1))
    dsimp only [w]
    rw [PathEnergy103.path_weight,if_pos (StrictOdds103.first_const (r+2) c d)]
    exact exp_low _ hk.le _ _ hf _
  have ceiling := PathSum102.cell_bound K hk.le n h hf a b
  have lp : 0<low K n := Real.exp_pos _
  have up : 0<StrictOdds103.upper K n := by unfold StrictOdds103.upper; positivity
  have bound : PathSum102.partition K n h a b ≤ ratio K n*PathSum102.partition K n h c d := by
    apply le_trans ceiling
    have mul := mul_le_mul_of_nonneg_left floor (div_nonneg up.le lp.le)
    rwa [div_mul_cancel₀ _ lp.ne'] at mul
  simp only [PathEnergy103.cubic_cell r hr E mem]
  have z := mul_le_mul_of_nonneg_left bound (Real.exp_nonneg (K*E.sum (Condition103.ext (Condition103.lookup r) out)))
  simpa only [mul_left_comm,mul_assoc] using z

structure Box (r : ℕ) where
  m : ℕ
  ref : Sparse57.Point → Pinned103.label
  edges : Finset Incident102.Edge
  contains_path : ∀ i, PathEnergy103.edge r i ∈ edges

def entries {r : ℕ} (B : Box r) (K : ℝ) := Pinned103.mass r B.m B.ref B.edges K
def Z {r : ℕ} (B : Box r) (K : ℝ) :=
  entries B K false false+entries B K false true+entries B K true false+entries B K true true
def law {r : ℕ} (B : Box r) (K : ℝ) (a b : Bool) := entries B K a b/Z B K

theorem entries_pos {r : ℕ} (hr : 1≤r) (B : Box r) (K : ℝ) (a b : Bool) : 0<entries B K a b :=
  StrictOdds103.positive_total B.m _ (StrictOdds103.constant B.m false)
    (StrictOdds103.cubic_positive r hr _ B.contains_path _ K a b)
    (fun _ => (StrictOdds103.cubic_positive r hr _ B.contains_path _ K a b).le)

theorem total_mono (n : ℕ) (a b : Cube n → ℝ) (h : ∀ x, a x≤b x) : total n a≤total n b := by
  induction n with
  | zero => exact h ()
  | succ n ih => exact ih _ _ (fun x => add_le_add (h _) (h _))

theorem prob_floor {r : ℕ} (hr : 1≤r) (B : Box r) (K : ℝ) (hk : 0<K) (c d : Bool) :
    1/(4*ratio K (r+3)) ≤ law B K c d := by
  let k := ratio K (r+3)
  have kpos : 0<k := by dsimp [k,ratio,StrictOdds103.upper,low]; positivity
  have all (a b) : entries B K a b≤k*entries B K c d := by
    have h := total_mono B.m _ _ (fun z => compare r hr _ B.contains_path (Pinned103.external _ B.ref z) K hk a b c d)
    have lin := PathSum102.linear B.m (fun z => PathEnergy103.cubicCell r B.edges (Pinned103.external _ B.ref z) K c d)
      (fun _ => 0) k 0
    simp only [mul_zero,add_zero,mul_comm _ k] at lin
    simpa only [lin] using h
  have pos : 0<Z B K := by
    unfold Z
    exact add_pos (add_pos (add_pos (entries_pos hr B K false false) (entries_pos hr B K false true)) (entries_pos hr B K true false)) (entries_pos hr B K true true)
  apply (div_le_div_iff (mul_pos (by norm_num) kpos) pos).2
  unfold Z
  linarith only [all false false,all false true,all true false,all true true]

theorem limit_not_product {r : ℕ} (hr : 1≤r) (B : ℕ → Box r) (K : ℝ) (hk : 0<K)
    (P : Bool → Bool → ℝ)
    (weak : ∀ a b, Tendsto (fun j => law (B j) K a b) atTop (nhds (P a b))) :
    P false true*P true false < P true true*P false false := by
  let d := StrictOdds103.delta K (r+3)
  have odds (j : ℕ) : (1+d)*law (B j) K false true*law (B j) K true false ≤
      law (B j) K true true*law (B j) K false false := by
    have h := Pinned103.odds r (B j).m hr (B j).ref _ (B j).contains_path K hk
    change (1+d)*entries (B j) K false true*entries (B j) K true false ≤
      entries (B j) K true true*entries (B j) K false false at h
    have scaled := mul_le_mul_of_nonneg_right h (sq_nonneg (Z (B j) K)⁻¹)
    simp only [law,div_eq_mul_inv]
    linarith only [scaled]
  have hol := le_of_tendsto_of_tendsto' ((tendsto_const_nhds.mul (weak false true)).mul (weak true false))
    ((weak true true).mul (weak false false)) odds
  have pos (a b) : 0<P a b := by
    have h := le_of_tendsto_of_tendsto' tendsto_const_nhds (weak a b) (fun j => prob_floor hr (B j) K hk a b)
    apply lt_of_lt_of_le _ h
    dsimp [ratio,StrictOdds103.upper,low]
    positivity
  have pp := mul_pos (StrictOdds103.delta_pos K hk (r+3)) (mul_pos (pos false true) (pos true false))
  change 0<d*(P false true*P true false) at pp
  linarith only [hol,pp]

/-- If the joint word/endpoint cylinder probabilities converge and the
word has positive limiting mass, the conditional law inherits the gap. -/
theorem cylinder_not_product {r : ℕ} (hr : 1≤r) (B : ℕ → Box r) (K : ℝ) (hk : 0<K)
    (word : ℕ → ℝ) (M : ℝ) (hM : 0<M) (wm : Tendsto word atTop (nhds M))
    (P : Bool → Bool → ℝ)
    (joint : ∀ a b, Tendsto (fun j => word j*law (B j) K a b) atTop (nhds (P a b)))
    (mass : ∀ j,word j≠0) :
    P false true*P true false < P true true*P false false := by
  have cond (a b) : Tendsto (fun j => law (B j) K a b) atTop (nhds (P a b/M)) := by
    convert (joint a b).div wm hM.ne' using 1
    funext j
    simp [mass j]
  have gap := limit_not_product hr B K hk _ cond
  simp only [div_mul_div_comm] at gap
  exact (div_lt_div_right (mul_pos hM hM)).mp gap

theorem no_factor (P : Bool → Bool → ℝ)
    (gap : P false true*P true false < P true true*P false false) :
    ¬∃ u v : Bool → ℝ, ∀ a b, P a b=u a*v b := by
  rintro ⟨u,v,h⟩
  simp only [h] at gap
  linarith only [gap]

end
end LineLimit104

