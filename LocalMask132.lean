import CoverMask132
namespace LocalMask132
open CoveredSources132 CoverChain132 CoverMask132 CoverRecurrence132
open scoped BigOperators
noncomputable section
variable {V I : Type*} [Fintype V] [DecidableEq V] [DecidableEq I]

def near (a b : I → V) (E : Finset I) (e : I) := incident a b E (Thinning132.footprint a b {e})
def occupied {E : Finset I} (e : I) (A : State E) : ℝ := if e∈A.val then 1 else 0
def gap {E : Finset I} (e : I) (A B : State E) := |occupied e A-occupied e B|

theorem prune_mem (a b : I → V) {E : Finset I} (e : I) (A M : State E) :
    e∈(prune a b A M).val ↔ e∈M.val ∧ Disjoint A.val (near a b E e) := by
  simpa only [Finset.singleton_subset_iff,avoid _ _ _ _ (Finset.mem_powerset.mp A.property)] using
    test a b A M {e}

theorem discrepant {E N : Finset I} (A B : State E) (h : ¬(Disjoint A.val N ↔ Disjoint B.val N)) :
    1≤∑ j∈N,gap j A B := by
  classical
  have witness : ∃ j∈N,¬(j∈A.val ↔ j∈B.val) := by
    by_contra! same
    apply h
    simp only [Finset.disjoint_left]
    exact ⟨fun ha j hj hn => ha ((same j hn).mpr hj) hn,
      fun hb j hj hn => hb ((same j hn).mp hj) hn⟩
  obtain ⟨j,hj,off⟩:=witness
  have one : gap j A B=1 := by
    by_cases x : j∈A.val <;> by_cases y : j∈B.val <;> simp_all [gap,occupied]
  exact one ▸ Finset.single_le_sum (f:=fun i => gap i A B) (fun _ _ => abs_nonneg _) hj

theorem propagate (a b : I → V) {E : Finset I} (e : I) (A B M : State E) :
    gap e (prune a b A M) (prune a b B M)≤
      occupied e M*∑ j∈near a b E e,gap j A B := by
  have non := Finset.sum_nonneg (s:=near a b E e) (f:=fun i => gap i A B) (fun _ _ => abs_nonneg _)
  by_cases m : e∈M.val
  · by_cases l : Disjoint A.val (near a b E e) <;> by_cases r : Disjoint B.val (near a b E e)
    all_goals simp only [gap,occupied,prune_mem,m,l,r,and_true,true_and,if_true,if_false,
      one_mul,sub_self,abs_zero,sub_zero,abs_one,zero_sub,abs_neg]
    all_goals first | exact non | exact discrepant A B (by tauto)
  · simp [gap,occupied,prune_mem,m]

def lift (a b : I → V) (w : ℝ) {E : Finset I} (f : State E → State E → ℝ) (A B : State E) :=
  ∑ M : State E,mask a b w E M*f (prune a b A M) (prune a b B M)

def evolve (a b : I → V) (w : ℝ) {E : Finset I} (n : ℕ) :=
  (lift a b w (E:=E))^[n]

theorem lift_mono (a b : I → V) (w : ℝ) (hw : 0<w) (lt : w<1) {E : Finset I}
    {f g : State E → State E → ℝ} (le : ∀ x y,f x y≤g x y) (A B : State E) :
    lift a b w f A B≤lift a b w g A B :=
  Finset.sum_le_sum (fun M _ => mul_le_mul_of_nonneg_left (le _ _) (nonnegative a b w hw lt _ M))

theorem evolves_mono (a b : I → V) (w : ℝ) (hw : 0<w) (lt : w<1) {E : Finset I}
    {f g : State E → State E → ℝ} (le : ∀ x y,f x y≤g x y) (n : ℕ) (A B : State E) :
    evolve a b w n f A B≤evolve a b w n g A B := by
  induction n generalizing A B with
  | zero => exact le A B
  | succ n ih =>
    simp only [evolve,Function.iterate_succ_apply'] at *
    exact lift_mono a b w hw lt ih A B

theorem neighbor_step (a b : I → V) (w : ℝ) (hw : 0<w) (lt : w<1) {E : Finset I} {e : I} (he : e∈E)
    (A B : State E) : lift a b w (gap e) A B≤chance a b w E e*∑ j∈near a b E e,gap j A B := by
  let d:=∑ j∈near a b E e,gap j A B
  calc
    _ ≤ ∑ M : State E,mask a b w E M*(occupied e M*d) := Finset.sum_le_sum
      (fun M _ => mul_le_mul_of_nonneg_left (propagate a b e A B M) (nonnegative _ _ w hw lt _ _))
    _ = _ := by
      simp only [←mul_assoc,←Finset.sum_mul]
      congr 1
      simpa [occupied, mul_ite] using single_mask a b w hw lt he

theorem evolves_linear (a b : I → V) (w c : ℝ) {E : Finset I} (N : Finset I)
    (f : I → State E → State E → ℝ) (n : ℕ) (A B : State E) :
    evolve a b w n (fun x y => c*∑ j∈N,f j x y) A B =
      c*∑ j∈N,evolve a b w n (f j) A B := by
  induction n generalizing A B with
  | zero => rfl
  | succ n ih =>
    simp only [evolve,Function.iterate_succ_apply'] at *
    conv_lhs => rw [lift]
    conv_rhs => arg 2; arg 2; ext j; rw [lift]
    simp_rw [ih,mul_left_comm (mask _ _ _ _ _) c,←Finset.mul_sum]
    congr 1
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]

/-- Volume-independent bound using only the largest local influence sum. -/
theorem local_bound (a b : I → V) (w : ℝ) (hw : 0<w) (lt : w<1) (E : Finset I) (α : ℝ)
    (ha : 0≤α) (cap : ∀ e∈E,chance a b w E e*(near a b E e).card≤α)
    (n : ℕ) {e : I} (he : e∈E) (A B : State E) : evolve a b w n (gap e) A B≤α^n := by
  induction n generalizing e A B with
  | zero =>
    change gap e A B≤α^0
    by_cases x : e∈A.val <;> by_cases y : e∈B.val <;> simp [gap,occupied,x,y]
  | succ n ih =>
    have pos : 0≤chance a b w E e := div_nonneg
      (by nlinarith only [mul_pos (sub_pos.mpr lt) (show 0<1+w by positivity)])
      (scale_pos a b E _ w hw.le).le
    change evolve a b w n (lift a b w (gap e)) A B≤_
    calc
      _ ≤ evolve a b w n (fun x y => chance a b w E e*∑ j∈near a b E e,gap j x y) A B :=
        evolves_mono a b w hw lt (neighbor_step a b w hw lt he) n A B
      _ = _ := evolves_linear a b w _ _ (fun j => gap j) n A B
      _ ≤ chance a b w E e*∑ _j∈near a b E e,α^n := mul_le_mul_of_nonneg_left
        (Finset.sum_le_sum (fun j hj => ih ((Finset.filter_subset _ _) hj) A B)) pos
      _ ≤ α^(n+1) := by
        rw [Finset.sum_const,nsmul_eq_mul,←mul_assoc,pow_succ']
        exact mul_le_mul_of_nonneg_right (cap e he) (pow_nonneg ha _)

#print axioms local_bound
end
end LocalMask132
