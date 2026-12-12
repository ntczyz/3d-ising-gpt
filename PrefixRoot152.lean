import Peak152
open Finset Mirror150 Tile148 Return150 Restart151 Perron150
open Pauli149 (Mat plus compatible T)
open scoped Matrix BigOperators
noncomputable section
namespace PrefixRoot152
variable {I : Type*} [Fintype I] [DecidableEq I]

def Root (R : ℕ) (l : List I) (M : Mat I) (z : ℝ) : Prop :=
  0<z ∧ ∃ v, (∀ i,0≤v i) ∧ 0<v plus ∧ process R (z • M) l *ᵥ v = v

theorem flow_process {A : ℝ → Mat I} (h : Flow A) (l : List I) (R : ℕ) :
    Flow (fun z => process R (A z) l) := by
  induction l generalizing A with
  | nil => exact h
  | cons i _ ih => exact ih (step_flow h (pin i) _)

theorem process_zero (l : List I) (R : ℕ) : process R 0 l = 0 := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    rw [process,show cut 0 (pin i) R=0 by simp [cut,visit],ih]

theorem diag_lower (l : List I) (r : ℕ) {M : Mat I} (nn : Positive M) :
    M plus plus ≤ process (r+1) M l plus plus := by
  induction l generalizing M with
  | nil => exact le_rfl
  | cons i _ ih =>
    apply le_trans _ (ih (positive_cut nn (pin i) (r+1)))
    rw [cut_sum,Matrix.sum_apply]
    have h := single_le_sum (s:=range (r+1))
      (f:=fun k => first M (pin i) k plus plus)
      (fun k _ => positive_first nn (pin i) k plus plus) (mem_range.mpr (Nat.succ_pos _))
    simpa only [first,pow_zero,mul_one,gate,Matrix.diagonal_mul,Matrix.mul_diagonal,
      show pin i (plus (I:=I))=true by rfl,ite_true,one_mul,mul_one] using h

variable {t q : ℝ}
theorem exists_root (ht : 0<t) (lt : t<1) (hq : 1≤q) (E : Finset (I × I))
    (l : List I) (r : ℕ) : ∃ z, Root (r+1) l (T t q E) z := by
  let M := T t q E
  let A := fun z : ℝ => process (r+1) (z • M) l
  let S := {i // active l i=true}
  let o : S := ⟨plus,retained l⟩
  let X : ℝ → Sq S := fun z i j => A z i.val j.val
  have h : Flow A := flow_process
    (A:=fun z => z • M) (fun _ _ => continuous_id.mul continuous_const) l (r+1)
  have hx : Flow X := fun i j => h i.val j.val
  have pos : ∀ x y, 0 < M x y := entry_pos _ _ ht lt hq E
  let y := (M plus plus)⁻¹
  have yp : 0<y := inv_pos.mpr (pos _ _)
  have zero : topValue (X 0) o=0 := by
    simp [topValue,quad,bil,X,A,process_zero]
  have up : 1 ≤ topValue (X y) o := by
    apply le_trans _ (diag_le _ _)
    have b := diag_lower l r (M:=y • M) (fun i j => (mul_pos yp (pos i j)).le)
    rw [Matrix.smul_apply,smul_eq_mul,show y*M plus plus=1 from inv_mul_cancel (pos _ _).ne'] at b
    exact b
  obtain ⟨z,⟨lo,_⟩,eq⟩ := intermediate_value_Icc yp.le (top_flow hx o).continuousOn
    (show (1:ℝ) ∈ _ from ⟨zero.le.trans zero_le_one,up⟩)
  have zp : 0<z := lo.lt_of_ne (by
    intro e
    subst z
    exact zero_ne_one (zero.symm.trans eq))
  have good : Restricted (A z) (active l) :=
    still_valid _ _ _ ht lt hq zp E l (Nat.succ_pos _)
  have sy (i j : Config I) : A z i j=A z j i :=
    congrArg (fun B : Mat I => B j i) good.symm
  have st (i j : S) : 0<X z i j := good.strict _ _ i.property j.property
  obtain ⟨w,p,ew⟩ := top_eigen _ _ (by ext i j; exact sy _ _) st eq
  let v := fun i => if a : active l i=true then w ⟨i,a⟩ else (0:ℝ)
  refine ⟨z,zp,v,?_,by simpa only [v,dif_pos (show active l plus=true from retained l)] using p o,?_⟩
  · intro i
    dsimp [v]
    split
    · exact (p _).le
    · exact le_rfl
  funext i
  change ∑ j, A z i j * v j = v i
  by_cases hi : active l i=true
  · have e : ∑ j, A z i j * v j = ∑ j : S, X z ⟨i,hi⟩ j * w j := by
      rw [←Finset.sum_filter_of_ne (p:=fun j => active l j=true) (by
        intro j _ nz
        by_contra ne
        exact nz (by simp [v,ne]))]
      rw [Finset.sum_subtype _ (p:=fun j => active l j=true) (by simp)]
      apply sum_congr rfl
      intro j _
      simp [v,X,j.property]
    rw [e,show v i=w ⟨i,hi⟩ by simp [v,hi]]
    exact congrFun ew ⟨i,hi⟩
  · have vanish (j : Config I) : A z i j=0 := (sy i j).trans
      (good.support _ _ (Bool.eq_false_of_not_eq_true hi))
    simp [vanish,v,hi]

#print axioms diag_lower
#print axioms exists_root
end PrefixRoot152
