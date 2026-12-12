import ReturnRoot150
open Finset Mirror150 Tile148 Pauli149 IsingPair150 Filter
open scoped Matrix BigOperators Topology
noncomputable section
namespace Return150
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {t q α : ℝ} {E : Finset (I × I)} {h : Config I → ℝ}

/-- A scalar test with no eigenvector among its arguments. -/
def IsRoot (M : Mat I) (l : List I) (R : ℕ) (z : ℝ) := 0<z ∧ test R l M z=1

theorem certified (eig : PositivePair t q E α h)
    (ht : 0<t) (lt : t<1) (hq : 1≤q) (hc : compatible q t)
    (D : ℕ) (hd : ∀ i, degree E i ≤ D)
    (n : ℕ) (l : List I) (all : ∀ i, i∈l) (nd : l.Nodup) :
    ∃ z, IsRoot (T t q E) l (n+2) z ∧
      (∀ w, IsRoot (T t q E) l (n+2) w → w=z) ∧
      1 ≤ α*z ∧ α*z ≤ loss (q^(D+2)) (n+1) := by
  let L := loss (q^(D+2)) (n+1)
  obtain ⟨lo,hl,hi⟩ := bracket eig ht lt hq hc D hd n l all nd
  have interval : α⁻¹ ≤ L/α := by
    rw [←one_div]
    exact div_le_div_of_nonneg_right hl eig.root.le
  obtain ⟨z,⟨a,b⟩,eq⟩ := intermediate_value_Icc interval
    (continuous_test (T t q E) (n+2) l).continuousOn (show (1:ℝ) ∈ _ from ⟨lo,hl.trans hi⟩)
  have pos := lt_of_lt_of_le (inv_pos.mpr eig.root) a
  refine ⟨z,⟨pos,eq⟩,?_,?_,?_⟩
  · intro w hw
    exact unique_root _ (entry_pos t q ht lt hq E) _ _ hw.1 pos hw.2 eq
  · rw [←one_div] at a
    rw [mul_comm]
    exact (div_le_iff eig.root).mp a
  · rw [mul_comm]
    exact (le_div_iff eig.root).mp b

theorem loss_limit (c : ℝ) :
    Tendsto (fun n : ℕ => loss c (n+1)) atTop (𝓝 1) := by
  obtain ⟨h,g⟩ := range_delta c
  have z := tendsto_pow_atTop_nhds_zero_of_lt_one h g
  have b : Tendsto (fun n : ℕ => 1-delta c^(n+1)) atTop (𝓝 1) := by
    simpa [pow_succ] using (z.mul_const (delta c)).const_sub 1
  simpa only [loss,inv_one] using b.inv₀ one_ne_zero

theorem any_width (q : ℝ) (D : ℕ) (ε : ℝ) (hp : 0<ε) :
    ∃ m : ℕ, ∀ n ≥ m, loss (q^(D+2)) (n+1) < 1+ε := by
  exact eventually_atTop.mp ((loss_limit (q^(D+2))).eventually
    (gt_mem_nhds (lt_add_of_pos_right _ hp)))

theorem solve (t q : ℝ) (ht : 0<t) (lt : t<1) (hq : 1≤q) (hc : compatible q t)
    (E : Finset (I × I)) (D : ℕ) (hd : ∀ i, degree E i ≤ D)
    (l : List I) (all : ∀ i, i∈l) (nd : l.Nodup) :
    ∃ α h, PositivePair t q E α h ∧ (∀ β w, PositivePair t q E β w → β=α ∧ w=h) ∧
      ∃ z : ℕ → ℝ, (∀ n, IsRoot (T t q E) l (n+2) (z n) ∧
        (∀ w, IsRoot (T t q E) l (n+2) w → w=z n) ∧
        1 ≤ α*z n ∧ α*z n ≤ loss (q^(D+2)) (n+1)) ∧
        Tendsto (fun n => (z n)⁻¹) atTop (𝓝 α) := by
  obtain ⟨α,h,eig⟩ := exists_pair t q ht lt (by linarith) E
  refine ⟨α,h,eig,fun _ _ r => single_pair ht lt hq r eig,?_⟩
  choose z hz using fun n => certified eig ht lt hq hc D hd n l all nd
  refine ⟨z,hz,?_⟩
  have a : Tendsto (fun n => α*z n) atTop (𝓝 1) := by
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (loss_limit (q^(D+2))) (fun n => (hz n).2.2.1) (fun n => (hz n).2.2.2)
  have k : Tendsto z atTop (𝓝 α⁻¹) := by
    simpa only [←mul_assoc,inv_mul_cancel eig.root.ne',one_mul,mul_one] using a.const_mul α⁻¹
  simpa only [inv_inv] using k.inv₀ (inv_ne_zero eig.root.ne')

#print axioms certified
#print axioms any_width
#print axioms solve
end Return150
