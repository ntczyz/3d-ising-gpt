import SeamTail134
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.Real

namespace PairBound136
open scoped BigOperators
open Matrix

section Rows
variable {V : Type*} [Fintype V] [LinearOrder V]

/-- Restore the diagonal separately. Each unordered distinct pair occurs
once in the strict upper triangle, carrying its two possible orderings. -/
theorem unordered_exact (f g : V → ℝ) :
    (∑ i, ∑ j, if i<j then f i*g j+f j*g i else 0) + (∑ i, f i*g i) =
      (∑ i, f i)*(∑ j, g j) := by
  let a := fun (i j : V) => if i<j then f i*g j else 0
  let b := fun (i j : V) => if i<j then f j*g i else 0
  let d := fun (i j : V) => if i=j then f i*g i else 0
  have split (i j : V) : (if i<j then f i*g j+f j*g i else 0) = a i j+b i j := by
    by_cases h : i<j <;> simp [a,b,h]
  have recon (i j : V) : a i j + b j i + d i j = f i*g j := by
    rcases lt_trichotomy i j with h | h | h
    · simp [a,b,d,h,not_lt_of_ge h.le,h.ne]
    · subst j; simp [a,b,d]
    · simp [a,b,d,h,not_lt_of_ge h.le,h.ne']
  have diagonal : ∑ i, ∑ j, d i j = ∑ i, f i*g i := by simp [d]
  have swap : (∑ i,∑ j,b i j) = ∑ i,∑ j,b j i := Finset.sum_comm
  rw [←diagonal,Finset.sum_mul]
  simp only [split,Finset.sum_add_distrib]
  rw [swap]
  simp only [←Finset.sum_add_distrib, recon,Finset.mul_sum]

theorem lebowitz_row (C : V → V → ℝ) (G : V → V → ℝ) (a b : V) (χ : ℝ)
    (pos : ∀ i j, 0 ≤ C i j) (cut : ∀ i j, i<j → G i j ≤ C a i*C b j + C a j*C b i)
    (row : ∀ i, ∑ j, C i j ≤ χ) :
    (∑ i, ∑ j, if i<j then G i j else 0) + ∑ i, C a i*C b i ≤ χ^2 := by
  have upper : (∑ i, ∑ j, if i<j then G i j else 0) ≤
      (∑ i, ∑ j, if i<j then C a i*C b j+C a j*C b i else 0) := by
    apply Finset.sum_le_sum
    intro i _
    apply Finset.sum_le_sum
    intro j _
    by_cases h : i<j
    · simpa [h] using cut i j h
    · simp [h]
  apply (add_le_add_right upper _).trans
  rw [unordered_exact, pow_two]
  have bpos : 0 ≤ ∑ j, C b j := Finset.sum_nonneg (fun j _ => pos b j)
  exact mul_le_mul (row a) (row b) bpos (bpos.trans (row b))

theorem diagonal_saves_two (C : V → V → ℝ) (a b : V) (hne : a≠b)
    (hc : ∀ i j, 0≤C i j) (diag : ∀ i, C i i=1) (sym : C b a = C a b) :
    2*C a b ≤ ∑ i, C a i*C b i := by
  have sub : ({a,b} : Finset V) ⊆ Finset.univ := Finset.subset_univ _
  have le := Finset.sum_le_sum_of_subset_of_nonneg (f:=fun i => C a i*C b i) sub
    (fun i _ _ => mul_nonneg (hc a i) (hc b i))
  simpa [hne,diag,sym,two_mul] using le

theorem pair_mass (C : V → V → ℝ) (χ : ℝ) (sym : ∀ i j,C i j = C j i)
    (diag : ∀ i,C i i=1) (row : ∀ i,∑ j,C i j ≤ χ) :
    (∑ i, ∑ j, if i<j then C i j else 0) ≤ (Fintype.card V:ℝ)*(χ-1)/2 := by
  let U := fun i j => if i<j then C i j else 0
  let D := fun i j : V => if i=j then (1:ℝ) else 0
  have cell (i j : V) : C i j = U i j + U j i + D i j := by
    rcases lt_trichotomy i j with h|h|h
    · simp [U,D,h,h.ne,not_lt_of_ge h.le]
    · subst j; simp [U,D,diag]
    · simp [U,D,h,h.ne',not_lt_of_ge h.le,sym i j]
  have eq : (∑ i,∑ j,C i j) = 2*(∑ i,∑ j,U i j) + (Fintype.card V:ℝ) := by
    simp only [cell,Finset.sum_add_distrib]
    rw [Finset.sum_comm (f:=fun i j => U j i)]
    simp [D,two_mul]
  have h := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => row i)
  rw [eq] at h
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at h
  change (∑ i,∑ j,U i j) ≤ _
  linarith
end Rows

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem vector_bound (G : Matrix I I ℝ) (c : I → ℝ) (χ : ℝ)
    (pos : ∀ i j, 0 ≤ G i j) (row : ∀ i, ∑ j,G i j ≤ χ^2)
    (hc : ∀ i, 0 ≤ c i ∧ c i ≤ 1) (n : ℕ) (i : I) :
    0 ≤ ((G^n) *ᵥ c) i ∧ ((G^n) *ᵥ c) i ≤ χ^(2*n) := by
  obtain ⟨pn,rn⟩ := SeamTail134.power_rows G (χ^2) (sq_nonneg _) pos row n
  constructor
  · exact Finset.sum_nonneg fun j _ => mul_nonneg (pn i j) (hc j).1
  · rw [pow_mul]
    exact (Finset.sum_le_sum fun j _ =>
      mul_le_of_le_one_right (pn i j) (hc j).2).trans (rn i)

theorem chain_quadratic (G : Matrix I I ℝ) (c : I → ℝ) (χ : ℝ)
    (sym : G.transpose=G) (pos : ∀ i j, 0 ≤ G i j)
    (row : ∀ i, ∑ j,G i j ≤ χ^2) (hc : ∀ i, 0 ≤ c i) (n : ℕ) :
    0 ≤ c ⬝ᵥ ((G^n) *ᵥ c) ∧ c ⬝ᵥ ((G^n) *ᵥ c) ≤ (∑ i, (c i)^2)*χ^(2*n) := by
  rw [pow_mul]
  exact SeamTail134.seam_tail G _ (sq_nonneg _) sym pos row c hc n

/-- A nonnegative residual v under a substochastic kernel A supplies an
endpoint estimate even when its maximal row sum reaches one. -/
theorem telescoping_budget (A : Matrix I I ℝ) (v : I → ℝ)
    (pos : ∀ i j, 0 ≤ A i j) (hv : ∀ i, 0 ≤ v i)
    (cut : ∀ i, (∑ j,A i j)+v i ≤ 1) (n : ℕ) (i : I) :
    (∑ k ∈ Finset.range n, ((A^k) *ᵥ v) i) + (∑ j,(A^n) i j) ≤ 1 := by
  have row (j : I) : ∑ k,A j k ≤ 1 := by linarith only [cut j,hv j]
  induction n with
  | zero => simp [Matrix.one_apply]
  | succ n ih =>
    have pn := (SeamTail134.power_rows A 1 (by norm_num) pos row n).1
    have dec : ((A^n) *ᵥ v) i + (∑ j,(A^(n+1)) i j) ≤ ∑ j,(A^n) i j := by
      rw [pow_succ]
      simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply]
      rw [Finset.sum_comm (f := fun j k => (A^n) i k * A k j), ←Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro k _
      rw [←Finset.mul_sum, ←mul_add]
      apply mul_le_of_le_one_right (pn i k)
      simpa [add_comm] using cut k
    rw [Finset.sum_range_succ,add_assoc]
    exact (add_le_add_left dec _).trans ih

theorem endpoint_partial (A : Matrix I I ℝ) (v b : I → ℝ)
    (pos : ∀ i j, 0 ≤ A i j) (hv : ∀ i, 0 ≤ v i) (hb : ∀ i, 0 ≤ b i)
    (cut : ∀ i, (∑ j,A i j)+v i ≤ 1) (n : ℕ) :
    (∑ k ∈ Finset.range n, b ⬝ᵥ ((A^k) *ᵥ v)) ≤ ∑ i, b i := by
  have row (j : I) : ∑ k,A j k ≤ 1 := by linarith only [cut j,hv j]
  have pn := (SeamTail134.power_rows A 1 (by norm_num) pos row n).1
  unfold dotProduct
  rw [Finset.sum_comm]
  apply Finset.sum_le_sum
  intro i _
  rw [←Finset.mul_sum]
  apply mul_le_of_le_one_right (hb i)
  have remainder := Finset.sum_nonneg (fun j (_ : j∈(Finset.univ : Finset I)) => pn i j)
  linarith only [telescoping_budget A v pos hv cut n i, remainder]

/-- Physical chain activities including the endpoint u*χ²=1. -/
theorem endpoint_seams (G : Matrix I I ℝ) (c : I → ℝ) (u χ : ℝ) (hu : 0≤u)
    (pos : ∀ i j, 0 ≤ G i j) (hc : ∀ i, 0≤ c i)
    (reserve : ∀ i, (∑ j, G i j)+2*c i ≤ χ^2) (rate : u*χ^2 ≤ 1) (n : ℕ) :
    2*(∑ k ∈ Finset.range n, u^(k+1)*(c ⬝ᵥ ((G^k) *ᵥ c))) ≤ ∑ i, c i := by
  have p (i j : I) : 0 ≤ (u • G) i j := mul_nonneg hu (pos i j)
  have v (i : I) : 0 ≤ ((2*u) • c) i := mul_nonneg (by linarith) (hc i)
  have r (i : I) : (∑ j, (u • G) i j)+((2*u) • c) i ≤ 1 := by
    change (∑ j,u*G i j)+(2*u)*c i ≤ 1
    rw [←Finset.mul_sum]
    have h := mul_le_mul_of_nonneg_left (reserve i) hu
    nlinarith only [h,rate]
  apply le_trans _ (endpoint_partial (u • G) ((2*u) • c) c p v hc r n)
  apply le_of_eq
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  simp only [smul_pow, Matrix.smul_mulVec_assoc, Matrix.mulVec_smul, dotProduct_smul,
    smul_eq_mul, pow_succ]
  ring

theorem endpoint_summable (G : Matrix I I ℝ) (c : I → ℝ) (u χ : ℝ) (hu : 0≤u)
    (pos : ∀ i j, 0 ≤ G i j) (hc : ∀ i, 0≤ c i)
    (reserve : ∀ i, (∑ j, G i j)+2*c i ≤ χ^2) (rate : u*χ^2 ≤ 1) :
    let term := fun k : ℕ => u^(k+1)*(c ⬝ᵥ ((G^k) *ᵥ c))
    Summable term ∧ (∑' k, term k) ≤ (∑ i,c i)/2 := by
  dsimp only
  have row (i : I) : ∑ j,G i j ≤ χ^2 := by linarith only [reserve i,hc i]
  have nonneg (k : ℕ) : 0 ≤ u^(k+1)*(c ⬝ᵥ ((G^k) *ᵥ c)) := by
    have pn := (SeamTail134.power_rows G (χ^2) (sq_nonneg _) pos row k).1
    exact mul_nonneg (pow_nonneg hu _) (Finset.sum_nonneg (fun i _ =>
      mul_nonneg (hc i) (Finset.sum_nonneg (fun j _ => mul_nonneg (pn i j) (hc j)))))
  have bound (k : ℕ) :
      (∑ i ∈ Finset.range k, u^(i+1)*(c ⬝ᵥ ((G^i) *ᵥ c))) ≤ (∑ i,c i)/2 := by
    linarith only [endpoint_seams G c u χ hu pos hc reserve rate k]
  exact ⟨summable_of_sum_range_le nonneg bound, Real.tsum_le_of_sum_range_le nonneg bound⟩

theorem geometric_window (t : ℝ) (ht : 0 ≤ t) (h3 : t < 1/3) :
    t^2*((1+t)/(1-3*t))^2 < 1 ↔ t^2+4*t < 1 := by
  have hd : 0 < 1-3*t := by linarith
  have hp : 0 ≤ t*((1+t)/(1-3*t)) :=
    mul_nonneg ht (div_nonneg (by linarith) hd.le)
  rw [←mul_pow, sq_lt_one_iff_abs_lt_one, abs_of_nonneg hp,
    ←mul_div_assoc,div_lt_iff hd]
  constructor <;> intro h <;> nlinarith

theorem sample_bound :
    let t : ℝ := 109/500
    t^2*((1+t)/(1-3*t))^2 < 3/5 := by norm_num

#print axioms unordered_exact
#print axioms lebowitz_row
#print axioms diagonal_saves_two
#print axioms pair_mass
#print axioms vector_bound
#print axioms chain_quadratic
#print axioms telescoping_budget
#print axioms endpoint_partial
#print axioms endpoint_seams
#print axioms endpoint_summable
#print axioms geometric_window
#print axioms sample_bound
end PairBound136
