import Walsh43
namespace Grade43
open BigOperators
-- Each w j is the maximal Rayleigh quotient on a homogeneous-grade Gram block.
-- The separate maximizers need not coincide.
theorem grade_max {X : Type*} (I : Finset ℕ) (a : ℕ → X → ℝ) (w : ℕ → ℝ)
    (L M : ℝ) (attain : ∃x, (∑ j ∈ I, a j x)=L)
    (hcap : ∀x, (∑ j ∈ I,a j x)≤L) (nonneg : ∀j ∈ I,∀x,0≤a j x)
    (hup : ∀j ∈ I,∀x,a j x≤w j) (hp : ∀j ∈ I,w j≤M)
    (best : ∃ k∈I, ∃x,a k x=M) : M≤L ∧ L≤I.card*M := by
  obtain ⟨k,hk,x,hx⟩ := best
  obtain ⟨y,hy⟩ := attain
  constructor
  · rw [←hx]
    exact le_trans (Finset.single_le_sum (fun j hj => nonneg j hj x) hk) (hcap x)
  · rw [←hy]
    calc _ ≤ ∑ _j ∈ I,M := Finset.sum_le_sum (fun j hj => (hup j hj y).trans (hp j hj))
         _ = _ := by simp

-- A uniformly spaced retained/cut spectrum is not assumed.
theorem multi_center (a b : ℝ) (ha : 0<a) (hab : a≤b) (x : ℝ) (hx : a≤x ∧ x≤b) :
    |(a+b)*x-2*a*b| ≤ (b-a)*x := by
  rw [abs_le]
  constructor
  · nlinarith [mul_nonneg (sub_nonneg.mpr hx.1) (show 0≤b by linarith)]
  · nlinarith [mul_nonneg ha.le (sub_nonneg.mpr hx.2)]
end Grade43
