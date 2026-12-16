import Link206

namespace Cubic206
noncomputable section
variable {R : Type} [Field R]

/-- Weighted monomials: the cost is the number of coordinate factors
    plus the sum of the derivative orders, with repetitions. -/
inductive Monom (z : R) (g : ℕ → R) : ℕ → R → Prop where
  | one : Monom z g 0 1
  | coord : Monom z g 1 z
  | jet (i : ℕ) : Monom z g i (g i)
  | mul {i j : ℕ} {x y : R} (hx : Monom z g i x) (hy : Monom z g j y) :
      Monom z g (i+j) (x*y)

def W (F : Type) [Field F] [Algebra F R] (z : R) (g : ℕ → R) (n : ℕ) :=
  Submodule.span F {x | ∃ k ≤ n, Monom z g k x}

variable (F : Type) [Field F] [Algebra F R] (z : R) (g : ℕ → R)

theorem monom_in {i n : ℕ} {x : R} (h : Monom z g i x) (le : i ≤ n) :
    x ∈ W F z g n := Submodule.subset_span ⟨i,le,h⟩

theorem W_mul {i j : ℕ} {x y : R} (hx : x ∈ W F z g i) (hy : y ∈ W F z g j) :
    x*y ∈ W F z g (i+j) := by
  let S := W F z g (i+j)
  refine Submodule.span_induction (p := fun a => a*y ∈ S) hx ?_ ?_ ?_ ?_
  · rintro a ⟨k,hk,ha⟩
    refine Submodule.span_induction (p := fun b => a*b ∈ S) hy ?_ ?_ ?_ ?_
    · rintro b ⟨l,hl,hb⟩
      exact monom_in F z g (ha.mul hb) (Nat.add_le_add hk hl)
    · simpa only [mul_zero] using S.zero_mem
    · intro u v hu hv
      rw [mul_add]
      exact S.add_mem hu hv
    · intro c u hu
      rw [mul_smul_comm]
      exact S.smul_mem c hu
  · simpa only [zero_mul] using S.zero_mem
  · intro u v hu hv
    rw [add_mul]
    exact S.add_mem hu hv
  · intro c u hu
    rw [smul_mul_assoc]
    exact S.smul_mem c hu

def linearWords : Cost R where
  W n := ↑(W F z g n)
  mono := by
    intro i j h
    apply SetLike.coe_subset_coe.mpr
    apply Submodule.span_mono
    rintro a ⟨k,hk,ha⟩
    exact ⟨k,hk.trans h,ha⟩
  zero := fun n => (W F z g n).zero_mem
  one := monom_in F z g .one le_rfl
  add := by intro n x y hx hy; exact (W F z g n).add_mem hx hy
  mul := by intro i j x y hx hy; exact W_mul F z g hx hy

theorem binary_words (bin : ∀ c : F, c = 0 ∨ c = 1) {n : ℕ} {x : R} :
    x ∈ W F z g n ↔ x ∈ (words z g).W n := by
  constructor
  · intro h
    let C := words z g
    refine Submodule.span_induction (p := fun a => a ∈ C.W n) h ?_
      (C.zero _) (fun _ _ a b => C.add a b) ?_
    · rintro a ⟨k,hk,ha⟩
      refine C.mono hk ?_
      clear hk
      induction ha with
      | one => exact C.one
      | coord => exact words_coord z g
      | jet i => exact words_g z g i
      | mul _ _ ha hb => exact C.mul ha hb
    · intro c a ha
      rcases bin c with rfl|rfl
      · rw [zero_smul]; exact C.zero _
      · rwa [one_smul]
  · intro h
    exact h (linearWords F z g) (monom_in F z g .coord le_rfl)
      (fun j => monom_in F z g (.jet j) le_rfl)

#print axioms W_mul
#print axioms binary_words
end
end Cubic206
