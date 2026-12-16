import Relation207
import Equation207

namespace Joint207
open Grade194 Finset
open scoped BigOperators
noncomputable section
variable {E : Type} [Field E] [CharZero E]
    {xs ys : List E} {x : E} {d : ℕ}

/-- This coarse inclusion is used only once to reorder the generators of
    a fixed relation. Repeating it in the derivative induction would lose
    linear weight, which is why Flow.test_box is needed. -/
theorem rebox (h : ∀ y ∈ xs, y ∈ ys) {n : ℕ} {a : E}
    (ha : a ∈ (base ℚ xs).atN n) : a ∈ (base ℚ ys).atN (xs.length*n) := by
  induction xs generalizing a with
  | nil =>
    obtain ⟨c,rfl⟩ := Submodule.mem_span_singleton.mp
      (show a ∈ Submodule.span ℚ {(1:E)} from ha)
    exact Submodule.smul_mem _ c ((base ℚ ys).one _)
  | cons u us ih =>
    change a ∈ rows (base ℚ us) u n (n+1) at ha
    rw [List.length_cons,Nat.succ_mul]
    refine Submodule.span_le.mpr ?_ ha
    rintro b ⟨v,hv,i,hi,rfl⟩
    have h₁ := ih (fun t ht => h t (List.mem_cons_of_mem _ ht)) hv
    have hu := gen ys ℚ (h u (List.mem_cons_self _ _))
    exact (base ℚ ys).mul h₁ ((base ℚ ys).mono
      (show 1*i ≤ n by omega) (powers hu i))

theorem Dep.reorder (h : Dep xs x) (hs : ∀ y ∈ xs, y ∈ ys) : Dep ys x := by
  obtain ⟨i,⟨p⟩⟩ := h
  exact ⟨i,⟨⟨p.c,xs.length*p.k,fun j hj => rebox hs (p.coeff j hj),p.lead,p.root⟩⟩⟩

def Next (f : Flow E) (xs : List E) (x : E) :=
  ∀ y ∈ xs, f.d y ∈ (base ℚ (x::xs)).atN 1

namespace Rel
variable (P : Rel xs x d)

theorem sep_cost : P.slope ∈ (base ℚ (x::xs)).atN (P.k+d) := by
  apply Submodule.sum_mem
  intro i hi
  have e := mem_range.mp hi
  exact atom (times ((base ℚ xs).mono (by omega : P.k ≤ P.k+d) (P.coeff (i+1)
    (by omega))) (i+1)) (by omega)

theorem drift_cost {f : Flow E} (h : Next f xs x) :
    P.drift f ∈ (base ℚ (x::xs)).atN (P.k+d+1) := by
  apply Submodule.sum_mem
  intro i hi
  have e := mem_range.mp hi
  have hu := f.budget (xs := xs) (B := base ℚ (x::xs)) (fun _ h => keep h)
    h (P.coeff i (by omega))
  have hp := powers (newest (base ℚ xs) x) i
  exact (base ℚ (x::xs)).mono (by omega : P.k+1+1*i ≤ P.k+d+1)
    ((base ℚ (x::xs)).mul hu hp)

theorem rise {f : Flow E} (h : Next f xs x) (hn : P.slope ≠ 0) :
    Dep (x::xs) (f.d x) := by
  let c := fun i : ℕ => if i = 0 then P.drift f else P.slope
  refine ⟨1,⟨⟨c,P.k+d+1,?_,?_,?_⟩⟩⟩
  · intro i _
    dsimp only [c]
    split
    · exact P.drift_cost h
    · exact (base ℚ (x::xs)).mono (Nat.le_succ _) P.sep_cost
  · simpa only [c,if_neg (by decide : ¬(1:ℕ)=0)] using hn
  · simpa [sum_range_succ,c] using P.chain f
end Rel

theorem Dep.rise {f : Flow E} (h : Dep xs x) (hs : Next f xs x) : Dep (x::xs) (f.d x) := by
  obtain ⟨d,P,hn⟩ := Rel.separable h
  exact P.rise hs hn

namespace Germ
variable (J : Germ E)

theorem next : Next J.f J.inputs J.q := by
  intro y hy
  have mem (a : E) (ha : a ∈ J.q::J.inputs) :=
    gen (J.q :: J.inputs) ℚ ha
  simp only [inputs,List.mem_cons,List.not_mem_nil,or_false] at hy
  rcases hy with rfl|rfl|rfl
  · rw [J.dz];exact (base ℚ _).one _
  · rw [J.dG];exact mem _ (by simp [inputs])
  · rw [J.dv];exact mem _ (by simp [inputs])

def model (P : Rel J.inputs J.q d) (hs : P.slope ≠ 0) (hg : J.G ≠ 0) :
    Equation J (P.k+d+2) where
  poly := P.gate _ (by omega) (by omega)
  s := P.slope
  nz := mul_ne_zero hs hg
  sep := J.plain.mono (by omega : P.k+d ≤ P.k+d+2) P.sep_cost
  den := J.plain.mono (Nat.le_succ _) (J.plain.mul P.sep_cost
    (gen (J.q::J.inputs) ℚ (by simp [inputs] : J.G ∈ J.q :: J.inputs)))
  top := by
    have he : P.slope * J.f.d J.q = -P.drift J.f :=
      add_eq_zero_iff_eq_neg.mp ((add_comm _ _).trans (P.chain J.f))
    rw [mul_right_comm,he]
    exact J.plain.mul (n := P.k+d+1) (m := 1) (Submodule.neg_mem _ (P.drift_cost J.next))
      (gen (J.q::J.inputs) ℚ (by simp [inputs] : J.G ∈ J.q :: J.inputs))

#print axioms rebox
#print axioms Rel.sep_cost
#print axioms Rel.drift_cost
#print axioms Dep.rise
#print axioms model
end Germ
end
end Joint207
