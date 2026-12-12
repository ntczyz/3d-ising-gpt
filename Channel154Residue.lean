import Channel154Step
open Mirror150 Finset
open scoped Matrix BigOperators
noncomputable section
namespace Channel154
variable {X J : Type*} [Fintype X] [DecidableEq X] [Fintype J] [DecidableEq J]
variable {W : Sq X} {A : X → Sq J} {o : X}

def probe (J : Type*) [Fintype J] [DecidableEq J] (a : X) : X → Sq J :=
  fun i => if i=a then 1 else 0

def residue (W : Sq X) (A : X → Sq J) (o a : X)
    (n : ℕ) (i : X) (r s : ℝ) (c : List X → ℝ) : Sq J :=
  r • walk W A (probe J a) n i - s • walk W A (probe J a) n o -
    trial W A o c (probe J a) n

def coeff (W : Sq X) (o a : X) :
    (n : ℕ) → X → ℝ → ℝ → (List X → ℝ) → (Fin n → X) → ℝ
  | 0, i, r, s, _, _ => (if i=a then r else 0) - (if o=a then s else 0)
  | n+1, i, r, s, c, w =>
    coeff W o a n (w 0) (r*W i (w 0)-s*W o (w 0)) (c [w 0]) (shift c (w 0)) (Fin.tail w)

theorem residue_step (a : X) (n : ℕ) (i : X) (r s : ℝ) (c : List X → ℝ) :
    residue W A o a (n+1) i r s c = ∑ j, A j *
      residue W A o a n j (r*W i j-s*W o j) (c [j]) (shift c j) := by
  rw [residue,walk,walk,trial_step,Finset.smul_sum,Finset.smul_sum,
    ←sum_sub_distrib,←sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  rw [residue,smul_smul,smul_smul,←sub_smul,←Matrix.mul_smul,←mul_sub,
    sub_add_eq_sub_sub]

theorem expansion (a : X) (n : ℕ) (i : X) (r s : ℝ) (c : List X → ℝ) :
    residue W A o a n i r s c = ∑ w,coeff W o a n i r s c w • word A n w := by
  induction n generalizing i r s c with
  | zero =>
    by_cases p : i=a <;> by_cases q : o=a <;>
      simp [residue,walk,probe,trial,word,coeff,p,q,sub_smul]
  | succ n ih =>
    rw [residue_step,sum_cons]
    simp only [ih,coeff,word,Fin.cons_zero,Fin.tail_cons,Finset.mul_sum,Matrix.mul_smul]

def DistinctRows (W : Sq X) (o : X) : Prop :=
  ∀ i, i≠o → ∀ r : ℝ, r≠0 → ∀ s : ℝ, ∃ j, j≠o ∧ r*W i j-s*W o j≠0

theorem persistent (diff : DistinctRows W o) (n : ℕ) (i : X) (ni : i≠o)
    (r s : ℝ) (nr : r≠0) (c : List X → ℝ) :
    ∃ a, a≠o ∧ ∃ w, coeff W o a n i r s c w≠0 := by
  induction n generalizing i r s c with
  | zero =>
    refine ⟨i,ni,Fin.elim0,?_⟩
    simp [coeff,Ne.symm ni,nr]
  | succ n ih =>
    obtain ⟨j,nj,p⟩ := diff i ni r nr s
    obtain ⟨a,na,w,k⟩ := ih j nj _ (c [j]) p (shift c j)
    exact ⟨a,na,Fin.cons j w,by simpa only [coeff,Fin.cons_zero,Fin.tail_cons] using k⟩

theorem fails (diff : DistinctRows W o) (start : ∃ i, i≠o ∧ W o i≠0)
    (n : ℕ) (free : Free A (n+1)) (c : List X → ℝ) :
    ∃ a, a≠o ∧ walk W A (probe J a) (n+1) o ≠ trial W A o c (probe J a) (n+1) := by
  obtain ⟨i,ni,p⟩ := start
  obtain ⟨a,na,w,k⟩ := persistent diff n i ni _ (c [i]) p (shift c i)
  refine ⟨a,na,?_⟩
  intro e
  have h : residue W A o a (n+1) o 1 0 c = 0 := by simp [residue,e]
  rw [expansion] at h
  have q := free _ h (Fin.cons i w)
  exact k (by simpa only [coeff,Fin.cons_zero,Fin.tail_cons,one_mul,zero_mul,sub_zero] using q)

theorem no_rule (diff : DistinctRows W o) (start : ∃ i, i≠o ∧ W o i≠0)
    (n : ℕ) (free : Free A (n+1)) :
    ¬∃ c : List X → ℝ, ∀ B : X → Sq J,
      walk W A B (n+1) o = ∑ d ∈ range (n+1),
        poly A c (d+1) * walk W A B (n-d) o := by
  rintro ⟨c,p⟩
  obtain ⟨a,_,bad⟩ := fails diff start n free c
  exact bad (by simpa [trial] using p (probe J a))

#print axioms residue_step
#print axioms expansion
#print axioms persistent
#print axioms fails
#print axioms no_rule
end Channel154

