import Independent154
open Mirror150 Tile148 Pauli149 Finset Matrix
open scoped BigOperators
noncomputable section
namespace Contact154
variable {I : Type*} [DecidableEq I] [Fintype I] {H n : ℕ} {t : ℝ}

/-- The separator still works after multiplication on the right by an arbitrary
    nonzero matrix commuting with all site flips, even a rank-one matrix. -/
theorem seed_free (ht : 0<t) (lt : t<1) (E F : Finset (I×I)) (n : ℕ)
    (depth : n≤H+1) (B : Mat (Site I H)) (nz : B≠0) (quiet : ∀ i,Quiet B (P i))
    (c : (Fin n → Config I) → ℝ)
    (zero : (∑ w,c w • (normalized t (slab H F) (D t H E) n w * B))=0)
    (w : Fin n → Config I) : c w=0 := by
  induction n with
  | zero =>
    rw [sum_eq_single w] at zero
    · rw [normalized,one_mul] at zero
      exact (smul_eq_zero.mp zero).resolve_right nz
    · exact fun i _ ne => False.elim (ne (Subsingleton.elim i w))
    · intro hn; exact (hn (mem_univ _)).elim
  | succ n ih =>
    have hn := Nat.le_of_succ_le_succ depth
    simp only [←Matrix.smul_mul,←Finset.sum_mul] at zero
    rw [head_split,Finset.sum_mul] at zero
    let Y := fun b : Config I => plane t E b • ∑ p : Fin n → Config I,
      c (Fin.cons b p) • (normalized t (slab H F) (D t H E) n p * B)
    have q (b : Config I) (j : I) : Quiet (Y b) (P ((j,⟨n,by omega⟩) : Site I H)) := by
      refine Quiet.smul (Quiet.sum _ _ (fun p _ => ?_)) _
      exact ((past_quiet ht lt E F n p ((j,⟨n,by omega⟩) : Site I H) le_rfl).mul (quiet _)).smul _
    have z : ∑ b,piece t H F n univ b * Y b=0 := by
      refine Eq.trans ?_ zero
      apply sum_congr rfl
      intro b _
      rw [mul_assoc,Matrix.smul_mul,Finset.sum_mul]
      simp only [Matrix.smul_mul,Y]
    have e := isolate ht lt F hn Y q z (w 0)
    dsimp only [Y] at e
    have a := (smul_eq_zero.mp e).resolve_left (plane_ne _ ht lt _ _)
    have g := ih (by omega) (fun p => c (Fin.cons (w 0) p)) a (Fin.tail w)
    simpa using g

def uniform (I : Type*) : Mat I := fun _ _ => 1
theorem uniform_nonzero : uniform I≠0 := by
  intro a
  have b := congrArg (fun M : Mat I => M plus plus) a
  exact one_ne_zero b

theorem uniform_quiet (i : I) : Quiet (uniform I) (P i) := by
  unfold Quiet
  ext x y
  rw [right_P,left_P]
  rfl

theorem free_state (ht : 0<t) (lt : t<1) (E F : Finset (I×I)) (depth : n≤H+1)
    (c : (Fin n → Config I) → ℝ)
    (zero : (∑ w,c w • (Channel154.word
      (Channel154.attach t E (slab H F) (face H)) n w *ᵥ (fun _ => (1:ℝ))))=0)
    (w : Fin n → Config I) : c w=0 := by
  let J := Site I H
  let A := Channel154.attach t E (slab H F) (face H)
  have z : (∑ w,c w • (Channel154.word A n w * uniform J))=0 := by
    ext i j
    simp only [Matrix.sum_apply,Matrix.smul_apply]
    have h := congrFun zero i
    simp only [Finset.sum_apply,Pi.smul_apply] at h
    exact h
  dsimp only [A,J] at z
  rw [attach_eq] at z
  simp only [clear ht lt,mul_assoc,←Matrix.mul_smul ((forward t (slab H F))^n),←Finset.mul_sum] at z
  have u := (forward_unit ht lt (slab H F)).pow n
  exact seed_free ht lt E F n depth (uniform _) uniform_nonzero uniform_quiet c
    (u.mul_left_cancel (z.trans (mul_zero _).symm)) w

#print axioms seed_free
#print axioms free_state
end Contact154
