import Separate154
open Mirror150 Tile148 Pauli149 Finset Matrix
open scoped BigOperators
noncomputable section
namespace Contact154
variable {I : Type*} [DecidableEq I] [Fintype I] {H n : ℕ} {t : ℝ}

theorem head_split (t : ℝ) (H : ℕ) (E F : Finset (I×I)) (n : ℕ)
    (c : (Fin (n+1) → Config I) → ℝ) :
    (∑ w,c w • normalized t (slab H F) (D t H E) (n+1) w) =
    ∑ b,piece t H F n univ b * (plane t E b • ∑ w : Fin n → Config I,
        c (Fin.cons b w) • normalized t (slab H F) (D t H E) n w) := by
  rw [Channel154.sum_cons]
  apply sum_congr rfl
  intro b _
  rw [Finset.smul_sum,Finset.mul_sum]
  apply sum_congr rfl
  intro w _
  rw [normalized,Fin.cons_zero,Fin.tail_cons,D,move_smul,piece,smul_mul_assoc,
    mul_smul_comm,mul_smul_comm,smul_comm]

theorem normalized_free (ht : 0<t) (lt : t<1) (E F : Finset (I×I)) (n : ℕ)
    (depth : n≤H+1) (c : (Fin n → Config I) → ℝ)
    (zero : (∑ w,c w • normalized t (slab H F) (D t H E) n w)=0)
    (w : Fin n → Config I) : c w=0 := by
  induction n with
  | zero =>
    rw [sum_eq_single w] at zero
    · rw [normalized] at zero
      exact (smul_eq_zero.mp zero).resolve_right one_ne_zero
    · exact fun i _ ne => False.elim (ne (Subsingleton.elim i w))
    · intro hn; exact (hn (mem_univ _)).elim
  | succ n ih =>
    have hn := Nat.le_of_succ_le_succ depth
    rw [head_split] at zero
    let Y := fun b : Config I => plane t E b • ∑ p : Fin n → Config I,
      c (Fin.cons b p) • normalized t (slab H F) (D t H E) n p
    have quiet (b : Config I) (j : I) : Quiet (Y b) (P ((j,⟨n,by omega⟩) : Site I H)) := by
      refine Quiet.smul (Quiet.sum _ _ (fun p _ => ?_)) _
      exact (past_quiet ht lt E F n p ((j,⟨n,by omega⟩) : Site I H) le_rfl).smul _
    have e := isolate ht lt F hn Y quiet zero (w 0)
    dsimp only [Y] at e
    have z := (smul_eq_zero.mp e).resolve_left (plane_ne _ ht lt _ _)
    have g := ih (by omega) (fun p => c (Fin.cons (w 0) p)) z (Fin.tail w)
    simpa using g

theorem free (ht : 0<t) (lt : t<1) (E F : Finset (I×I)) (depth : n≤H+1) :
    Channel154.Free (Channel154.attach t E (slab H F) (face H)) n := by
  intro c zero
  rw [attach_eq] at zero
  simp only [clear ht lt,←mul_smul_comm,←Finset.mul_sum] at zero
  have u := (forward_unit ht lt (slab H F)).pow n
  exact normalized_free ht lt E F n depth c (u.mul_left_cancel (zero.trans (mul_zero _).symm))

theorem obstruction (ht : 0<t) (lt : t<1) (size : 1<Fintype.card I) (E F : Finset (I×I))
    (depth : n≤H) :
    let A := Channel154.attach t E (slab H F) (face H)
    let B := Channel154.transfer (V t) A
    ¬∃ c, ∀ b : Config I × Config (Site I H) → ℝ,
      Channel154.observed B plus b (n+1) =
        ∑ d ∈ range (n+1),Channel154.poly A c (d+1) *ᵥ
          Channel154.observed B plus b (n-d) :=
  Channel154.physical_no_rule ht lt size (free ht lt E F (Nat.succ_le_succ depth))

#print axioms head_split
#print axioms normalized_free
#print axioms free
#print axioms obstruction
end Contact154
