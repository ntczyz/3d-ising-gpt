import Stride174Envelope
namespace Stride174
open Growth148 MovingPole148 PowerSeries Finset
open scoped BigOperators
noncomputable section
variable {a : ℕ → ℝ} {w r : ℕ}

def rowPoly (g : Idx w r → ℝ) (n : ℕ) (i : Fin (w+1)) : ℝ :=
  ∑ j : Fin (r+1),g (i,j) * (n:ℝ)^j.val

def mass (g : Idx w r → ℝ) (i : Fin (w+1)) := ∑ j : Fin (r+1),|g (i,j)|

theorem mass_nn (g : Idx w r → ℝ) (i : Fin (w+1)) : 0 ≤ mass g i :=
  sum_nonneg (fun _ _ => abs_nonneg _)

theorem row_upper (g : Idx w r → ℝ) (n : ℕ) (hn : 1 ≤ n) (i : Fin (w+1)) :
    |rowPoly g n i| ≤ mass g i * (n:ℝ)^r := by
  have h : (1:ℝ) ≤ n := by exact_mod_cast hn
  rw [mass,sum_mul]
  apply (abs_sum_le_sum_abs _ _).trans
  refine sum_le_sum (fun j _ => ?_)
  rw [abs_mul,abs_of_nonneg (pow_nonneg (Nat.cast_nonneg (α:=ℝ) n) j.val)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right h (Nat.le_of_lt_succ j.isLt))
    (abs_nonneg _)

theorem leading_row (g : Idx w r → ℝ) (nz : ∃ ij, g ij ≠ 0) :
    ∃ i : Fin (w+1), (∀ j, i < j → ∀ k, g (j,k) = 0) ∧
      ∃ δ : ℝ, 0 < δ ∧ ∃ L : ℕ, ∀ n ≥ L, δ ≤ |rowPoly g n i| := by
  let good := univ.filter (fun i : Fin (w+1) => ∃ k, g (i,k) ≠ 0)
  have ne : good.Nonempty := by
    obtain ⟨⟨i,k⟩,h⟩ := nz
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,k,h⟩⟩
  obtain ⟨i,hi,topi⟩ := exists_max_image good id ne
  refine ⟨i,?_,polynomial_lower (fun k : Fin (r+1) => k.val)
    Fin.val_injective (fun k => g (i,k)) (mem_filter.mp hi).2⟩
  intro j h k
  by_contra bad
  exact (not_le.mpr h) (topi j (mem_filter.mpr ⟨mem_univ _,k,bad⟩))

theorem peel (h : Moment a) (g : Idx w r → ℝ) (i : Fin (w+1))
    (high : ∀ j, i < j → ∀ k, g (j,k) = 0) (N : ℕ) :
    |rowPoly g (N+1) i| * a (top w N+i.val+1) ≤
      |∑ ij, g ij * coeff ℝ (N+1) (sectionJet a w r ij)| +
      (∑ j ∈ univ.erase i, mass g j) * ((N:ℝ)+1)^r * a (top w N+i.val) := by
  let term := fun j => rowPoly g (N+1) j * a (top w N+j.val+1)
  have idx (j : Fin (w+1)) : (w+1)*(N+1)+j.val=top w N+j.val+1 := by
    unfold top
    ring
  have eq : (∑ ij, g ij * coeff ℝ (N+1) (sectionJet a w r ij)) = ∑ j,term j := by
    rw [Fintype.sum_prod_type]
    simp only [sectionJet,coeff_mk,idx,term,rowPoly,sum_mul,mul_assoc]
  have lower : |∑ j ∈ univ.erase i,term j| ≤
      (∑ j ∈ univ.erase i, mass g j) * ((N:ℝ)+1)^r * a (top w N+i.val) := by
    rw [sum_mul,sum_mul]
    apply (abs_sum_le_sum_abs _ _).trans
    apply sum_le_sum
    intro j hj
    rcases lt_or_gt_of_ne (mem_erase.mp hj).1 with lt | gt
    · have le : top w N+j.val+1 ≤ top w N+i.val := by omega
      have u := row_upper g (N+1) (by omega) j
      rw [Nat.cast_succ] at u
      dsimp only [term]
      rw [abs_mul,abs_of_pos (h.pos _)]
      exact mul_le_mul u (h.mono le) (h.pos _).le ((abs_nonneg _).trans u)
    · simp [term,rowPoly,mass,high j gt]
  have rev := abs_sub_abs_le_abs_sub (term i) (∑ j, term j)
  have id : term i - ∑ j, term j = -(∑ j ∈ univ.erase i,term j) := by
    rw [←sum_erase_add univ term (mem_univ i), add_comm, sub_add_cancel_left]
  rw [id,abs_neg] at rev
  rw [eq,←abs_of_pos (h.pos (top w N+i.val+1)),←abs_mul]
  change |term i| ≤ _
  linarith only [rev,lower]

#print axioms leading_row
#print axioms peel
end
end Stride174
