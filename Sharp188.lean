import Next188
import One188
import Star188

/-! One-site tests and the precise scope of the closure.
Here r+1 is k, the order index on the normalized four-point band. -/
namespace Sharp188
open Cross188 Shell188
noncomputable section

def axial (r n : ℕ) : ℚ := 8*trim (r+1) (r+1) n

theorem axis_identity (r n : ℕ) :
    axial r n = 8*heights (n+1) (2*(r+1)) := by
  rw [axial,spec,axis]

theorem strict (r n : ℕ) : 0 < axial r n := by
  rw [axis_identity,heights]
  have h : 0 < Nat.choose (2*(r+1)+(n+1)) (2*(r+1)) := Nat.choose_pos (by omega)
  positivity

/-- Two sections have identical normalized rows through k and differ
by the one-site correction at order k. No functional of these rows
can give the order-k answer on both sections at this separation. -/
theorem no_fixed_rows (r n : ℕ) (f g : ℕ → ℕ → ℚ) (p q : ℚ)
    (same : ∀ a, a ≤ r+1 → ∀ j, f a j=g a j)
    (outer : q-p=axial r n)
    (predict : (Fin (r+2) → ℕ → ℚ) → ℚ) :
    ¬ (predict (fun a => f a.val)=p ∧ predict (fun a => g a.val)=q) := by
  have h : (fun a : Fin (r+2) => f a.val) = (fun a => g a.val) := by
    funext a j
    exact same _ (Nat.le_of_lt_succ a.isLt) j
  rw [h]
  rintro ⟨s,t⟩
  have eq : q=p := t.symm.trans s
  rw [eq,sub_self] at outer
  exact (strict r n).ne outer

def slant (n : ℕ) : ℚ :=
  56*heights (n+2) 4 - 32*heights (n+2) 3 - 16*heights (n+2) 1

theorem third_shell (n : ℕ) :
    J 1 n = 6*axial 1 n + 8*slant n := by
  rw [Next188.two_shell,axial,slant,trim,if_neg (by decide)]
  change _ = 6*(8*(heights (n+2) 4-heights (n+2) 3)) + _
  ring

theorem axial_one (k : ℕ) : axial k 0 = 8*(2*(k:ℚ)+3) := by
  rw [axis_identity,height_one]
  push_cast
  ring

theorem increments : axial 0 0=24 ∧ axial 1 0=40 ∧ slant 0=472 := by
  rw [axial_one,axial_one]
  norm_num [slant,heights,Nat.choose]

/-- Given the full inner two shells, a single third-shell coefficient
codes both populations. The baseline 138 has to be supplied separately. -/
theorem third_digit (s d : ℕ) (hs : s ≤ 6) (a : ℤ)
    (e : a = 138 + (s:ℤ)+21*d) :
    (a-138).toNat%21=s ∧ (a-138).toNat/21=d := by
  have t : a-138=((s+21*d:ℕ):ℤ) := by push_cast; omega
  rw [t,Int.toNat_natCast]
  omega

theorem q22_scalar (s d : ℕ) (hs : s ≤ 6) (a : ℤ)
    (e : a = 138+(s:ℤ)+21*d) (n : ℕ) :
    (s:ℚ)*axial 1 n + d*slant n =
      (((a-138).toNat%21:ℕ):ℚ)*axial 1 n + (((a-138).toNat/21:ℕ):ℚ)*slant n := by
  obtain ⟨x,y⟩ := third_digit s d hs a e
  rw [x,y]

theorem bulk_check :
    ((312-138:ℤ).toNat%21)=6 ∧ ((312-138:ℤ).toNat/21)=8 ∧
    (12968:ℚ)+6*axial 1 0+8*slant 0=16984 := by
  rw [increments.2.1,increments.2.2]
  norm_num
  decide

/-- The enumerated operator result and the one-input expression agree
without a numerical equality about the desired answer as an input. -/
theorem compare (n : ℝ) :
    (Star188.X:ℝ) + (n+3)*Star188.Y + (n+3)*(n+2)/2*Star188.Z =
    One188.value 32 n := by
  rw [Star188.all_distances,One188.value,show One188.single 32 = 6 by decide,
      show One188.twice 32 = 4 by decide]
  unfold Closure188.pair
  push_cast
  ring

#print axioms axis_identity
#print axioms strict
#print axioms no_fixed_rows
#print axioms third_shell
#print axioms axial_one
#print axioms increments
#print axioms third_digit
#print axioms q22_scalar
#print axioms bulk_check
#print axioms compare
end
end Sharp188
