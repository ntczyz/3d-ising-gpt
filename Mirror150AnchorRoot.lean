import Mirror150AnchorChain
open scoped BigOperators Matrix
open Finset Pauli149 Tile148 Return150 IsingPair150
noncomputable section
namespace Mirror150.Anchor
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {t q α : ℝ} {E : Finset (I × I)} {h : Config I → ℝ}

theorem increase (M : Mat I) (m : Positive M) (strict : 0 < M plus plus)
    (n : ℕ) (l : List I) {x y : ℝ} (hx : 0≤x) (lt : x<y) :
    test (n+1) l M x < test (n+1) l M y := by
  have k (l : List I) (U V : Mat I) (a : Below U V) (s : U plus plus < V plus plus) :
      process (n+1) U l plus plus < process (n+1) V l plus plus := by
    induction l generalizing U V with
    | nil => exact s
    | cons i _ ih =>
      obtain ⟨a',s'⟩ := cmp_cut a s (pin i) rfl n
      exact ih _ _ a' s'
  exact k l (x • M) (y • M)
    ⟨fun i j => mul_nonneg hx (m i j),
     fun i j => mul_le_mul_of_nonneg_right lt.le (m i j)⟩
    (mul_lt_mul_of_pos_right lt strict)

theorem certified (eig : PositivePair t q E α h)
    (ht : 0<t) (lt : t<1) (hq : 1≤q) (hc : compatible q t)
    (d n : ℕ) (a : I) (l : List I) (all : ∀ i, i=a ∨ i ∈ l)
    (nd : (a::l).Nodup) (hd : orderOK E d {a} l) :
    ∃ z, IsRoot (anchor (T t q E) a) l (n+2) z ∧
      (∀ w, IsRoot (anchor (T t q E) a) l (n+2) w → w=z) ∧
      1 ≤ α*z ∧ α*z ≤ loss (q^d) (n+1) := by
  let L := loss (q^d) (n+1)
  let M := anchor (T t q E) a
  have nn : Positive M := anchor_pos (fun x y => (entry_pos _ _ ht lt hq E x y).le) _
  have strict : 0 < M plus plus := by
    simp only [M,anchor,gate,Matrix.diagonal_mul,Matrix.mul_diagonal,both,Matrix.of_apply]
    have ok : pin a plus=true := rfl
    rw [if_pos ok,one_mul,mul_one]
    exact add_pos (entry_pos t q ht lt hq E _ _) (entry_pos t q ht lt hq E _ _)
  have hl : 1≤L := (loss_spec _ _).elim le_of_lt (fun e => e.1.le)
  have lo := low eig ht lt hq (n+2) a l all
  have hi : L ≤ test (n+2) l M (L/α) := by
    refine high eig ht lt hq hc d (n+1) a l all nd hd L hl ?_
    have r := range_delta (q^d)
    have f := pow_lt_one r.1 r.2 (Nat.succ_ne_zero n)
    exact (mul_inv_cancel (sub_pos.mpr f).ne').symm.le
  have interval : α⁻¹ ≤ L/α := by
    rw [←one_div]
    exact div_le_div_of_nonneg_right hl eig.root.le
  obtain ⟨z,⟨u,v⟩,eq⟩ := intermediate_value_Icc interval
    (continuous_test M (n+2) l).continuousOn (show (1:ℝ) ∈ _ from ⟨lo,hl.trans hi⟩)
  have pos := lt_of_lt_of_le (inv_pos.mpr eig.root) u
  refine ⟨z,⟨pos,eq⟩,?_,?_,?_⟩
  · intro w hw
    rcases lt_trichotomy w z with b|b|b
    · exact (ne_of_lt (increase M nn strict (n+1) l hw.1.le b) (hw.2.trans eq.symm)).elim
    · exact b
    · exact (ne_of_lt (increase M nn strict (n+1) l pos.le b) (eq.trans hw.2.symm)).elim
  · rw [←one_div] at u
    rw [mul_comm]
    exact (div_le_iff eig.root).mp u
  · rw [mul_comm]
    exact (le_div_iff eig.root).mp v

#print axioms increase
#print axioms certified
end Mirror150.Anchor
