import Bridge152Average
open scoped BigOperators
open Finset Tile148 Pauli149 Mirror150 Return150 Words151 Words151Rank Fold151Rank Restart151 Bridge151
noncomputable section
namespace Bridge152
variable {I : Type*} [Fintype I] [DecidableEq I]

def average (M : Mat I) (z : ℝ) (R : ℕ) (l : List I) (k : ℕ) (F : Path I → ℝ) :=
  total M z R l (k+1) F / total M z R l (k+1) span

theorem prefix_error {t q z : ℝ} (ht : 0<t) (lt : t<1) (hq : 1≤q) (hc : compatible q t)
    (E : Finset (I × I)) (D : ℕ) (hd : ∀ i, degree E i ≤ D)
    (u w : List I) (nd : (u++w).Nodup) (all : ∀ i, i∈u++w)
    (n : ℕ) (root : IsRoot (T t q E) (u++w) (n+2) z)
    (k b : ℕ) (A : Finset I) (subset : A ⊆ w.toFinset)
    (f : Test I) (hf : ∀ m s x, |f m s x|≤1) :
    let B := budget (factor q D) (loss (q^(D+2)) (n+1))
    |average (T t q E) z (n+2) (u++w) k
      (joint t q ht lt (zero_lt_one.trans_le hq) E b A f)| ≤
      2 * b * B * (1-1/B)^u.length := by
  intro B
  have dis := (List.nodup_append.mp nd).2.2
  have skip (i : I) (hi : i∈A) : i ∉ u :=
    fun hu => List.disjoint_left.mp dis hu (List.mem_toFinset.mp (subset hi))
  have nn : Positive (T t q E) := fun i j => (entry_pos t q ht lt hq E i j).le
  have pos := span_pos nn root.1 (Nat.succ_pos k) root.2
  have h := total_estimate all skip t q ht lt (zero_lt_one.trans_le hq) E (n+2) k root.1.le b hf
  rw [average,abs_div,abs_of_pos pos]
  refine le_trans (div_le_div_of_nonneg_right h pos.le) ?_
  have bound := tail_bound ht lt hq hc E D hd u w nd all n root k
  rw [mul_div_assoc,mul_assoc (2*(b:ℝ)) B]
  exact mul_le_mul_of_nonneg_left bound (by positivity)

theorem solve_block (t q : ℝ) (ht : 0<t) (lt : t<1) (hq : 1≤q) (hc : compatible q t)
    (E : Finset (I × I)) (D : ℕ) (hd : ∀ i, degree E i ≤ D)
    (u w : List I) (nd : (u++w).Nodup) (all : ∀ i, i∈u++w) (n : ℕ) :
    let B := budget (factor q D) (loss (q^(D+2)) (n+1))
    ∃ z, IsRoot (T t q E) (u++w) (n+2) z ∧
      (∀ y, IsRoot (T t q E) (u++w) (n+2) y → y=z) ∧
      ∀ (k b : ℕ) (A : Finset I), A ⊆ w.toFinset →
        ∀ f : Test I, (∀ m s x, |f m s x|≤1) →
        |average (T t q E) z (n+2) (u++w) k
          (joint t q ht lt (zero_lt_one.trans_le hq) E b A f)| ≤
        2 * b * B * (1-1/B)^u.length := by
  obtain ⟨_,_,_,_,z,zp,_⟩ := Return150.solve t q ht lt hq hc E D hd (u++w) all nd
  exact ⟨z n,(zp n).1,(zp n).2.1,prefix_error ht lt hq hc E D hd u w nd all n (zp n).1⟩

theorem entire_suffix {t q z : ℝ} (ht : 0<t) (lt : t<1) (hq : 1≤q) (hc : compatible q t)
    (E : Finset (I × I)) (D : ℕ) (hd : ∀ i, degree E i ≤ D)
    (u w : List I) (nd : (u++w).Nodup) (all : ∀ i, i∈u++w)
    (n : ℕ) (root : IsRoot (T t q E) (u++w) (n+2) z)
    (k b : ℕ) (f : Test I) (hf : ∀ m s x, |f m s x|≤1) :
    let B := budget (factor q D) (loss (q^(D+2)) (n+1))
    |average (T t q E) z (n+2) (u++w) k
      (joint t q ht lt (zero_lt_one.trans_le hq) E b w.toFinset f)| ≤
      2 * b * B * (1-1/B)^u.length :=
  prefix_error ht lt hq hc E D hd u w nd all n root k b _ (Subset.refl _) f hf

#print axioms prefix_error
#print axioms solve_block
#print axioms entire_suffix
end Bridge152
