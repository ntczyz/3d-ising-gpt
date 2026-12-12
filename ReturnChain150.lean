import ReturnLower150
import Mirror150Physical
import Mirror150Trunc
open Finset Mirror150 Tile148
open scoped Matrix BigOperators
noncomputable section
namespace Return150
variable {I : Type*} [Fintype I] [DecidableEq I]
variable {K : Sq (Config I)} {s : Config I → Bool} {h : Config I → ℝ} {L c : ℝ}

def process (n : ℕ) (K : Sq (Config I)) : List I → Sq (Config I)
  | [] => K
  | i::l => process n (cut K (pin i) n) l

def passed (s : Config I → Bool) : List I → Config I → Bool
  | [] => s
  | i::l => passed (fun x => s x && pin i x) l

def delta (c : ℝ) := 1 - Stable.chance c

theorem range_delta (c : ℝ) : 0 ≤ delta c ∧ delta c < 1 := by
  have k : 1 ≤ 1+c^2 := le_add_of_nonneg_right (sq_nonneg _)
  exact ⟨sub_nonneg.mpr (by
    unfold Stable.chance
    rw [←one_div]
    exact (div_le_one (by linarith : 0 < 1+c^2)).mpr k),sub_lt_self _ (by
    unfold Stable.chance; positivity)⟩

theorem supported_process (n : ℕ) (k : Supported K s) (l : List I) :
    Supported (process n K l) (passed s l) := by
  induction l generalizing K s with
  | nil => exact k
  | cons i _ ih => exact ih (supported_cut k (pin i) n)

theorem pass_major (n : ℕ) (pos : Positive K)
    (hv : ∀ x, 0≤h x) (big : Major K h) (l : List I) : Major (process n K l) h := by
  induction l generalizing K with
  | nil => exact big
  | cons i _ ih => exact ih (positive_cut pos (pin i) n) (upper pos hv big _ _)

theorem pass_minor (n : ℕ) (hl : 1≤L) (enough : 1 ≤ (1-(delta c)^n)*L)
    (l : List I) (distinct : l.Nodup)
    (stable : ∀ i ∈ l, Stable K (changeAt i) c)
    (hb : ∀ i ∈ l, ∀ x, h x ≤ c * h (changeAt i x))
    (supp : Supported K s) (hv : ∀ x, 0≤h x) (big : Minor K s h L) :
    Minor (process (n+1) K l) (passed s l) h L := by
  induction l generalizing K s with
  | nil => exact big
  | cons i l ih =>
    obtain ⟨notin,rest⟩ := List.nodup_cons.mp distinct
    have si := stable i (by simp)
    have hit : Hit K (pin i) h (delta c) := by
      intro x
      rw [delta,sub_sub_cancel]
      exact si.hit (change_twice i) (pin_self i) hv (hb i (by simp)) x
    have low := lower si.pos supp hv big hl hit
      (range_delta c).1 (range_delta c).2.le n enough
    have next (j : I) (hj : j ∈ l) : Stable (cut K (pin i) (n+1)) (changeAt j) c := by
      have ne : j ≠ i := fun e => notin (e ▸ hj)
      rw [cut_sum]
      exact (stable j (List.mem_cons_of_mem _ hj)).truncation (pin_other ne) _
    exact ih rest next (fun j hj => hb j (List.mem_cons_of_mem _ hj))
      (supported_cut supp _ _) low

theorem passed_iff (s : Config I → Bool) (l : List I) (x : Config I) :
    passed s l x = true ↔ s x=true ∧ ∀ i ∈ l, x i=false := by
  induction l generalizing s with
  | nil => simp [passed]
  | cons i l ih =>
    rw [passed,ih]
    simp [pin,and_assoc]

theorem retained (l : List I) : passed (fun _ => true) l Pauli149.plus=true :=
  (passed_iff ..).mpr ⟨rfl,fun _ _ => rfl⟩

theorem scalar_read (n : ℕ) (K : Sq (Config I)) (l : List I)
    (all : ∀ i, i ∈ l) (h : Config I → ℝ) :
    let o := Pauli149.plus (I:=I)
    (process n K l *ᵥ h) o = process n K l o o * h o := by
  have supp := supported_process n (K:=K) (s:=fun _ => true)
    (by intro x y e; contradiction) l
  dsimp only
  unfold Matrix.mulVec Matrix.dotProduct
  rw [sum_eq_single (Pauli149.plus (I:=I))]
  · intro y _ ne
    have bad : passed (fun _ => true) l y=false := by
      cases e : passed (fun _ => true) l y with
      | false => rfl
      | true => exact False.elim (ne (funext fun j => ((passed_iff ..).mp e).2 j (all j)))
    exact mul_eq_zero_of_left (supp _ _ bad) _
  · simp

#print axioms pass_major
#print axioms pass_minor
#print axioms scalar_read
end Return150
