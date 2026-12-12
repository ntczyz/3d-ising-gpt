import Weight164Cube
open Finset Classical
open scoped BigOperators
noncomputable section
namespace Weight164

def mark (a : Fin 12) (j : Fin 11) : ℕ := if a.val = j.val then 1 else 0
def copies (v : Code) (j : Fin 11) :=
  mark v.2.1 j + mark v.2.2.1 j + mark v.2.2.2 j

theorem mark_prod (t : ℝ) (a : Fin 12) :
    (∏ j : Fin 11, (atom t j.castSucc) ^ mark a j) = atom t a := by
  by_cases h : a.val < 11
  · let i : Fin 11 := ⟨a.val,h⟩

    rw [prod_eq_single i]
    · simp [mark,i]

    · intro b _ bne
      have e : a.val ≠ b.val := fun t => bne (Fin.ext t.symm)
      simp [mark,e]
    · simp
  · have w : a = 11 := Fin.ext (show a.val = 11 by omega)
    rw [w]
    have u (j : Fin 11) : mark 11 j = 0 := by
      have n : (11:ℕ) ≠ j.val := (Nat.ne_of_lt j.isLt).symm
      exact if_neg n
    simp only [u,pow_zero,prod_const_one]
    rfl

theorem decode_prod (v : Code) (t : ℝ) :
    decode v t = 8 * t^v.1.val *
      ∏ j : Fin 11, (atom t j.castSucc) ^ copies v j := by
  simp only [decode,copies,pow_add,prod_mul_distrib,mark_prod,mul_assoc]

variable {n m : ℕ}
abbrev Leaf (n m : ℕ) := Fin (m+1) × (Fin n → Block)
abbrev Tag (n m : ℕ) := Fin (m+6*n+1) × (Fin 11 → Fin (3*n+1))

def tag (u : Leaf n m) : Tag n m :=
  let v := fun i => code (label (u.2 i))
  (⟨u.1.val + ∑ i, (v i).1.val, by
      have l : ∑ i, (v i).1.val ≤ ∑ _ : Fin n, 6 :=
        sum_le_sum (fun i _ => Nat.le_of_lt_succ (v i).1.isLt)
      simp [mul_comm n] at l
      omega⟩,
   fun j => ⟨∑ i, copies (v i) j, by
      have w (a : Fin 12) : mark a j ≤ 1 := by unfold mark; split <;> decide
      have l : ∑ i, copies (v i) j ≤ ∑ _ : Fin n, 3 := by
        apply sum_le_sum
        intro i _
        unfold copies
        exact Nat.add_le_add (Nat.add_le_add (w _) (w _)) (w _)
      simp [mul_comm n] at l
      omega⟩)

def readTag (s : Tag n m) (t : ℝ) :=
  (8:ℝ)^n * t^s.1.val * ∏ j : Fin 11, (atom t j.castSucc)^((s.2 j).val)

def leaf (u : Leaf n m) (t : ℝ) :=
  t^u.1.val * ∏ i, localSum (u.2 i) t

theorem factor_leaf (u : Leaf n m) : leaf u = readTag (tag u) := by
  funext t
  simp only [leaf,cube,decode_prod,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,
    prod_pow_eq_pow_sum,readTag,tag,pow_add]
  rw [prod_comm]
  simp only [prod_pow_eq_pow_sum]
  ring

theorem leaf_bound (n m : ℕ) (L : Finset (Leaf n m)) :
    (L.image leaf).card ≤ (m+6*n+1)*(3*n+1)^11 := by
  have h : L.image leaf ⊆ univ.image (readTag (n:=n) (m:=m)) := by
    intro y hy
    obtain ⟨u,_,rfl⟩ := mem_image.mp hy
    exact mem_image.mpr ⟨tag u,mem_univ _,(factor_leaf u).symm⟩
  apply (card_le_card h).trans
  apply card_image_le.trans
  simp [Tag,Fintype.card_prod,Fintype.card_fun]

#print axioms factor_leaf
#print axioms leaf_bound
end Weight164

