import Bridge158Bits
open Finset Flip158 Tile148
open scoped BigOperators Matrix
noncomputable section
namespace Bridge158
variable {n : ℕ} {b : ℝ}

def recover (s : Finset (Pos n)) : L n := fun i j => decide (some (i,j) ∈ s)

theorem decoded (b : ℝ) (w : L n) : recover (negatives b w) = w := by
  funext i j
  simp [recover,negatives,bits]

theorem located (s : Finset (Pos n)) :
    (∏ p : Pos n, spin (decide (p∈s))) = (-1:ℝ)^s.card := by
  simp only [spin,decide_eq_true_eq,←prod_filter]
  simp

theorem encoded (hb : b^2=1) (s : Finset (Pos n))
    (valid : (-1:ℝ)^s.card = b * (-1:ℝ)^n) :
    negatives b (recover s)=s := by
  have e := (sign_prod hb (recover s)).trans (valid.symm.trans (located s).symm)
  rw [Fintype.prod_option,Fintype.prod_option] at e
  have q : (∏ p : Fin n × Bool, spin (decide (some p∈s))) ≠ 0 := by
    apply prod_ne_zero_iff.mpr
    intro p _
    cases decide (some p∈s) <;> norm_num [spin]
  have g : spin (bits b (recover s) none) = spin (decide (none∈s)) :=
    mul_right_cancel₀ q e
  have same : bits b (recover s) none = decide (none∈s) := by
    cases h : bits b (recover s) none <;> cases k : decide (none∈s) <;>
      norm_num [spin,h,k] at g ⊢
  ext p
  cases p with
  | none => simp [negatives,same]
  | some z => simp [negatives,bits,recover]

def level (n k : ℕ) : ℝ := 2*n+1-2*k

theorem eigen_level (hb : b^2=1) (k : ℕ) (w : L n) :
    eigen b w = level n k ↔ (negatives b w).card=k := by
  rw [sum_weight hb,level]
  constructor
  · intro h
    have z : ((negatives b w).card:ℝ) = k := by linarith
    exact_mod_cast z
  · intro e
    rw [e]

def labels (b : ℝ) (n k : ℕ) := univ.filter (fun w : L n => eigen b w = level n k)

theorem count_valid (hb : b^2=1) (n k : ℕ) (valid : (-1:ℝ)^k=b*(-1:ℝ)^n) :
    (labels b n k).card = (2*n+1).choose k := by
  have mem (w : L n) : w ∈ labels b n k ↔ (negatives b w).card=k := by
    simp [labels,eigen_level hb]
  rw [←pos_card n,←card_univ,←card_powersetCard]
  apply card_bij (fun w _ => negatives b w)
  · intro w hw
    exact mem_powersetCard.mpr ⟨subset_univ _,(mem w).mp hw⟩
  · intro w _ v _ e
    simpa only [decoded] using congrArg recover e
  · intro s hs
    have hk := (mem_powersetCard.mp hs).2
    have e := encoded hb s (by rw [hk,valid])
    exact ⟨recover s,(mem _).mpr (by rw [e,hk]),e⟩

theorem count (hb : b^2=1) (n k : ℕ) :
    (labels b n k).card = if (-1:ℝ)^k=b*(-1:ℝ)^n then (2*n+1).choose k else 0 := by
  split
  · exact count_valid hb n k ‹_›
  · rename_i h
    rw [card_eq_zero]
    apply eq_empty_iff_forall_not_mem.mpr
    intro w hw
    have eq := (eigen_level hb k w).mp (mem_filter.mp hw).2
    exact h (eq ▸ product_weight hb w)

#print axioms encoded
#print axioms count
end Bridge158
