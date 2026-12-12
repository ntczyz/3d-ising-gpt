import Bridge157
open Finset Mirror150 Bridge155
open scoped BigOperators Matrix
noncomputable section
namespace Bridge157
variable {X : Type*} [Fintype X] [DecidableEq X] {n : ℕ}

def cut (M : Sq (Line X (n+1))) (a b : X) : Sq (Line X n) :=
  fun u v => M (Fin.cons a u) (Fin.cons b v)

theorem cut_ext {M N : Sq (Line X (n+1))} (e : ∀ a b,cut M a b=cut N a b) : M=N := by
  ext u v
  have h := congrArg (fun A : Sq (Line X n) => A (Fin.tail u) (Fin.tail v)) (e (u 0) (v 0))
  simpa only [cut,Fin.cons_self_tail] using h

theorem cut_blocks (H : X → Sq (Line X n)) (a b : X) :
    cut (blocks H) a b = if a=b then H a else 0 := by
  ext u v
  split <;> simp_all [cut,blocks]

theorem cut_left (H : X → Sq (Line X n)) (M : Sq (Line X (n+1))) (a b : X) :
    cut (blocks H * M) a b = H a * cut M a b := by
  ext u v
  rw [cut,Matrix.mul_apply,line_sum]
  simp only [blocks,Fin.cons_zero,Fin.tail_cons,ite_mul,zero_mul]
  rw [sum_eq_single a]
  · simp [Matrix.mul_apply,cut]
  · intro y _ ne
    simp [Ne.symm ne]
  · intro h
    exact (h (mem_univ _)).elim

theorem cut_right (H : X → Sq (Line X n)) (M : Sq (Line X (n+1))) (a b : X) :
    cut (M * blocks H) a b = cut M a b * H b := by
  ext u v
  rw [cut,Matrix.mul_apply,line_sum]
  simp only [blocks,Fin.cons_zero,Fin.tail_cons,mul_ite,mul_zero]
  rw [sum_eq_single b]
  · simp [Matrix.mul_apply,cut]
  · intro y _ ne
    simp [ne]
  · intro h
    exact (h (mem_univ _)).elim

theorem blocks_mul (R T : X → Sq (Line X n)) :
    blocks R * blocks T = blocks (fun a => R a * T a) := by
  apply cut_ext
  intro a b
  rw [cut_left,cut_blocks,cut_blocks]
  split <;> simp

theorem blocks_tr (R : X → Sq (Line X n)) :
    (blocks R)ᵀ = blocks (fun a => (R a)ᵀ) := by
  ext u v
  by_cases h : u 0=v 0
  · simp [blocks,h]
  · simp [blocks,h,Ne.symm h]

theorem blocks_one :
    blocks (fun _ : X => (1 : Sq (Line X n))) = 1 := by
  apply cut_ext
  intro a b
  ext u v
  rw [cut_blocks]
  by_cases h : a=b
  · subst b
    simp [cut,Matrix.one_apply]
  · simp [cut,Matrix.one_apply,h]

theorem blocks_ortho {R : X → Sq (Line X n)} (o : ∀ a, R a * (R a)ᵀ=1) :
    blocks R * (blocks R)ᵀ=1 := by
  rw [blocks_tr,blocks_mul]
  simp only [o,blocks_one]

#print axioms cut_left
#print axioms cut_right
#print axioms blocks_ortho
end Bridge157
