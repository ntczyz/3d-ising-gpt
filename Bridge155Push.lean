import Bridge155Beam
import Flip155Strip
open scoped Matrix BigOperators
open Finset Mirror150
noncomputable section
namespace Bridge155
variable {X : Type*} [Fintype X] [DecidableEq X] {n : ℕ}
variable (D : X → ℝ) (V : X → X → ℝ)

def grow (b e : X) (h : Line X (n+2) → ℝ) (u : Line X (n+1)) :=
  ∑ w : Line X n, strip D V b e w * h (corn b w e) * beam V (Fin.tail u) w

theorem grow_cons (b e j : X) (h : Line X (n+2) → ℝ) (u : Line X n) :
    grow D V b e h (Fin.cons j u)=glow D V b e h u := by
  simp [grow,glow,beam]

theorem glow_split (b e : X) (h : Line X (n+3) → ℝ) (u : Line X (n+1)) :
    glow D V b e h u =
      ∑ z, V b z * D z * V (u 0) z *
        grow D V z e (fun v => h (Fin.cons b v)) u := by
  rw [glow,line_sum]
  apply sum_congr rfl
  intro z _
  rw [grow,mul_sum]
  apply sum_congr rfl
  intro w _
  rw [strip_cons,show corn b (Fin.cons z w) e = Fin.cons b (corn z w e) by
    rw [corn,Flip155.snoc_cons],
    Fin.prod_univ_succ,Fin.cons_zero]
  simp only [beam,Fin.cons_succ,Fin.tail]
  ring

theorem tri_collect {Y : Type*} [Fintype Y] (s : X) (a d : Line X n)
    (g : Y → Line X (n+1) → ℝ) (f : Y → ℝ) :
    tri D V s n a d (fun u => ∑ i, f i * g i u) =
      ∑ i, f i * tri D V s n a d (g i) := by
  cases n with
  | zero => rfl
  | succ n =>
    simp only [tri,mul_sum,sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro w _
    ring

theorem tri_restrict (s : X) (a d : Line X n) (h g : Line X (n+1) → ℝ)
    (e : ∀ u, u 0=lastOf s a → h u=g u) :
    tri D V s n a d h = tri D V s n a d g := by
  cases n with
  | zero => exact e _ (lastOf_zero s a).symm
  | succ n =>
    simp only [tri]
    apply sum_congr rfl
    intro x _
    rw [e _ (by rw [corn_first,lastOf_succ])]

theorem tri_push (s b e : X) (a d : Line X n) (h : Line X (n+2) → ℝ) :
    tri D V s (n+1) (Fin.snoc a b) (Fin.snoc d e) h =
      tri D V s n a d (grow D V b e h) := by
  rw [show grow D V b e h =
    (fun u => ∑ w : Line X n, (strip D V b e w * h (corn b w e)) * beam V (Fin.tail u) w)
    from rfl,tri_collect D V s a d (fun w u => beam V (Fin.tail u) w)]
  simp [tri]

theorem tri_glow (s b e : X) (a d : Line X n) (h : Line X (n+3) → ℝ) :
    tri D V s n a d (glow D V b e h) =
      ∑ z, V b z * D z * V (lastOf s a) z *
        tri D V s (n+1) (Fin.snoc a z) (Fin.snoc d e) (fun v => h (Fin.cons b v)) := by
  simp only [tri_push]
  rw [←tri_collect D V s a d (fun z => grow D V z e (fun v => h (Fin.cons b v)))]
  apply tri_restrict
  intro u hu
  rw [glow_split,hu]

#print axioms tri_push
#print axioms tri_glow
end Bridge155
