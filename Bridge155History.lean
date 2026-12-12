import Bridge155Slab
open scoped Matrix BigOperators
open Finset Tile148 Contact154 Pauli149
noncomputable section
namespace Bridge155
variable {I : Type*} [Fintype I] [DecidableEq I] {H n : ℕ}
local notation "U" => Config I

theorem row_expand (t : ℝ) (F : Finset (I×I)) (u a : Line U (H+1)) (v : U) :
    row (plane t F) (V t) u v a =
      (∏ j, plane t F (a j)) * (∏ j, V t (u j) (a j)) *
        (V t v (a 0) * ∏ j : Fin H, V t (a j.castSucc) (a j.succ)) := by
  rw [row,prod_mul_distrib,prod_mul_distrib]
  congr 1
  rw [Fin.prod_univ_succ,before_zero]
  simp only [before_succ]

def scale (t : ℝ) (E : Finset (I×I)) (m : ℕ) (v : Line U n) :=
  ((2:ℝ)^Fintype.card I)^(m*n) * ∏ i, plane t E (v i)

theorem scale_ne {t : ℝ} (ht : 0<t) (lt : t<1) (E : Finset (I×I)) (m : ℕ) (v : Line U n) :
    scale t E m v ≠ 0 := by
  rw [scale]
  exact mul_ne_zero (by positivity) (prod_ne_zero_iff.mpr fun _ _ => plane_ne t ht lt E _)

theorem scale_succ (t : ℝ) (E : Finset (I×I)) (m : ℕ) (v : Line U (n+1)) :
    scale t E m v = (((2:ℝ)^Fintype.card I)^m * plane t E (v 0)) *
      scale t E m (Fin.tail v) := by
  rw [scale,scale,Nat.mul_succ,pow_add,Fin.prod_univ_succ]
  simp only [Fin.tail]
  ring

theorem attach_row (t : ℝ) (E F : Finset (I×I)) (v : U) (u a : Line U (H+1)) :
    Channel154.attach t E (slab H F) (face H) v (stack u) (stack a) =
      (((2:ℝ)^Fintype.card I)^(H+1) * plane t E v) *
        row (plane t F) (V t) u v a := by
  have e : (∏ i, (1+t*spin (v i)*spin (stack a (face H i)))) =
      2^Fintype.card I * V t v (a 0) := pair_factor t v (a 0)
  rw [Channel154.attach,Matrix.mul_diagonal,forward,Matrix.mul_diagonal,
    vertical,slab_plane,e,row_expand,prod_mul_distrib,prod_const,card_univ,Fintype.card_fin,
    pow_succ]
  ring

def history (t : ℝ) (E F : Finset (I×I)) (u : Line U (H+1)) (v : Line U n) :=
  (Channel154.word (Channel154.attach t E (slab H F) (face H)) n v *ᵥ
    (fun _ => (1:ℝ))) (stack u)

theorem history_succ (t : ℝ) (E F : Finset (I×I)) (u : Line U (H+1)) (v : Line U (n+1)) :
    history t E F u v =
      ∑ a : Line U (H+1), Channel154.attach t E (slab H F) (face H) (v 0) (stack u) (stack a) *
        history t E F a (Fin.tail v) := by
  rw [history,Channel154.word,←Matrix.mulVec_mulVec,Matrix.mulVec,Matrix.dotProduct,
    ←Equiv.sum_comp (stackEquiv I H)]
  rfl

theorem history_rect (t : ℝ) (E F : Finset (I×I)) (u : Line U (H+1)) (v : Line U n) :
    history t E F u v = scale t E (H+1) v * rect (plane t F) (V t) u v := by
  induction n generalizing u with
  | zero =>
    simp [history,Channel154.word,scale,rect_zero]
  | succ n ih =>
    rw [history_succ,scale_succ,rect_cons,mul_sum]
    apply sum_congr rfl
    intro a _
    rw [attach_row,ih]
    ring

theorem history_square (t : ℝ) (E F : Finset (I×I)) (u v : Line U (H+1)) :
    history t E F u v = scale t E (H+1) v * square (plane t F) (V t) (H+1) u v :=
  history_rect t E F u v

theorem history_div {t : ℝ} (ht : 0<t) (lt : t<1) (E F : Finset (I×I))
    (u : Line U (H+1)) (v : Line U n) :
    history t E F u v / scale t E (H+1) v = rect (plane t F) (V t) u v := by
  rw [history_rect,mul_div_cancel_left₀ _ (scale_ne ht lt E _ v)]

theorem history_swap {t : ℝ} (ht : 0<t) (lt : t<1) (E F : Finset (I×I))
    (u : Line U (H+1)) (v : Line U (n+1)) :
    history t E F u v / scale t E (H+1) v =
      history t E F v u / scale t E (n+1) u := by
  rw [history_div ht lt,history_div ht lt,rect_swap]

#print axioms scale_ne
#print axioms attach_row
#print axioms history_rect
#print axioms history_square
#print axioms history_div
#print axioms history_swap
end Bridge155
