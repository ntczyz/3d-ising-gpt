import Corner157Read
open Finset Tile148 Mirror150 Bridge155 Corner155 Corner156 Flip155
open scoped Matrix BigOperators
noncomputable section
namespace Corner157
variable {I : Type*} [Fintype I] [DecidableEq I] {t : ℝ} {n : ℕ}
local notation "U" => Config I
local notation "L" => Line (Config I)

open Classical in
def patch (t : ℝ) (F : Finset (I×I)) (c : U) (i : I) (Z : Sq (L (n+1)))
    (u v : L n) (x y : U) :=
  let e := fun a b => extract t F c Z (Fin.cons a u) (Fin.cons b v)
  if visible t c x y then e x y else
    if x i=y i then
      (2*(1+t^2)*e x (toggle i y))/(1-t^2) - e (toggle i x) (toggle i y)
    else
      (1-t^2)*(e x (toggle i y)+e (toggle i x) y)/(2*(1+t^2))

def recover (t : ℝ) (F : Finset (I×I)) (c : U) (i : I) (Z : Sq (L (n+1))) :
    Sq (L (n+1)) :=
  fun u v => patch t F c i Z (Fin.tail u) (Fin.tail v) (u 0) (v 0)

theorem patch_ok (ht : 0<t) (lt : t<1) (F : Finset (I×I)) (c : U) (i : I)
    (s : ℝ) (u v : L n) (x y : U) :
    patch t F c i (Corner156.fold (dressed t F c (n+1)) s) u v x y=atHeads t F u v x y := by
  unfold patch
  dsimp only
  split
  · exact readable ht lt F s u v (by assumption)
  · rename_i h
    split
    · rename_i e
      rw [readable ht lt F s u v (next_right ht lt i h),
        readable ht lt F s u v (both ht lt i h e),←same_pair t F u v i x y e,
        mul_div_cancel_left₀ _ (show 1-t^2 ≠ 0 from by nlinarith),add_sub_cancel_right]
    · rename_i e
      rw [readable ht lt F s u v (next_right ht lt i h),
        readable ht lt F s u v (next_left ht lt i h),diff_pair t F u v i x y e,
        mul_div_cancel_left₀ _ (show 2*(1+t^2) ≠ 0 from by positivity)]

theorem recover_ok (ht : 0<t) (lt : t<1) (F : Finset (I×I)) (c : U) (i : I)
    (s : ℝ) (n : ℕ) :
    recover t F c i (Corner156.fold (dressed t F c (n+1)) s) =
      square (Pauli149.plane t F) (V t) (n+1) := by
  ext u v
  rw [recover,patch_ok ht lt,atHeads,Fin.cons_self_tail,Fin.cons_self_tail]

#print axioms patch_ok
#print axioms recover_ok
end Corner157
