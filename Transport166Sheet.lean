import Transport166Reflect
open Gate165 Finset
open scoped BigOperators
noncomputable section
namespace Transport166

def sw (d u v : Bool) (x : State Port) : State Port := fun i =>
  if perm d i=i then x i else xor (x i) (if i.val<4 then u else v)

theorem same_face (d : Bool) (i : Port) : (perm d i).val<4 ↔ i.val<4 := by
  cases d <;> fin_cases i <;> decide

def balancedDiag (d : Bool) (x : State Port) := ∀ i,perm d i≠i → x (perm d i)≠x i

theorem swap_equal (d u v : Bool) (x : State Port) (h : balancedDiag d x) :
    sw d (!u) (!v) x = sw d u v x ∘ perm d := by
  funext i
  by_cases g : perm d i=i
  · simp [sw,g]
  have a : i≠perm d i := Ne.symm g
  have b : x (perm d i) = !(x i) := by
    have e := h i g
    cases r : x i <;> cases s : x (perm d i) <;> simp_all
  simp only [sw,Function.comp_apply,g,if_false,invol d i,a,b,same_face]
  cases x i <;> cases u <;> cases v <;> split <;> rfl

theorem invariant (t : ℝ) (d u v : Bool) (x : State Port) (h : balancedDiag d x) :
    Gate165.cube t (sw d (!u) (!v) x) = Gate165.cube t (sw d u v x) := by
  rw [swap_equal d u v x h,physical]

def weight (t : ℝ) (d : Bool) (x : State Port) (u v : Bool) :=
  Gate165.cube t (sw d u v x)

theorem ising (t : ℝ) (d u v : Bool) (x : State Port) (h : balancedDiag d x) :
    weight t d x u v =
    if u=v then weight t d x false false else weight t d x false true := by
  cases u <;> cases v
  · rfl
  · rfl
  · exact invariant t d false true x h
  · exact invariant t d false false x h

variable {V E : Type*} [Fintype E] [Fintype V] [DecidableEq V]

theorem sheet (t : ℝ) (a b : E → V) (d : E → Bool) (x : E → State Port)
    (h : ∀ e, balancedDiag (d e) (x e)) :
    (∑ u : V → Bool, ∏ e, weight t (d e) (x e) (u (a e)) (u (b e))) =
    ∑ u : V → Bool, ∏ e, if u (a e)=u (b e) then weight t (d e) (x e) false false
                                              else weight t (d e) (x e) false true := by
  refine sum_congr rfl (fun u _ => prod_congr rfl (fun e _ => ?_))
  exact ising _ _ _ _ _ (h e)

#print axioms swap_equal
#print axioms invariant
#print axioms ising
#print axioms sheet
end Transport166
