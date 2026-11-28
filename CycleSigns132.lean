import CycleLattice132
namespace CycleSigns132
open Sparse57 (Point)
open Incident102 (Edge tip)
open CutCount131 CubicSupport131 CycleTrace132 CycleLattice132
open scoped BigOperators Matrix
noncomputable section

def sites : Fin 4 → Point := ![(0,0,0),(1,0,0),(1,1,0),(0,1,0)]
def bonds : Fin 4 → Edge := ![((0,0,0),0),((1,0,0),1),((0,1,0),0),((0,0,0),1)]
def square : CycleLattice132.Ring 3 where
  site := sites
  bond := bonds
  sites_inj := by unfold Function.Injective; decide
  bonds_inj := by unfold Function.Injective; decide
  ends := by decide
  induced := by decide

-- A negative bond is satisfied when its endpoints disagree. Every positive exterior
-- bond still contributes to the ordinary cubic edge boundary.
def signedPer (negative : Finset Edge) (s : Finset Point) :=
  (boundary s\negative).card+(negative\boundary s).card
def negAdjacent : Finset Edge := {bonds 0,bonds 1}
def negOpposite : Finset Edge := {bonds 0,bonds 2}
def spectrum (negative : Finset Edge) : Multiset Nat :=
  (carrier square).powerset.val.map (signedPer negative)
def signedZ (w : ℝ) (negative : Finset Edge) :=
  ∑ s∈(carrier square).powerset,w^(signedPer negative s)
theorem eval_spectrum (w : ℝ) (negative : Finset Edge) :
    signedZ w negative=((spectrum negative).map (fun i => w^i)).sum := by
  simp only [signedZ,spectrum,Finset.sum_eq_multiset_sum,Multiset.map_map,Function.comp_def]

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem adjacent_hist : spectrum negAdjacent=
    ({2,4,6,6,8,10,10,10,10,10,10,12,14,14,16,18}:Multiset Nat) := by decide
set_option maxRecDepth 15000 in
set_option maxHeartbeats 3000000 in
theorem opposite_hist : spectrum negOpposite=
    ({2,6,6,6,6,8,8,10,10,12,12,14,14,14,14,18}:Multiset Nat) := by decide

-- Both sign patterns have positive total loop sign; their physical spin sums differ.
theorem pinned_gap (w : ℝ) : signedZ w negAdjacent-signedZ w negOpposite=
    w^4*(1-w^2)^2*(1-w^4)^2 := by
  rw [eval_spectrum,eval_spectrum,adjacent_hist,opposite_hist]
  simp
  ring
theorem pinned_order (w : ℝ) (hw : 0<w) (w1 : w<1) : signedZ w negOpposite<signedZ w negAdjacent := by
  apply sub_pos.mp; rw [pinned_gap]
  exact mul_pos (mul_pos (pow_pos hw _) (pow_pos (sub_pos.mpr (pow_lt_one hw.le w1 (by decide))) _))
    (pow_pos (sub_pos.mpr (pow_lt_one hw.le w1 (by decide))) _)

-- With no exterior bonds and zero field, the two Walsh channels compose separately.
-- This kernel divides the free-spin bond weight by 2 cosh K, so its eigenvalues are 1 and t.
def H (t : ℝ) : Mat := !![(1+t)/2,(1-t)/2;(1-t)/2,(1+t)/2]
theorem product_free (s t : ℝ) : H s*H t=H (s*t) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [H,Matrix.mul_apply,Fin.sum_univ_two] <;> ring
theorem identity_free : H 1=(1:Mat) := by
  ext i j; fin_cases i <;> fin_cases j <;> norm_num [H]
theorem signed_free (l : List ℝ) : (l.map H).prod=H l.prod := by
  induction l with
  | nil => simp [identity_free]
  | cons t l ih => simp [ih,product_free]
theorem parity_free (l : List ℝ) : ((l.map H).prod).trace=1+l.prod := by
  rw [signed_free]; simp [H,Matrix.trace,Fin.sum_univ_two]

def reversed (w : ℝ) : Mat := !![w,w^2;w^2,w^5]
theorem commutator (w : ℝ) : (T w*reversed w) 0 1-(reversed w*T w) 0 1=
    w^2*(1-w^2)*(1-w^4) := by
  simp [T,reversed,Matrix.mul_apply,Fin.sum_univ_two]; ring
theorem gap_is_square (w : ℝ) : signedZ w negAdjacent-signedZ w negOpposite=
    ((T w*reversed w) 0 1-(reversed w*T w) 0 1)^2 := by rw [commutator,pinned_gap]; ring

end
end CycleSigns132
