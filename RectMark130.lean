import Degree130
import EdgeDisk130

open scoped BigOperators
noncomputable section
namespace RectGas130
variable {F : Type}
section Algebra
variable [CommRing F]

def marked (w : Bond → F) (a : Bond) (d : Finset Bond) :=
  (if a∈d then (-1:F) else 1)*(∏ e∈d,w e)

def spinSign (b : Bool) : F := if b then -1 else 1
def ends (s : Nat → Nat → Nat → Bool) : Bond → Bool × Bool
  | .x i j k => (s i j k,s (i+1) j k)
  | .y i j k => (s i j k,s i (j+1) k)
  | .z i j k => (s i j k,s i j (k+1))

theorem endpoints (X Y Z : Nat) (s : Nat → Nat → Nat → Bool) (a : Bond)
    (ha : a∈sites X Y Z) :
    (if a∈occupied X Y Z s then (-1:F) else 1)=
      spinSign (ends s a).1 * spinSign (ends s a).2 := by
  have local_id (x y : Bool) :
      (if xor x y=true then (-1:F) else 1)=spinSign x*spinSign y := by
    cases x <;> cases y <;> simp [spinSign]
  simp only [occupied,Finset.mem_filter,ha,true_and]
  cases a <;> exact local_id _ _

theorem signed_gas (X Y Z : Nat) (w : Bond → F) (u : Finset Bond) (a : Bond) :
    (∑ d : (grid X Y Z).Config u,marked w a d.val)=2*(grid X Y Z).Z w (u.erase a)-(grid X Y Z).Z w u := by
  rw [←EdgeDisk130.source]
  apply Finset.sum_congr rfl
  intro d _
  by_cases hit : a∈d.val
  · rw [EdgeDisk130.inside w hit]
    simp [marked,hit]
  · rw [marked,if_neg hit,one_mul]
    exact Finset.prod_congr rfl (fun x hx => (if_neg (fun (e : x=a) => hit (e ▸ hx))).symm)
theorem signed_shell (X Y Z : Nat) (root : Bool) (w : Bond → F) (a : Bond) :
    (∑ s : {s : vertices X Y Z → Bool // AllShell root s},
      marked w a (occupied X Y Z (extend s.val)))=
      2*(grid X Y Z).Z w ((inside X Y Z).erase a)-(grid X Y Z).Z w (inside X Y Z) := by
  refine (Fintype.sum_equiv (shellWall X Y Z root) _ (fun d => marked w a d.val) (fun _ => rfl)).trans ?_
  exact signed_gas _ _ _ _ _ _

theorem signed_free (X Y Z : Nat) (w : Bond → F) (a : Bond) :
    (∑ s : vertices X Y Z → Bool,marked w a (occupied X Y Z (extend s)))=
      2*(2*(grid X Y Z).Z w ((sites X Y Z).erase a)-(grid X Y Z).Z w (sites X Y Z)) := by
  calc
    _ = ∑ q : Bool × (grid X Y Z).Config (sites X Y Z),marked w a q.2.val :=
      Fintype.sum_equiv (spinWall X Y Z) _ _ (fun _ => rfl)
    _ = _ := by rw [Fintype.sum_prod_type]; simp [Fintype.sum_bool,signed_gas,two_mul]

end Algebra
variable [NormedField F]

theorem defect_from_budget (X Y Z : Nat) (w : Bond → F) (u : Finset Bond) (a : Bond)
    (h : DiskGas130.Budget (grid X Y Z) w (26/25)) :
    ‖1-(2*(grid X Y Z).Z w (u.erase a)-(grid X Y Z).Z w u)/(grid X Y Z).Z w u‖ ≤ 2/25 := by
  rw [←EdgeDisk130.source]
  by_cases ha : a∈u
  · convert EdgeDisk130.estimate (grid X Y Z) w (26/25) (by norm_num) h u a ha using 1
    norm_num
  · have nz := DiskGas130.zero_free (grid X Y Z) w _ (by norm_num) h u
    rw [EdgeDisk130.outside _ w ha, div_self nz,sub_self,norm_zero]
    norm_num
end RectGas130
end
