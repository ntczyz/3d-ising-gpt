import CycleReturn132
namespace CycleCut132
open CycleTrace132 CycleLattice132 CycleReturn132
open scoped BigOperators Matrix
noncomputable section

def word {n : Nat} (a b : Spin) (mid : Fin n → Spin) :=
  headJoin a (lastJoin mid b)
theorem at_left (a b : Spin) (mid : Fin n → Spin) : word a b mid 0=a := rfl
theorem at_right (a b : Spin) (mid : Fin n → Spin) : word a b mid (Fin.last (n+1))=b := by
  change headJoin a (lastJoin mid b) (Fin.last n).succ=b
  simp only [headJoin,Fin.cons_succ,lastJoin,Fin.snoc_last]
theorem encoding (n : Nat) : Function.Bijective
    (fun q : Spin × Spin × (Fin n → Spin) => word q.1 q.2.1 q.2.2) := by
  let read := fun (x : Fin (n+2) → Spin) => (x 0,x (Fin.last (n+1)),Fin.init (Fin.tail x))
  have undo (q : Spin × Spin × (Fin n → Spin)) :
      read (word q.1 q.2.1 q.2.2)=q := by
    rcases q with ⟨a,b,g⟩
    change (word a b g 0,word a b g (Fin.last (n+1)),Fin.init (Fin.tail (word a b g)))=(a,b,g)
    rw [at_left,at_right]
    simp only [word,headJoin,lastJoin,Fin.tail_cons,Fin.init_snoc]
  have redo (x : Fin (n+2) → Spin) : word (read x).1 (read x).2.1 (read x).2.2=x := by
    change headJoin (x 0) (lastJoin (Fin.init (Fin.tail x)) (Fin.tail x (Fin.last n)))=x
    simp [headJoin,lastJoin]
  exact ⟨fun q r eqn => (undo q).symm.trans ((congrArg read eqn).trans (undo r)),
    fun x => ⟨read x,redo x⟩⟩

theorem before_end (a b : Spin) (mid : Fin n → Spin) (i : Fin (n+1)) :
    word a b mid i.castSucc=headJoin a mid i := by
  refine Fin.cases ?_ (fun j => ?_) i
  · rfl
  · change headJoin a (lastJoin mid b) j.castSucc.succ=headJoin a mid j.succ
    simp [headJoin,lastJoin]

theorem advance {n : Nat} (i : Fin n) : next i.castSucc=i.succ := by
  apply Fin.ext; simp only [next,Fin.val_add_one]
  split_ifs with h
  · have e := congrArg Fin.val h; simp at e; omega
  · rfl

theorem loop_split (M : Mat) (a b : Spin) (mid : Fin n → Spin) :
    cyclicProduct M (word a b mid)=chain M a b mid*M b a := by
  rw [cyclicProduct,Fin.prod_univ_castSucc]
  simp only [at_right,next,Fin.last_add_one,at_left,chain]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  rw [before_end]
  change M _ (word a b mid (next i.castSucc))=_
  rw [advance]
  rfl

def boundaryFactor (w : ℝ) (a : Spin) : ℝ := if a=1 then w^3 else 1
theorem seam (w : ℝ) (a b : Spin) :
    (T w b a)*w^(2*both a b)=boundaryFactor w a*boundaryFactor w b := by
  fin_cases a <;> fin_cases b <;> simp [boundaryFactor,T,both]
  ring

-- Cutting one internal bond and replacing it by two plus-neighbor boundary bonds
-- adds two unsatisfied bonds exactly for two occupied endpoints.
def joint (w : ℝ) (C : CycleLattice132.Ring (n+1)) (a b : Spin) :=
  ∑ mid : Fin n → Spin,w^(CubicSupport131.per (occupied C (word a b mid))+2*both a b)

theorem true_joint (w : ℝ) (C : CycleLattice132.Ring (n+1)) (a b : Spin) :
    joint w C a b=boundaryFactor w a*(T w^(n+1)) a b*boundaryFactor w b := by
  have each (mid : Fin n → Spin) :
      w^(CubicSupport131.per (occupied C (word a b mid))+2*both a b)=
      boundaryFactor w a*chain (T w) a b mid*boundaryFactor w b := by
    have energyId := energy C (word a b mid)
    have asProd : w^(CubicSupport131.per (occupied C (word a b mid)))=
        cyclicProduct (T w) (word a b mid) := by
      rw [energyId]; simp only [cyclicProduct,bond_weight,Finset.prod_pow_eq_pow_sum]
    rw [pow_add,asProd,loop_split,mul_assoc,seam]; ring
  unfold joint
  simp only [each,←Finset.sum_mul,←Finset.mul_sum,open_trace]

theorem open_total (w : ℝ) (C : CycleLattice132.Ring (n+1)) :
    (∑ a : Spin,∑ b : Spin,joint w C a b)=WalkConvergence131.q w (n+2) := by
  rw [open_q]; simp [Fin.sum_univ_two,true_joint,boundaryFactor,off,filled]; ring

theorem right_occupied (w : ℝ) (C : CycleLattice132.Ring (n+1)) :
    (∑ a : Spin,joint w C a 1)=WalkConvergence131.B w (n+2) := by
  rw [←(true_end w (n+1)).2]
  simp [Fin.sum_univ_two,true_joint,boundaryFactor,filled]; ring

theorem left_occupied (w : ℝ) (C : CycleLattice132.Ring (n+1)) :
    (∑ b : Spin,joint w C 1 b)=WalkConvergence131.B w (n+2) := by
  rw [←right_occupied w C]
  simp [Fin.sum_univ_two,true_joint,boundaryFactor,symmetric w (n+1)]; ring

theorem covariance_num (w : ℝ) (C : CycleLattice132.Ring (n+1)) :
    joint w C 1 1*WalkConvergence131.q w (n+2)-(WalkConvergence131.B w (n+2))^2=
      w^6*(b w)^(n+1) := by
  rw [←open_total w C,←right_occupied w C,←det_power]
  simp [Fin.sum_univ_two,true_joint,boundaryFactor,symmetric w (n+1)]
  ring

end
end CycleCut132
