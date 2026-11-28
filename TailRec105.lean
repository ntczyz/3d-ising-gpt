import FreeState105
namespace TailRec105
open BigOperators Matrix TransferLimit104
noncomputable section

def Recur (f : ℕ → ℝ) (r : ℕ) (c : Fin r → ℝ) :=
  ∀ n,f (n+r)=∑ i : Fin r,c i*f (n+i.val)

def companion {r : ℕ} (c : Fin (r+1) → ℝ) : Matrix (Fin (r+1)) (Fin (r+1)) ℝ :=
  fun i j => if h : i.val+1<r+1 then (if j=⟨i.val+1,h⟩ then 1 else 0) else c j

def window (f : ℕ → ℝ) (r n : ℕ) (i : Fin r) := f (n+i.val)

theorem advance (f : ℕ → ℝ) (r : ℕ) (c : Fin (r+1) → ℝ) (rec : Recur f (r+1) c) (n : ℕ) :
    (companion c).mulVec (window f (r+1) n)=window f (r+1) (n+1) := by
  funext i
  by_cases h : i.val+1<r+1
  · simp [Matrix.mulVec,dotProduct,companion,h,window,show n+i.val+1=n+1+i.val by omega,Nat.add_assoc]
    congr 1; omega
  · have eq : n+1+i.val=n+(r+1) := by have := i.isLt; omega
    simpa [Matrix.mulVec,dotProduct,companion,h,window,eq] using (rec n).symm

theorem realization (f : ℕ → ℝ) (r : ℕ) (c : Fin (r+1) → ℝ) (rec : Recur f (r+1) c) :
    ∃ (T : Matrix (Fin (r+1)) (Fin (r+1)) ℝ) (a b : Fin (r+1) → ℝ),
      ∀ k,f k=propagate (r+1) T a b k := by
  let a := fun i : Fin (r+1) => if i=0 then (1:ℝ) else 0
  refine ⟨companion c,a,window f (r+1) 0,?_⟩
  have all (k : ℕ) : ((companion c)^k).mulVec (window f (r+1) 0)=window f (r+1) k := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ',←Matrix.mulVec_mulVec,ih,advance f r c rec]
  intro k
  simp [propagate,all,a,dotProduct,window]

theorem delay (f : ℕ → ℝ) (B r : ℕ) (c : Fin r → ℝ)
    (tail : ∀ n,B≤n → f (n+r)=∑ i : Fin r,c i*f (n+i.val)) :
    ∃ c' : Fin (B+r) → ℝ, Recur f (B+r) c' := by
  let j : Fin r ↪ Fin (B+r) := ⟨fun i => ⟨B+i.val,Nat.add_lt_add_left i.isLt B⟩,
    fun i k h => Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))⟩
  let c' := fun k : Fin (B+r) => ∑ i : Fin r,if k=j i then c i else 0
  refine ⟨c',fun n => ?_⟩
  have eq := tail (n+B) (Nat.le_add_left _ _)
  rw [←Nat.add_assoc,eq]
  simp only [c',Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp [ite_mul,j,Nat.add_assoc]

theorem after_fixed (B r : ℕ) : ∃ ε : ℝ,0<ε ∧ ∀ K,0<K → K<ε →
  ¬ ∃ c : Fin (r+1) → ℝ,∀ n,B≤n →
    FreeState105.correlation K (n+(r+1))=∑ i : Fin (r+1),c i*FreeState105.correlation K (n+i.val) := by
  obtain ⟨ε,hε,obs⟩ := FreeState105.obstruction (B+r+1)
  refine ⟨ε,hε,fun K hK hεK h => ?_⟩
  obtain ⟨c,tail⟩ := h
  obtain ⟨c',rec⟩ := delay _ B (r+1) c tail
  exact obs K hK hεK (realization _ (B+r) c' rec)

end
end TailRec105
