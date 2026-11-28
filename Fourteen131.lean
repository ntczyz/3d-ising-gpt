import BrickTable131

namespace Fourteen131
open CubicSupport131 Linked131 PowerSeries
open scoped BigOperators
noncomputable section

/-- The accumulated second differences in all three axes over positive
side lengths whose sum is at most five. -/
def combine (f : ℕ → ℕ → ℕ → ℝ) : ℝ :=
  10*f 1 1 1-5*(f 2 1 1+f 1 2 1+f 1 1 2)
    +(f 3 1 1+f 1 3 1+f 1 1 3+f 2 2 1+f 2 1 2+f 1 2 2)

def multiplicity (x y z a b c : ℕ) : ℝ :=
  ((a+1-x)*(b+1-y)*(c+1-z):ℕ)

theorem unit (x y z : ℕ) (hx : 0<x) (hy : 0<y) (hz : 0<z) (cutoff : x+y+z≤5) :
    combine (multiplicity x y z)=1 := by
  have ax : x≤3 := by omega
  have ay : y≤3 := by omega
  have az : z≤3 := by omega
  interval_cases x <;> interval_cases y <;> interval_cases z <;>
    norm_num [combine,multiplicity] at *

theorem weighted {S : Type*} (A : Finset S) (w : S → ℝ) (x y z : S → ℕ)
    (bounds : ∀ s∈A,w s≠0 → 0<x s ∧ 0<y s ∧ 0<z s ∧ x s+y s+z s≤5) :
    combine (fun a b c => ∑ s∈A, multiplicity (x s) (y s) (z s) a b c * w s) =
      ∑ s∈A,w s := by
  have distribution (f : S → ℕ → ℕ → ℕ → ℝ) :
      combine (fun a b c => ∑ s∈A,f s a b c)=∑ s∈A,combine (f s) := by
    simp only [combine,mul_add,Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.mul_sum]
  rw [distribution]
  apply Finset.sum_congr rfl
  intro s hs
  by_cases zero : w s=0
  · simp [combine,zero]
  · obtain ⟨hx,hy,hz,hsize⟩ := bounds s hs zero
    calc
      _ = combine (multiplicity (x s) (y s) (z s)) * w s := by unfold combine; ring
      _ = _ := by rw [unit _ _ _ hx hy hz hsize,one_mul]

theorem congr_small {f g : ℕ → ℕ → ℕ → ℝ}
    (h : ∀ a b c,0<a → 0<b → 0<c → a+b+c≤5 → f a b c=g a b c) :
    combine f=combine g := by
  unfold combine
  repeat first | rw [h _ _ _ (by decide) (by decide) (by decide) (by decide)] | rfl

def defect : ℕ → ℤ
  | 6 => 4
  | 10 => 20
  | 12 => -28
  | 14 => 140
  | _ => 0

theorem evaluate (k : ℕ) (hk : k≤14) :
    combine (fun a b c => coeff ℝ k (F per (BrickTable131.box a b c)))=3*(defect k:ℝ) := by
  rw [congr_small (g:=fun a b c => (BrickTable131.row a b c k:ℝ))
    (fun a b c ha hb hc h => BrickTable131.brick_coeff a b c k ha hb hc h hk)]
  interval_cases k <;>
    norm_num [combine,defect,BrickTable131.row,BrickTable131.bondCount,BrickTable131.pathCount]

end
end Fourteen131
