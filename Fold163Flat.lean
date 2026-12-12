import Fold163Slot
open Finset Tile148 Classical Fold160 Fold161 Fold162
open scoped BigOperators
noncomputable section
namespace Fold163
variable {n : ℕ}

def allFlat (p : ArrayC n) := ∀ e,flat (p e)
def M (p : ArrayC n) := ∏ e,mass (p e)

theorem at_fixed {p : ArrayC n} {x : Config (Node n)} (h : x ∈ fixed (both p)) :
    factor read p x = mono read (forcedOn p) x * M p := by
  rw [mono,forcedOn,prod_filter,M,←prod_mul_distrib,factor]
  refine prod_congr rfl (fun e _ => ?_)
  by_cases a : (p e).1=0
  · simp [Fold160.val,a,mass,mul_comm]
  by_cases b : (p e).2=0
  · simp [Fold160.val,a,b,mass]
  have j := (mem_filter.mp h).2 e (mem_filter.mpr ⟨mem_univ e,a,b⟩)
  simp [Fold160.val,j,mass]

theorem away {p : ArrayC n} {x : Config (Node n)} (u : allFlat p)
    (h : x ∉ fixed (both p)) : factor read p x=0 := by
  simp only [fixed,mem_filter,mem_univ,true_and] at h
  push_neg at h
  obtain ⟨e,z,g⟩ := h
  obtain ⟨a,b⟩ := (mem_filter.mp z).2
  have r := ((u e).resolve_left a).resolve_left b
  exact prod_eq_zero (mem_univ e) (by
    simp [Fold160.val,r,(sq_eq_one_iff.mp (read_sq e x)).resolve_left g])

theorem flat_value {p : ArrayC n} (u : allFlat p) (h : passes p) :
    Z p = (fixed (both p)).card * M p := by
  rw [Z,←sum_subset (subset_univ (fixed (both p))) (fun _ _ m => away u m)]
  rw [sum_congr rfl (g:=fun _ => M p) (fun x hx => by rw [at_fixed hx,h.2 x hx,one_mul])]
  rw [sum_const,nsmul_eq_mul]

theorem mass_at {p : ArrayC n} (x : Config (Node n)) (h : ∀ i,x i=false) :
    factor read p x=M p := by
  apply prod_congr rfl
  rintro ⟨v,_|i⟩ _ <;> simp [Fold160.val,Fold160.read,spin,h,mass]

theorem M_split (p : ArrayC (n+1)) :
    M p=M (lower p false)*M (lower p true)*
      ∏ v,mass (mul (seam p false v) (seam p true v)) := by
  have h := Fold160.full p (fun _ => false)
  have w (b : Bool) (i : Node n) : row (fun _ => false) b i = false := rfl
  rw [mass_at _ (fun _ => rfl),mass_at _ (w false),mass_at _ (w true)] at h
  simpa [w,Fold160.val,mass,spin] using h

#print axioms flat_value
#print axioms M_split
end Fold163
