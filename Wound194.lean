import CoreLimit105
/-! Counting the main class of winding cycles with distinct transverse
heights. The remainder condition in limit is explicit; it is proved by
the geometric counting argument in Winding194.md, not assumed globally. -/
namespace Wound194
open Finset Filter Return100
open scoped BigOperators
noncomputable section

-- A height set and the pair of closed sign strings.
def main (M j : ℕ) :=
  ((univ : Finset (Fin M)).powersetCard j) ×ˢ (returning j)

theorem count (M j : ℕ) : (main M j).card=M.choose j * (returning j).card := by
  simp [main,card_product,card_powersetCard]

theorem even (M k : ℕ) : (main M (2*k)).card =
    M.choose (2*k)*((2*k).choose k)^2 := by rw [count,closed_count]

theorem odd (M k : ℕ) : (main M (2*k+1)).card=0 := by rw [count,no_odd];simp

theorem loss (j ell loops : ℕ) (extra : ell<j) (short : ell+4*loops≤j) :
    ell+loops<j := by omega
theorem doubled_cut (M k : ℕ) (small : k<2*M) (e : Fin M → ℕ)
    (has : ∀ i, 0<e i) (budget : ∑ i,e i≤k) : ∃ i,e i%2=1 := by
  by_contra! h
  have g : ∀ i, 2≤e i := by intro i;specialize h i;specialize has i;omega
  have a := sum_le_sum (s:=univ) (f:=fun _ : Fin M => 2) (g:=e) (fun i _ => g i)
  simp at a
  omega

theorem limit {A : Type*} (l : Filter A) (N : A → ℕ) (u : A → ℝ) (s : ℝ)
    (hN : Tendsto N l atTop) (hu : Tendsto u l (nhds 0))
    (hNu : Tendsto (fun x => (N x:ℝ)*u x) l (nhds s)) (j : ℕ)
    (actual : A → ℝ)
    (err : Tendsto (fun x => (actual x-(main (N x) j).card)*u x^j) l (nhds 0)) :
    Tendsto (fun x => actual x*u x^j) l
      (nhds ((s^j/j.factorial)*(returning j).card)) := by
  have h := ((CoreLimit105.coeff_limit l N u s hN hu hNu j).mul_const
    ((returning j).card:ℝ)).add err
  rw [add_zero] at h
  refine h.congr' (eventually_of_forall ?_)
  intro x
  dsimp [CoreLimit105.coeff]
  rw [count,Nat.cast_mul]
  ring

#print axioms count
#print axioms even
#print axioms odd
#print axioms loss
#print axioms doubled_cut
#print axioms Return100.bessel_square
#print axioms limit
end
end Wound194
