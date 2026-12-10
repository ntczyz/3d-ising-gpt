import BranchTrain144

namespace FullTrain144

/-- Mobius subtraction on each of the remaining 2L leaves. -/
theorem signs (L : ℕ) : 2^(2*L)=(4:ℕ)^L := by rw [pow_mul]; rfl

/-- The leaf and centre non-backtracking equations at displacement marker X.
The polynomial identity also covers the on-site leaf source after elimination. -/
theorem remove_two_leaves {R : Type*} [CommRing R] (a d t c l r h k j : R)
    (hc : a*c-t*l-t*r=h) (hl : d*l-t*c=k) (hr : d*r-t*c=j) :
    (d*a-2*t^2)*c=d*h+t*k+t*j := by linear_combination d*hc+t*hl+t*hr

/-- Six incoming-step types for the infinite comb times its time axis:
positive/negative x in the centre, central/leaf time, outward/inward leaf. -/
theorem oriented_row_bound :
    let t : ℚ := 11/50
    let w : ℚ := 5/2
    t*(w*9164+2*7838+2*1307)<99/100*9164 ∧
    t*(4522/w+2*7838+2*1307)<99/100*4522 ∧
    t*(w*9164+4522/w+7838+2*1307)<99/100*7838 ∧
    t*(2744+9274)<99/100*2744 ∧ t*(2*2744)<99/100*1307 ∧
    t*(w*9164+4522/w+2*7838+1307)<99/100*9274 := by norm_num

theorem arithmetic :
    let t : ℚ := 11/50
    let d := 1-2*t+2*t^2
    let a := 1-2*t+5*t^2-2*t^2/d
    t<d ∧ 2*t<a ∧ (4846/10000:ℚ)^2<a^2-4*t^2 ∧
    (1-t^2)/(4846/10000)<1964/1000 ∧
    2*t/(a+4846/10000)<3863/10000 ∧
    4*(3863/10000:ℚ)^2<597/1000 ∧
    100*(t/(1-t^2))^2*(1964/1000)^2*
      (597/1000)^101/(1-597/1000)<14/10^22 := by norm_num

#print axioms signs
#print axioms remove_two_leaves
#print axioms oriented_row_bound
#print axioms arithmetic
end FullTrain144
