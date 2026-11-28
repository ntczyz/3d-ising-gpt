import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace MixedVolume29
open scoped BigOperators
abbrev Cube (R : ℕ) := Fin R × Fin R × Fin R

def oct (L x y z : ℤ) : Prop := |x|+|y|+|z|<L
def tet (L x y z : ℤ) : Prop :=
  x+y+z<2*L ∧ x+y>z ∧ x+z>y ∧ y+z>x
instance (L x y z : ℤ) : Decidable (oct L x y z) := by unfold oct; infer_instance
instance (L x y z : ℤ) : Decidable (tet L x y z) := by unfold tet; infer_instance
def bit (P : Prop) [Decidable P] : ℕ := if P then 1 else 0
def near (L d : ℤ) := bit (d<L)

-- For a fixed cube-point the four same-parity corners are pairwise 2L apart.
theorem four (L a b c d : ℤ) (ties : a≠L ∧ b≠L ∧ c≠L ∧ d≠L)
    (sep : 2*L≤a+b ∧ 2*L≤a+c ∧ 2*L≤a+d ∧ 2*L≤b+c ∧ 2*L≤b+d ∧ 2*L≤c+d) :
    near L a + near L b + near L c + near L d +
      bit (L<a ∧ L<b ∧ L<c ∧ L<d) = 1 := by
  unfold near bit
  split_ifs <;> omega

-- Each axis of the bounding cube [-R,R) is parametrised exactly once.
theorem axis_unique (R i j : ℤ) (hi : 0≤i ∧ i<R) (hj : 0≤j ∧ j<R)
    (b c : Bool) (h : (if b then i-R else i)=(if c then j-R else j)) :
    i=j ∧ b=c := by cases b <;> cases c <;> simp_all <;> omega
theorem axis_onto (R x : ℤ) (hx : -R≤x ∧ x<R) :
    ∃ i : ℤ, ∃ b : Bool, (0≤i ∧ i<R) ∧ (if b then i-R else i)=x := by
  by_cases h : x<0
  · exact ⟨x+R,true,by simp; omega⟩
  · exact ⟨x,false,by simp; omega⟩

def octFibre (L x y z : ℤ) :=
  bit (oct L x y z) + bit (oct L (x-L) (y-L) z) +
  bit (oct L (x-L) y (z-L)) + bit (oct L x (y-L) (z-L)) +
  (bit (oct L (x-L) y z) + bit (oct L x (y-L) z) +
   bit (oct L x y (z-L)) + bit (oct L (x-L) (y-L) (z-L)))

theorem physical_fibre (R i j k : ℤ) (hi : 0≤i ∧ i<R) (hj : 0≤j ∧ j<R)
    (hk : 0≤k ∧ k<R) :
    let L:=16*R
    let x:=16*i+1
    let y:=16*j+2
    let z:=16*k+4
    octFibre L x y z + bit (tet L x y z) + bit (tet L (L-x) (L-y) (L-z)) = 2 := by
  let L:=16*R
  let x:=16*i+1
  let y:=16*j+2
  let z:=16*k+4
  have hx : 0<x ∧ x<L := by dsimp [x,L]; omega
  have hy : 0<y ∧ y<L := by dsimp [y,L]; omega
  have hz : 0<z ∧ z<L := by dsimp [z,L]; omega
  have he := four L (x+y+z) ((L-x)+(L-y)+z) ((L-x)+y+(L-z)) (x+(L-y)+(L-z))
    (by dsimp [L,x,y,z]; omega) (by omega)
  have ho := four L ((L-x)+y+z) (x+(L-y)+z) (x+y+(L-z)) ((L-x)+(L-y)+(L-z))
    (by dsimp [L,x,y,z]; omega) (by omega)
  have hp : tet L x y z ↔
      L<(L-x)+y+z ∧ L<x+(L-y)+z ∧ L<x+y+(L-z) ∧ L<(L-x)+(L-y)+(L-z) := by
    unfold tet; omega
  have hn : tet L (L-x) (L-y) (L-z) ↔
      L<x+y+z ∧ L<(L-x)+(L-y)+z ∧ L<(L-x)+y+(L-z) ∧ L<x+(L-y)+(L-z) := by
    unfold tet; omega
  change octFibre L x y z + bit (tet L x y z) + bit (tet L (L-x) (L-y) (L-z)) = 2
  simp only [octFibre,oct,abs_of_pos hx.1,abs_of_pos hy.1,abs_of_pos hz.1,
    abs_of_neg (sub_neg.mpr hx.2),abs_of_neg (sub_neg.mpr hy.2),abs_of_neg (sub_neg.mpr hz.2),
    neg_sub,hp,hn]
  unfold near at he ho
  omega

def physicalCount (R : ℕ) : ℕ := ∑ u : Cube R,
  let L : ℤ := 16*R
  let x : ℤ := 16*(u.1.val:ℤ)+1
  let y : ℤ := 16*(u.2.1.val:ℤ)+2
  let z : ℤ := 16*(u.2.2.val:ℤ)+4
  octFibre L x y z + bit (tet L x y z) + bit (tet L (L-x) (L-y) (L-z))

theorem volume (R : ℕ) : physicalCount R=2*R^3 := by
  unfold physicalCount
  calc
    _ = ∑ _u : Cube R, 2 := by
      apply Finset.sum_congr rfl
      intro u _
      exact physical_fibre R u.1.val u.2.1.val u.2.2.val
        ⟨by positivity,by exact_mod_cast u.1.isLt⟩
        ⟨by positivity,by exact_mod_cast u.2.1.isLt⟩
        ⟨by positivity,by exact_mod_cast u.2.2.isLt⟩
    _ = _ := by simp [Cube]; ring
end MixedVolume29
