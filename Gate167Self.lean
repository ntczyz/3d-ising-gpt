import Gate167Lift
open Gate165 Grid165 Grid166 Vacuum166 Finset Classical
open scoped BigOperators
noncomputable section
namespace Grid167

def bit (r : Tag) : Face → Bool
  | .whole => r.1
  | .east => fx r.2
  | .north => fy r.2
  | .up => fz r.2

theorem orth (i j : Face) : chi (shape i) (shape j)=1 := by
  have u : (univ : Finset Port) = {0,1,2,3,4,5,6,7} := by
    ext k
    fin_cases k <;> decide
  rw [chi,sign,occupied,u,prod_filter]
  cases i <;> cases j <;> simp (config := {decide := true}) [shape,spin]

theorem read_mask (r : Tag) (i : Face) :
    chi (shape i) (mask r) = spin (bit r i) := by
  rcases r with ⟨s,j⟩
  cases s
  · rw [mask,two_char]
    cases i
    · change (-1:ℝ)*(-1)=1
      norm_num
    · exact one_mul _
    · exact one_mul _
    · exact one_mul _
  · rw [mask,one_char]
    cases i <;> rfl

theorem read_code (r : Tag) (a : Shift) (i : Face) :
    chi (shape i) (code (r,a))=spin (bit r i) := by
  have ea : chi all (shape i)=1 := orth .whole i
  have ez : chi fz (shape i)=1 := orth .up i
  have ey : chi fy (shape i)=1 := orth .north i
  have ex : chi fx (shape i)=1 := orth .east i
  rw [chi_sym,move_all,chi_sym (mask r),read_mask,ea,ez,ey,ex]
  simp

theorem unique_tag {r s : Tag} (e : ∀ i,spin (bit r i)=spin (bit s i)) : r=s := by
  have inj : Function.Injective spin := by
    intro a b d
    cases a <;> cases b <;> norm_num [spin] at *
  exact Prod.ext (inj (e .whole))
    (port_unique r.2 s.2 (inj (e .east)) (inj (e .north)) (inj (e .up)))

def decode := (Equiv.ofBijective _ code_bij).symm
def tag (x : State Port) : Tag := (decode x).1
def shift (x : State Port) : Shift := (decode x).2

theorem write_back (x : State Port) : code (tag x,shift x) = x :=
  (Equiv.ofBijective _ code_bij).apply_symm_apply x

theorem read_back (r : Tag) (h : Shift) : tag (code (r,h))=r :=
  congrArg Prod.fst ((Equiv.ofBijective _ code_bij).symm_apply_apply (r,h))

theorem character (x : State Port) (i : Face) :
    chi (shape i) x = spin (bit (tag x) i) :=
  (congrArg (chi (shape i)) (write_back x).symm).trans (read_code _ _ _)

#print axioms orth
#print axioms read_code
#print axioms character
end Grid167
