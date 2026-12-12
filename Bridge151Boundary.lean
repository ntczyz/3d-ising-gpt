import Bridge151Square
open scoped BigOperators
open Finset Tile148 Pauli149 Mirror150 Return150 Budget151 Real
noncomputable section
namespace Bridge151.Square

-- A horizontal coordinate starts at zero, a free bridge time starts at one.
def axis (n r k : ℕ) : Finset (Fin n) :=
  univ.filter (fun i => r ≤ i.val+k ∧ i.val+r < n)

theorem axis_card (n r k : ℕ) (hk : k ≤ r) : (axis n r k).card = n+k-2*r := by
  rw [←card_range (n+k-2*r)]
  refine card_bij (fun i _ => i.val+k-r) ?_ ?_ ?_
  · intro i hi
    have u := (mem_filter.mp hi).2
    rw [mem_range]
    dsimp only
    omega
  · intro i hi j hj h
    have a := (mem_filter.mp hi).2
    have b := (mem_filter.mp hj).2
    apply Fin.ext
    dsimp only at h
    omega
  · intro j hj
    rw [mem_range] at hj
    refine ⟨⟨j+r-k,by omega⟩,?_,?_⟩
    · simp only [axis,mem_filter,mem_univ,true_and]
      omega
    · dsimp; omega

def core (W r : ℕ) : Region (Plane W) :=
  fun m => axis m r 1 ×ˢ (axis W r 0 ×ˢ axis W r 0)

theorem core_iff (W r m : ℕ) (i : Slab m (Plane W)) :
    i ∈ core W r m ↔
      (r≤i.1.val+1 ∧ i.1.val+r<m) ∧
      (r≤i.2.1.val ∧ i.2.1.val+r<W) ∧ (r≤i.2.2.val ∧ i.2.2.val+r<W) := by
  simp [core,axis]

theorem core_card (W r m : ℕ) (hr : 1≤r) :
    (core W r m).card = (m+1-2*r) * (W-2*r)^2 := by
  simp only [core,card_product,axis_card _ _ _ hr,axis_card _ _ 0 (Nat.zero_le _),Nat.add_zero,pow_two]

theorem boundary_count (W r m : ℕ) (hr : 1≤r) :
    W^2 * (m+1) ≤ (core W r m).card + 4*r*W*(m+1) + 2*r*W^2 := by
  rw [core_card _ _ _ hr]
  let x := W-2*r
  let y := m+1-2*r
  have w : W ≤ x + 2*r := by dsimp only [x]; omega
  have a : x ≤ W := Nat.sub_le _ _
  have b : y ≤ m+1 := Nat.sub_le _ _
  have l : m+1 ≤ y + 2*r := by dsimp only [y]; omega
  have sq : W^2 ≤ x^2 + 4*r*W := by
    nlinarith [Nat.mul_le_mul_right (W+x) w,Nat.mul_le_mul_left r a]
  calc
    _ ≤ W^2 * (y + 2*r) := Nat.mul_le_mul_left _ l
    _ = W^2 * y + 2*r*W^2 := by ring
    _ ≤ (x^2+4*r*W) * y + 2*r*W^2 := Nat.add_le_add_right (Nat.mul_le_mul_right y sq) _
    _ = y*x^2 + 4*r*W*y + 2*r*W^2 := by ring
    _ ≤ _ := Nat.add_le_add_right (Nat.add_le_add_left (Nat.mul_le_mul_left _ b) _) _

theorem boundary_real (W r m : ℕ) (hr : 1≤r) :
    (W:ℝ)^2 * (m+1) - (core W r m).card ≤
      4*(r:ℝ)*W*(m+1) + 2*r*W^2 := by
  have h : (W:ℝ)^2 * (m+1) ≤ (core W r m).card + 4*(r:ℝ)*W*(m+1) + 2*r*W^2 := by
    exact_mod_cast boundary_count W r m hr
  linarith

theorem all_centers (W r m : ℕ) (hr : 1≤r) :
    (∑ c : Color r, (centers pos (core W r m) c).card) =
       (m+1-2*r) * (W-2*r)^2 := by rw [count,core_card _ _ _ hr]

#print axioms core_iff
#print axioms core_card
#print axioms boundary_count
#print axioms all_centers
end Bridge151.Square
