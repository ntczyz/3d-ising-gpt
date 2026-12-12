import Bridge151Boundary
open scoped BigOperators
open Finset Tile148 Pauli149 Mirror150 Return150 Budget151 Real Words151
noncomputable section
namespace Bridge151.Square
variable {W m r : ℕ}

def lift (i : Slab m (Plane W)) : Slab (m+1) (Plane W) := (i.1.succ,i.2)
theorem lift_inj : Function.Injective (lift (m:=m) (W:=W)) := by
  intro a b h
  apply Prod.ext
  · exact Fin.succ_injective _ (congrArg Prod.fst h)
  · exact congrArg (fun i : Slab (m+1) (Plane W) => i.2) h

abbrev Whole (W : ℕ) := ∀ m, Config (Slab m (Plane W)) → Slab (m+1) (Plane W) → ℝ

def Complete (K t : ℝ) (ht : 0<t) (lt : t<1) (r : ℕ)
    (g : Test (Plane W)) (f : Whole W) :=
  (∀ m x i, |f m x i|≤1) ∧ ∀ m x, ∀ i ∈ core W r m,
    f m x (lift i) = ((spin (x i) - tanh (K * ∑ e, neighbor
      (slabGraph t (exp K) ht lt (exp_pos _) (edges W) m) x i e))/2)*g m x i

def entire (f : Whole W) (w : Track (Plane W)) :=
  let m := w.length-1
  ∑ i, f m (extract m w) i

theorem group (D : Finset (Slab m (Plane W))) (r : ℕ) (a : Slab m (Plane W) → ℝ) :
    (∑ c : Color r, ∑ i : centers pos D c, a i.val) = ∑ i ∈ D, a i := by
  have e (c : Color r) : (∑ i : centers pos D c, a i.val) =
      ∑ i ∈ D, if color pos r i=c then a i else 0 := by
    rw [sum_coe_sort,centers,sum_filter]
  simp_rw [e]
  rw [sum_comm]
  simp

theorem delete (W m r : ℕ) (hr : 1≤r) (h : Slab (m+1) (Plane W) → ℝ)
    (hh : ∀ i, |h i|≤1) :
    |(∑ i, h i) - ∑ i ∈ core W r m, h (lift i)| ≤
      4*(r:ℝ)*W*(m+1) + 2*r*W^2 := by
  let D := core W r m
  let B := D.image lift
  have image : (∑ i ∈ D, h (lift i)) = ∑ j ∈ B, h j := (sum_image (fun _ _ _ _ h => lift_inj h)).symm
  rw [image,←sum_sdiff (subset_univ B),add_sub_cancel_right]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_sum (fun i _ => hh i)).trans ?_
  rw [sum_const,nsmul_eq_mul,mul_one,card_sdiff (subset_univ B),
    Nat.cast_sub (card_le_card (subset_univ B)),card_univ]
  have vol : Fintype.card (Slab (m+1) (Plane W)) = W^2*(m+1) := by
    simp [Slab,Plane,pow_two,mul_comm]
  rw [vol,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one]
  have card : B.card=D.card := card_image_iff.mpr (lift_inj.injOn _)
  rw [card]
  exact boundary_real W r m hr

theorem extension {K t : ℝ} {ht : 0<t} {lt : t<1} (hr : 1≤r)
    {g : Test (Plane W)} {f : Whole W} (h : Complete K t ht lt r g f)
    (w : Track (Plane W)) (len : 1≤w.length) :
    |entire f w - ∑ c : Color r, sums K t ht lt (edges W) pos (core W r) g c w| ≤
      4*(r:ℝ)*W*duration w + 2*r*W^2 := by
  let d := w.length-1
  let x := extract d w
  have eq : (∑ c : Color r, sums K t ht lt (edges W) pos (core W r) g c w) =
      ∑ i ∈ core W r d, f d x (lift i) := by
    rw [←group _ r (fun i => f d x (lift i))]
    apply sum_congr rfl
    intro c _
    apply sum_congr rfl
    intro i _
    exact (h.2 d x i.val (mem_filter.mp i.property).1).symm
  rw [eq]
  have len' : duration w=(d:ℝ)+1 := by
    unfold duration
    exact_mod_cast (show w.length=d+1 by dsimp only [d]; omega)
  rw [len']
  exact delete W d r hr (f d x) (h.1 _ _)

#print axioms group
#print axioms delete
#print axioms extension
end Bridge151.Square
