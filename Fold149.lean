import Tile148

open Tile148 Finset
open scoped BigOperators Matrix
namespace Fold149
noncomputable section

variable {I H J Z : Type*} [Fintype I] [DecidableEq I] [Fintype H] [Fintype J]
    [DecidableEq J] [Fintype Z]

-- A finite boundary amplitude for one copy of the region, before normalization.
def corr (w : H → ℝ) (s : H → J → ℝ) (T : Finset J) :=
  ∑ h, w h * ∏ j ∈ T, s h j

def overlap (w : H → ℝ) (s : H → J → ℝ) (a : J → ℝ) :=
  ∑ T ∈ (univ : Finset J).powerset, (∏ j ∈ T, a j) * (corr w s T)^2

theorem product_expand (a f g : J → ℝ) :
    (∏ j, (1+a j*f j*g j)) =
      ∑ T ∈ (univ : Finset J).powerset,
        (∏ j ∈ T, a j) * (∏ j ∈ T, f j) * (∏ j ∈ T, g j) := by
  simpa only [prod_const_one,mul_one,prod_mul_distrib,add_comm] using
    Finset.prod_add (fun j => a j*f j*g j) (fun _ => 1) univ

-- The two-copy expression becomes a sum of squares of single-copy amplitudes.
theorem single_copy (w : H → ℝ) (s : H → J → ℝ) (a : J → ℝ) :
    (∑ p, ∑ q, w p*w q * ∏ j, (1+a j*s p j*s q j)) = overlap w s a := by
  simp only [product_expand,Finset.mul_sum]
  conv_lhs =>
    arg 2
    ext p
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro T _
  simp only [corr,sq,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro q _
  ring

theorem overlap_positive (w : H → ℝ) (s : H → J → ℝ) (a : J → ℝ)
    (ha : ∀ j, 0 ≤ a j) :
    (∑ h, w h)^2 ≤ overlap w s a := by
  have h := Finset.single_le_sum
    (s := (univ : Finset J).powerset)
    (f := fun T => (∏ j ∈ T, a j) * (corr w s T)^2)
    (fun T _ => mul_nonneg (prod_nonneg (fun i _ => ha i)) (sq_nonneg _))
    (show (∅ : Finset J) ∈ (univ : Finset J).powerset by simp)
  simpa [overlap,corr] using h

theorem weighted_gram (w : H → ℝ) (K : H → Z → ℝ) (c : ℝ) :
    c * (∑ z, (∑ h, w h*K h z)^2) =
      ∑ p, ∑ q, w p*w q*(c*∑ z, K p z*K q z) := by
  simp only [sq,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro q _
  apply Finset.sum_congr rfl
  intro z _
  ring

theorem erase_site (t : ℝ) (x y : Bool) :
    (∑ z : Bool, edge t z x * edge t z y) = edge (t^2) x y := by
  cases x <;> cases y <;> simp [Fintype.sum_bool,edge,spin] <;> ring

theorem erase_initial (t : ℝ) (x y : Config I) :
    (∑ z : Config I, V t z x * V t z y) = V (t^2) x y := by
  simp only [V,Matrix.of_apply,← Finset.prod_mul_distrib]
  have h := Finset.prod_univ_sum (fun _ : I => (univ : Finset Bool))
    (fun i z => edge t z (x i) * edge t z (y i))
  rw [Fintype.piFinset_univ] at h
  rw [← h]
  simp only [erase_site]

theorem vertical_unit (x y : Config I) :
    V 1 x y = if x=y then 1 else 0 := by
  have e : ∀ i j : Bool, edge 1 i j = if i=j then 1 else 0 := by
    intro i j
    cases i <;> cases j <;> norm_num [edge,spin]
  simp only [V,Matrix.of_apply,e]
  by_cases he : x=y
  · subst y
    simp
  · rw [if_neg he]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp he
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

theorem vertical_scale (t : ℝ) (x y : Config I) :
    2^(Fintype.card I)*V t x y =
    ∏ i, (1 + t * spin (x i) * spin (y i)) := by
  simp only [V,Matrix.of_apply,edge,Finset.prod_div_distrib,Finset.prod_const,Finset.card_univ]
  rw [mul_div_cancel₀ _ (by positivity)]

def rim (lo hi : H → Config I) (p : H) : I ⊕ I → ℝ :=
  Sum.elim (fun i => spin (lo p i)) (fun i => spin (hi p i))

def seam (t : ℝ) : I ⊕ I → ℝ := Sum.elim (fun _ => t^2) (fun _ => 1)

-- z.1 are free input spins, z.2 are fixed final spins.
def kernel (t : ℝ) (lo hi : H → Config I) (p : H) (z : Config I × Config I) :=
  V t z.1 (lo p) * (if z.2 = hi p then 1 else 0)

theorem kernel_pair (t : ℝ) (lo hi : H → Config I) (p q : H) :
    (∑ z, kernel t lo hi p z * kernel t lo hi q z) =
      V (t^2) (lo p) (lo q) * V 1 (hi p) (hi q) := by
  rw [Fintype.sum_prod_type,vertical_unit,← erase_initial,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro z _
  simp [kernel,eq_comm]

theorem seam_product (t : ℝ) (lo hi : H → Config I) (p q : H) :
    (2^(Fintype.card I):ℝ)^2 * (∑ z, kernel t lo hi p z * kernel t lo hi q z) =
      ∏ j, (1+seam t j * rim lo hi p j * rim lo hi q j) := by
  rw [kernel_pair, sq,mul_mul_mul_comm,vertical_scale,vertical_scale,Fintype.prod_sum_type]
  rfl

def amplitude (t : ℝ) (w : H → ℝ) (lo hi : H → Config I)
    (z : Config I × Config I) := ∑ p, w p * kernel t lo hi p z

theorem fold_exact (t : ℝ) (w : H → ℝ) (lo hi : H → Config I) :
    (2^(Fintype.card I):ℝ)^2 * (∑ z, amplitude t w lo hi z ^ 2) =
      overlap w (rim lo hi) (seam t) := by
  unfold amplitude
  rw [weighted_gram, ← single_copy]
  simp only [seam_product]

theorem coincident_seam (t : ℝ) (x y : Bool) :
    (1+t^2*spin x*spin y)*(1+spin x*spin y) = (1+t^2)*(1+spin x*spin y) := by
  cases x <;> cases y <;> simp [spin]

theorem erase_mass (t : ℝ) (x : Config I) :
    (∑ z : Config I, V t z x) = 1 := by
  have h := Finset.prod_univ_sum (fun _ : I => (univ : Finset Bool))
    (fun i z => edge t z (x i))
  rw [Fintype.piFinset_univ] at h
  change (∑ z : Config I, ∏ i, edge t (z i) (x i)) = 1
  rw [← h]
  apply Finset.prod_eq_one
  intro i _
  cases x i <;> simp [Fintype.sum_bool,edge,spin] <;> ring

theorem amplitude_mass (t : ℝ) (w : H → ℝ) (lo hi : H → Config I) :
    (∑ z, amplitude t w lo hi z) = ∑ p, w p := by
  unfold amplitude
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  rw [← Finset.mul_sum,Fintype.sum_prod_type]
  simp [kernel,erase_mass]

-- Add a boundary factor 1 + a h on each replica. Existing port functions
-- need no second interior partition sum.
theorem seam_step (w f g : H → ℝ) (a : ℝ) :
    (∑ p, ∑ q, w p*w q*f p*f q*(1+a*g p*g q)) =
      (∑ p, w p*f p)^2 + a*(∑ p, w p*f p*g p)^2 := by
  simp only [sq,Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro q _
  ring

-- Walsh sources are masks: (-1)^(A dot sigma).
def walsh (u x : Config I) := ∏ i, if u i then spin (x i) else 1

def toggle (u v : Config I) : Config I := fun i => xor (u i) (v i)

theorem xor_product (u v x : Config I) :
    walsh u x * walsh v x = walsh (toggle u v) x := by
  unfold walsh
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i _
  have hs : ∀ j k z : Bool, (if j then spin z else 1) * (if k then spin z else 1) =
      (if xor j k then spin z else 1) := by
    intro j k z
    cases j <;> cases k <;> cases z <;> norm_num [spin]
  exact hs _ _ _

def source (w : Config I → ℝ) (u : Config I) := ∑ x, w x * walsh u x

theorem edge_update (w : Config I → ℝ) (a : ℝ) (u e : Config I) :
    source (fun x => w x * (1+a*walsh e x)) u =
      source w u + a * source w (toggle u e) := by
  simp only [source,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro x _
  rw [← xor_product]
  ring

theorem update_positive (w : Config I → ℝ) (a : ℝ) (ha : 0 ≤ a)
    (h : ∀ v, 0 ≤ source w v) (u e : Config I) :
    0 ≤ source (fun x => w x * (1+a*walsh e x)) u := by
  rw [edge_update]
  exact add_nonneg (h _) (mul_nonneg ha (h _))

-- Exact zero-field reduction of a trivalent star to equal triangle weights.
def bond (t : ℝ) (x y : Bool) := 1+t*spin x*spin y

theorem star_triangle (t u : ℝ) (hu : t^2*(1-u+u^2)=u) (x y z : Bool) :
    (1+u^3)*(∑ s : Bool, bond t s x * bond t s y * bond t s z) =
      2*(bond u x y * bond u y z * bond u z x) := by
  apply sub_eq_zero.mp
  calc
    _ = 2*(1+u)*(spin x*spin y + spin y*spin z + spin z*spin x)*
      (t^2*(1-u+u^2)-u) := by
        cases x <;> cases y <;> cases z <;> simp [bond,spin,Fintype.sum_bool] <;> ring
    _ = 0 := by rw [hu,sub_self,mul_zero]

-- An observation leg of activity l on each end of a triangle bond u.
theorem split_path (l u : ℝ) (x y : Bool) :
    (∑ p : Bool, ∑ q : Bool, edge l x p * edge u p q * edge l q y)
      = edge (u*l^2) x y := by
  cases x <;> cases y <;> simp [edge,spin,Fintype.sum_bool] <;> ring

theorem noise_spin (t : ℝ) (x : Bool) :
    (∑ s : Bool, edge t x s * spin s) = t * spin x := by
  cases x <;> simp [edge,spin,Fintype.sum_bool] <;> ring

theorem full_surface (w : Config I → ℝ) :
    overlap w (fun p i => spin (p i)) (fun _ => 1) =
      2^(Fintype.card I) * ∑ x, (w x)^2 := by
  rw [← single_copy, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  simp only [← vertical_scale (1:ℝ), vertical_unit]
  simp
  ring

#print axioms star_triangle
#print axioms split_path
#print axioms noise_spin
#print axioms full_surface
#print axioms amplitude_mass
#print axioms edge_update
#print axioms update_positive
#print axioms seam_step
#print axioms single_copy
#print axioms overlap_positive
#print axioms erase_initial
#print axioms kernel_pair
#print axioms fold_exact
#print axioms coincident_seam
end
end Fold149
