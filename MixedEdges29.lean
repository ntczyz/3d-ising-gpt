import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Ring
namespace MixedEdges29
open scoped BigOperators
variable {A : Type*} [AddCommGroup A] [DecidableEq A]

def mark (P : Prop) [Decidable P] : ℤ := if P then 1 else 0
def zWidth (x y : A) : ℤ := (({0,x,y,x+y} : Finset A).card:ℤ)

theorem z_width (x y : A) :
    zWidth x y = 4-2*mark (x=0)-2*mark (y=0)-mark (x=y)-mark (x= -y)
                     +3*(mark (x=0)*mark (y=0)) := by
  classical
  by_cases hx : x=0
  · subst x
    by_cases hy : y=0 <;> simp_all [zWidth,mark,Finset.card_insert_of_not_mem,eq_comm]
  by_cases hy : y=0
  · subst y
    simp_all [zWidth,mark,Finset.card_insert_of_not_mem,eq_comm]
  have hx' : (0:A)≠x := Ne.symm hx
  have hy' : (0:A)≠y := Ne.symm hy
  have h1 : x≠x+y := by simpa using hy
  have h2 : y≠x+y := by simpa using hx
  have h0 : ((0:A)=x+y) ↔ x= -y := by rw [eq_comm,add_eq_zero_iff_eq_neg]
  simp only [zWidth,Finset.card_insert_eq_ite,Finset.mem_insert,Finset.mem_singleton,
    Finset.card_singleton,hx',hy',h1,h2,h0,mark,if_neg hx,if_neg hy]
  by_cases hxy : x=y <;> by_cases hm : x= -y <;> simp only [hxy,hm,ite_true,ite_false,
    false_or,true_or,or_false] <;> norm_num <;> split_ifs <;> norm_num
theorem total_z [Fintype A] :
    (∑ x : A, ∑ y : A, zWidth x y) =
       4*(Fintype.card A:ℤ)^2-6*(Fintype.card A:ℤ)+3 := by
  classical
  have diag (x : A) : (∑ y : A, mark (x=y))=1 := by simp [mark,eq_comm]
  have neg (x : A) : (∑ y : A, mark (x= -y))=1 := by
    simpa only [mark,← neg_eq_iff_eq_neg] using diag (-x)
  simp_rw [z_width,Finset.sum_add_distrib, Finset.sum_sub_distrib,← Finset.mul_sum]
  simp_rw [diag,neg]; simp [mark,Finset.mul_sum,Finset.sum_mul]; ring

-- A move in the x direction has two signs of slope, so the two groups
-- cannot collide, and each group's two residues agree exactly at y=0.
theorem total_x [Fintype A] :
    (∑ _x : A, ∑ y : A, (4-2*mark (y=0)))=
      4*(Fintype.card A:ℤ)^2-2*(Fintype.card A:ℤ) := by
  simp [Finset.sum_sub_distrib,← Finset.mul_sum,mark]; ring

-- Comparing two candidate z coordinates in the height-2R fundamental cell.
theorem residue_same (R o u v : ℤ) :
    Int.ModEq (2*R) (o+2*u) (o+2*v) ↔ Int.ModEq R u v := by
  rw [Int.modEq_iff_dvd,Int.modEq_iff_dvd]
  constructor <;> rintro ⟨k,h⟩ <;> use k <;> nlinarith
theorem opposite_parity (R o u v : ℤ) :
    ¬ Int.ModEq (2*R) (o+2*u) (o+2*v+1) := by
  rw [Int.modEq_iff_dvd]
  rintro ⟨k,h⟩
  have h' : 2*(R*k)=2*(v-u)+1 := by nlinarith
  omega

-- Orient the normal with last coefficient +1 (the shift's z component
-- dominates the other two). For each lag z decreases by one from the
-- threshold precisely when the slope along the tested bond is positive.
def rootsZ (R x y : ℤ) := [R-1-x-y,R-1+x-y,R-1-x+y,R-1+x+y]
theorem z_parameters (R x y : ℤ) :
    rootsZ R x y = [0,x,y,x+y].map (fun v => (R-1-x-y)+2*v) := by
  simp [rootsZ]; ring_nf; simp

theorem total_seams (R : ℤ) :
    let cut := fun r : ℤ => 2*(4*r^2-2*r)+(4*r^2-6*r+3)
    let inside := fun r : ℤ => 6*r^3-cut r
    inside (2*R)-8*inside R=48*R^2-60*R+21 := by dsimp; ring
-- After each physical seam edge has been counted exactly once, the density
-- correction for a constant reference gain a is explicit, with its sign.
theorem area_identity {ι : Type*} (E : Finset ι) (v : ι → ℝ) (a G R : ℝ)
    (edges : (E.card:ℝ)=48*R^2-60*R+21) (sum : 4*R^2*G=∑ i ∈ E, v i) :
    4*R^2*(12*a-G)=(60*R-21)*a+∑ i ∈ E, (a-v i) := by
  rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,edges,←sum]
  ring

theorem area_budget {ι : Type*} (E : Finset ι) (v : ι → ℝ) (K a G R : ℝ)
    (rad : 1≤R) (ha : 0≤a) (upper : a≤K)
    (dom : ∀ e∈E, v e ≤ a)
    (edges : (E.card:ℝ)=48*R^2-60*R+21) (sum : 4*R^2*G=∑ i ∈ E, v i) :
    |G-12*a| * R^2 ≤ 15*K*R + (∑ i ∈ E, (a-v i))/4 := by
  have h := area_identity E v a G R edges sum
  have hs := Finset.sum_nonneg (fun i hi => sub_nonneg.mpr (dom i hi))
  have hn : 0≤(60*R-21)*a := mul_nonneg (by linarith) ha
  have hgap : 0≤12*a-G := by
    by_contra! hneg
    have hr : 0<4*R^2 := by nlinarith [sq_nonneg (R-1)]
    linarith [mul_neg_of_pos_of_neg hr hneg]
  rw [abs_of_nonpos (by linarith : G-12*a≤0)]
  nlinarith [mul_nonneg (sub_nonneg.mpr upper) (show 0≤R by linarith)]

end MixedEdges29






