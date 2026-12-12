import Axis166Shift
namespace Axis166

theorem flatX {g : F} (e : X g=0) (i j k : ℕ) : g i j k = g 0 j k := by
  induction i with
  | zero => rfl
  | succ i ih => exact (sub_eq_zero.mp (show g (i+1) j k - g i j k=0 by change X g i j k=0; rw [e];rfl)).trans ih

theorem flatY {g : F} (e : Y g=0) (i j k : ℕ) : g i j k = g i 0 k := by
  induction j with
  | zero => rfl
  | succ j ih => exact (sub_eq_zero.mp (show g i (j+1) k - g i j k=0 by change Y g i j k=0; rw [e];rfl)).trans ih

theorem flatZ {g : F} (e : Z g=0) (i j k : ℕ) : g i j k = g i j 0 := by
  induction k with
  | zero => rfl
  | succ k ih => exact (sub_eq_zero.mp (show g i j (k+1) - g i j k=0 by change Z g i j k=0; rw [e];rfl)).trans ih

def A (g : F) : F := fun i j _ => g i j 0
def Bp (g : F) : F := fun _ j k => g 0 j k-g 0 j 0
def C (g : F) : F := fun i _ k => g i 0 k-g i 0 0-(g 0 0 k-g 0 0 0)

@[simp] theorem za (g : F) : Z (A g)=0 := by funext _ _ _; simp [Z,A]
@[simp] theorem xb (g : F) : X (Bp g)=0 := by funext i j k; simp [X,Bp]
@[simp] theorem yc (g : F) : Y (C g)=0 := by funext i j k; simp [Y,C]

theorem plane_sum {a b c : F} (x : X b=0) (y : Y c=0) (z : Z a=0) :
    planar (a+b+c) := by
  unfold planar
  simp only [xadd,yadd,zadd,z,yzero,xzero,XZ,XY,YZ,x,y,zzero,zero_add]

theorem uniq {f : F} (h : planar f)
    (x : ∀ j k,f 0 j k=0) (y : ∀ i k,f i 0 k=0) (z : ∀ i j,f i j 0=0) : f=0 := by
  have b : Y (Z f)=0 := by
    funext i j k
    rw [flatX h i]
    simp [Y,Z,x]
  have a : Z f=0 := by
    funext i j k
    rw [flatY b i j]
    simp [Z,y]
  funext i j k
  exact (flatZ a i j k).trans (z i j)

theorem decompose {g : F} (h : planar g) : g=A g+Bp g+C g := by
  have d := plane_sum (xb g) (yc g) (za g)
  apply sub_eq_zero.mp
  apply uniq
  · unfold planar at h d ⊢
    rw [sub_eq_add_neg,negF,zadd,yadd,xadd,h,d,zero_add]
  · intro j k; simp [A,Bp,C]
  · intro i k; simp [A,Bp,C]
  · intro i j; simp [A,Bp,C]
#print axioms decompose
end Axis166
