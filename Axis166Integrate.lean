import Axis166Plane
namespace Axis166

structure Curl (u v w : F) : Prop where
  xy : Y u=X v
  xz : Z u=X w
  yz : Z v=Y w

def line (f : ℕ → B) : ℕ → B
  | 0 => 0
  | i+1 => line f i + f i

def potential (u v w : F) : F := fun i j k =>
  line (fun r => u r 0 0) i + line (fun r => v i r 0) j + line (fun r => w i j r) k

theorem integrate {u v w : F} (c : Curl u v w) :
    ∃ h : F,h 0 0 0=0 ∧ X h=u ∧ Y h=v ∧ Z h=w := by
  let h := potential u v w
  have a : Z h=w := by
    funext i j k
    simp only [Z,h,potential,line]
    abel
  have b : Y h=v := by
    have d : Z (Y h + v)=0 := by rw [zadd,←YZ,a,c.yz,twiceF]
    funext i j k
    have e := flatZ d i j k
    simp only [Pi.add_apply] at e
    have l : Y h i j 0=v i j 0 := by
      simp only [Y,h,potential,line]
      abel
    rw [l,twice] at e
    exact (eq_neg_of_add_eq_zero_left e).trans (negB _)
  have g : X h=u := by
    have d : Z (X h + u)=0 := by rw [zadd,←XZ,a,c.xz,twiceF]
    have t : Y (X h + u)=0 := by rw [yadd,←XY,b,c.xy,twiceF]
    funext i j k
    have e := (flatZ d i j k).trans (flatY t i j 0)
    simp only [Pi.add_apply] at e
    have l : X h i 0 0=u i 0 0 := by
      simp only [X,h,potential,line]
      abel
    rw [l,twice] at e
    exact (eq_neg_of_add_eq_zero_left e).trans (negB _)
  exact ⟨h,by simp [h,potential,line],g,b,a⟩

theorem unique {f g : F} (x : X f=X g) (y : Y f=Y g) (z : Z f=Z g)
    (e : f 0 0 0=g 0 0 0) : f=g := by
  have a : X (f+g)=0 := by rw [xadd,x,twiceF]
  have b : Y (f+g)=0 := by rw [yadd,y,twiceF]
  have c : Z (f+g)=0 := by rw [zadd,z,twiceF]
  funext i j k
  have d := ((flatX a i j k).trans (flatY b 0 j k)).trans (flatZ c 0 0 k)
  simp only [Pi.add_apply,e,twice] at d
  exact (eq_neg_of_add_eq_zero_left d).trans (negB _)

#print axioms integrate
#print axioms unique
end Axis166
