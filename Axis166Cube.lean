import Axis166Param
namespace Axis166

structure Cube where
  a : B
  x : B
  y : B
  z : B
  xy : B
  xz : B
  yz : B
  xyz : B

def kernel (p : Cube) := p.a+p.x+p.y+p.xy=0 ∧ p.a+p.x+p.z+p.xz=0 ∧
  p.a+p.y+p.z+p.yz=0 ∧ p.a+p.x+p.y+p.z+p.xy+p.xz+p.yz+p.xyz=0

def shifted (g u v w : F) (i j k : ℕ) : Cube :=
  ⟨g i j k,
   g (i+1) j k+u i j k, g i (j+1) k+v i j k, g i j (k+1)+w i j k,
   g (i+1) (j+1) k+u i (j+1) k+v (i+1) j k,
   g (i+1) j (k+1)+u i j (k+1)+w (i+1) j k,
   g i (j+1) (k+1)+v i j (k+1)+w i (j+1) k,
   g (i+1) (j+1) (k+1)+u i (j+1) (k+1)+v (i+1) j (k+1)+w (i+1) (j+1) k⟩

set_option maxHeartbeats 500000 in
theorem local_eq (g u v w : F) (i j k : ℕ) :
    kernel (shifted g u v w i j k) ↔
      (X (Y g)+Y u+X v) i j k=0 ∧ (X (Z g)+Z u+X w) i j k=0 ∧
      (Y (Z g)+Z v+Y w) i j k=0 ∧ (X (Y (Z g))+Y (Z u)+X (Z v)+X (Y w)) i j k=0 := by
  simp only [kernel,shifted,X,Y,Z,Pi.add_apply,sub_eq_add_neg,negB]
  refine and_congr ?_ (and_congr ?_ (and_congr ?_ ?_))
  all_goals exact iff_of_eq (congrArg (fun v : B => v=0) (by abel))

theorem shifted_iff (g u v w : F) :
    (∀ i j k,kernel (shifted g u v w i j k)) ↔ Conditions g u v w := by
  simp only [local_eq]
  constructor
  · intro e
    constructor
    · funext i j k; exact (e i j k).1
    · funext i j k; exact (e i j k).2.1
    · funext i j k; exact (e i j k).2.2.1
    · funext i j k; exact (e i j k).2.2.2
  · intro e i j k
    simp only [e.xy,e.xz,e.yz,e.xyz,Pi.zero_apply,and_self]

theorem explicit {g u v w : F} :
    (∀ i j k,kernel (shifted g u v w i j k)) ↔
      planar g ∧ ∃! h : F,Represents g u v w h := by
  rw [shifted_iff]
  exact ⟨forward,fun ⟨p,h,e,_⟩ => backward p e⟩

#print axioms shifted_iff
#print axioms explicit
end Axis166
