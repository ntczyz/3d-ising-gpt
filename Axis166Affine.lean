import Axis166Cube
namespace Axis166
def localA (g b c d : B) : Cube :=
  ⟨g+b+c+d,g+c+d,g+b+d,g+b+c,g+d,g+c,g+b,g⟩

theorem zero_sum (a b c d : B) :
    a+b+c+d=0 ↔ a+b+c=d := by
  constructor
  · intro t
    exact (eq_neg_of_add_eq_zero_left t).trans (negB _)
  · intro t
    rw [t,twice]

theorem valid (g b c d : B) : kernel (localA g b c d) := by
  have l (a b c d : B) : (a+b+c+d)+(a+c+d)+(a+b+d)+(a+d)=0 := by
    rw [show (a+b+c+d)+(a+c+d)+(a+b+d)+(a+d)=
      (a+a)+(a+a)+(b+b)+(c+c)+(d+d)+(d+d) by abel]
    simp [twice]
  have a := l g b c d
  have r : g+b+c+d+(g+c+d)+(g+b+c)+(g+c)=0 := by
    rw [show g+b+c+d+(g+c+d)+(g+b+c)+(g+c)=
      g+b+d+c+(g+d+c)+(g+b+c)+(g+c) by abel]
    exact l g b d c
  have s : g+b+c+d+(g+b+d)+(g+b+c)+(g+b)=0 := by
    rw [show g+b+c+d+(g+b+d)+(g+b+c)+(g+b)=
      g+c+d+b+(g+d+b)+(g+c+b)+(g+b) by abel]
    exact l g c d b
  refine ⟨a,r,s,?_⟩
  simp only [localA]
  rw [show g+b+c+d+(g+c+d)+(g+b+d)+(g+b+c)+(g+d)+(g+c)+(g+b)+g=
      (g+b+c+d+(g+c+d)+(g+b+d)+(g+d))+((g+g)+(g+g)+(b+b)+(c+c)) by abel]
  simp [a,twice]

theorem simplex (q : Cube) (e : kernel q) :
    q=localA q.xyz (q.yz-q.xyz) (q.xz-q.xyz) (q.xy-q.xyz) := by
  let r := localA q.xyz (q.yz-q.xyz) (q.xz-q.xyz) (q.xy-q.xyz)
  have k : kernel r := valid _ _ _ _
  have a : r.xy=q.xy := by simp [r,localA]
  have b : r.xz=q.xz := by simp [r,localA]
  have c : r.yz=q.yz := by simp [r,localA]
  have d : r.xyz=q.xyz := rfl
  obtain ⟨i,j,l,t⟩ := e
  obtain ⟨m,n,o,u⟩ := k
  rw [a] at m u
  rw [b] at n u
  rw [c] at o u
  rw [d] at u
  have eq : q.a+q.x+q.y+q.z=r.a+r.x+r.y+r.z := by
    have v := t.trans u.symm
    simpa using v
  have z : q.z=r.z := by
    rw [(zero_sum ..).mp i,(zero_sum ..).mp m] at eq
    exact add_left_cancel eq
  have y : q.y=r.y := by
    rw [z] at j eq
    have v : q.a+q.x=r.a+r.x := add_right_cancel (add_right_cancel (j.trans n.symm))
    rw [v] at eq
    exact add_left_cancel (add_right_cancel eq)
  have ax : q.a=r.a := by
    rw [z,y] at l
    exact add_right_cancel (add_right_cancel (add_right_cancel (l.trans o.symm)))
  have bx : q.x=r.x := by
    rw [ax,y] at i
    exact add_left_cancel (add_right_cancel (add_right_cancel (i.trans m.symm)))
  change q=r
  cases q
  simp only [r,localA] at *
  congr 1 <;> first | assumption | symm;assumption

#print axioms simplex
end Axis166
