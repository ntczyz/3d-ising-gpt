import Axis166Param
namespace Axis166

def translation (a b c : ℕ) (f : F) : F := fun i j k => f (a+i) (b+j) (c+k)
def constant (v : B) : F := fun _ _ _ => v
def fixed (a b c : ℕ) (f : F) := translation a b c f=f

theorem tx (a b c : ℕ) (g : F) : translation a b c (X g)=X (translation a b c g) := by
  funext i j k; simp only [translation,X,Nat.add_assoc]
theorem ty (a b c : ℕ) (g : F) : translation a b c (Y g)=Y (translation a b c g) := by
  funext i j k; simp only [translation,Y,Nat.add_assoc]
theorem tz (a b c : ℕ) (g : F) : translation a b c (Z g)=Z (translation a b c g) := by
  funext i j k; simp only [translation,Z,Nat.add_assoc]

theorem winding (a b c : ℕ) (h : F) (z : h 0 0 0=0) :
    fixed a b c (X h) ∧ fixed a b c (Y h) ∧ fixed a b c (Z h) ↔
    translation a b c h=h+constant (h a b c) := by
  have x : X (constant (h a b c))=0 := by funext _ _ _; simp [X,constant]
  have y : Y (constant (h a b c))=0 := by funext _ _ _; simp [Y,constant]
  have t : Z (constant (h a b c))=0 := by funext _ _ _; simp [Z,constant]
  simp only [fixed,tx,ty,tz]
  constructor
  · rintro ⟨r,s,u⟩
    apply unique
    · rw [xadd,x,add_zero,r]
    · rw [yadd,y,add_zero,s]
    · rw [zadd,t,add_zero,u]
    · simp [translation,constant,z]
  · intro e
    simp [e,x,y,t]

def per (m n p : ℕ) (f : F) :=
  fixed m 0 0 f ∧ fixed 0 n 0 f ∧ fixed 0 0 p f

theorem shifts {m n p : ℕ} {g : F} (d : per m n p g) :
    per m n p (A g) ∧ per m n p (Bp g) ∧ per m n p (C g) := by
  have a (i j k) : g (m+i) j k=g i j k := by
    simpa only [translation,Nat.zero_add] using congrFun (congrFun (congrFun d.1 i) j) k
  have b (i j k) : g i (n+j) k=g i j k := by
    simpa only [translation,Nat.zero_add] using congrFun (congrFun (congrFun d.2.1 i) j) k
  have c (i j k) : g i j (p+k)=g i j k := by
    simpa only [translation,Nat.zero_add] using congrFun (congrFun (congrFun d.2.2 i) j) k
  simp only [per,fixed]
  repeat' constructor
  all_goals funext _ _ _; simp only [translation,A,Bp,C,Nat.zero_add,a,b,c]

#print axioms winding
#print axioms shifts
end Axis166
