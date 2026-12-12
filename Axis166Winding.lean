import Axis166Period
namespace Axis166
variable {m n p : ℕ} {f g u v w h : F}

theorem fixed_sum (a b c : ℕ) (z : fixed a b c g) :
    fixed a b c (f+g) ↔ fixed a b c f := by
  have t : translation a b c (f+g)=translation a b c f+translation a b c g := rfl
  unfold fixed at z ⊢
  rw [t,z,add_left_inj]

theorem per_sum (q : per m n p g) :
    per m n p (f+g) ↔ per m n p f := by
  rw [per,per,fixed_sum _ _ _ q.1,fixed_sum _ _ _ q.2.1,fixed_sum _ _ _ q.2.2]

theorem per_diff (q : per m n p g) :
    per m n p (X g) ∧ per m n p (Y g) ∧ per m n p (Z g) := by
  obtain ⟨a,b,c⟩ := q
  unfold fixed at a b c
  simp only [per,fixed,tx,ty,tz,a,b,c,and_self]

def wind (m n p : ℕ) (h : F) :=
  translation m 0 0 h=h+constant (h m 0 0) ∧
  translation 0 n 0 h=h+constant (h 0 n 0) ∧
  translation 0 0 p h=h+constant (h 0 0 p)

theorem cycles (q : per m n p g) (r : Represents g u v w h) :
    wind m n p h ↔ per m n p u ∧ per m n p v ∧ per m n p w := by
  obtain ⟨a,b,c⟩ := shifts q
  obtain ⟨_,z,i,j,k⟩ := r
  have t : wind m n p h ↔ per m n p (X h) ∧ per m n p (Y h) ∧ per m n p (Z h) := by
    simp only [wind,←winding _ _ _ h z,per]
    tauto
  rw [t,i,j,k,per_sum (per_diff a).1,per_sum (per_diff b).2.1,per_sum (per_diff c).2.2]

#print axioms cycles
end Axis166
