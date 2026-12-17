import Thick222
set_option autoImplicit false
namespace Rays222.Thick
variable {A B : ℝ → ℝ → Prop} {z : ℝ}

theorem addCover {n m : ℕ} {p q l h r s : ℝ} (u : Thick A n p l h) (v : Thick B m q r s)
    (p1 : p≤s-r) (q1 : q≤h-l) (a : l+r≤z) (b : z≤h+s) :
    ∃ x y w k,A x y ∧ B w k ∧ x+w≤z ∧ z≤y+k := by
  by_cases nh : 0<n
  · by_cases hh : q≤p
    · obtain ⟨i,j,c,d,X,Y,_e,L,R,g,G,H,C,D⟩ := pivot u nh
      rcases le_total z (X+s) with xl|xl
      · exact addCover L v (C.trans p1) (hh.trans G) a xl
      · exact addCover R v (D.trans p1) (hh.trans H) (by linarith) b
    have hp := u.bounds.1.trans_lt (lt_of_not_ge hh)
    have mh : 0<m := by
      cases v with
      | leaf => exact (lt_irrefl _ hp).elim
      | join => exact Nat.succ_pos _
    obtain ⟨i,j,c,d,X,Y,_e,L,R,g,G,H,C,D⟩ := pivot v mh
    rcases le_total z (h+X) with xl|xl
    · exact addCover u L ((le_of_not_ge hh).trans G) (C.trans q1) a xl
    · exact addCover u R ((le_of_not_ge hh).trans H) (D.trans q1) (by linarith) b
  · cases u with
    | join => exact (nh (Nat.succ_pos _)).elim
    | leaf le hit =>
      by_cases mh : 0<m
      · obtain ⟨i,j,c,d,X,Y,_e,L,R,g,G,H,C,D⟩ := pivot v mh
        rcases le_total z (h+X) with xl|xl
        · exact addCover (.leaf le hit) L (v.bounds.1.trans G) (C.trans q1) a xl
        · exact addCover (.leaf le hit) R (v.bounds.1.trans H) (D.trans q1) (by linarith) b
      · cases v with
        | leaf _ other => exact ⟨_,_,_,_,hit,other,a,b⟩
        | join => exact (mh (Nat.succ_pos _)).elim
termination_by n+m
decreasing_by all_goals simp_wf; omega

#print axioms addCover
end Rays222.Thick
