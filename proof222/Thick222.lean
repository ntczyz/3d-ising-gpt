import Switch221
set_option autoImplicit false

namespace Rays222
inductive Thick (A : ℝ → ℝ → Prop) : ℕ → ℝ → ℝ → ℝ → Prop
  | leaf {l h : ℝ} (le : l≤h) (hit : A l h) : Thick A 0 0 l h
  | join {n m : ℕ} {a b l x y h : ℝ}
      (left : Thick A n a l x) (right : Thick A m b y h)
      (sep : x<y) (before : y-x≤x-l) (after : y-x≤h-y) :
      Thick A (n+m+1) (max (y-x) (max a b)) l h

namespace Thick
variable {A B : ℝ → ℝ → Prop} {n m : ℕ} {p q l h r s z : ℝ}

theorem bounds (u : Thick A n p l h) : 0 ≤ p ∧ p ≤ h-l := by
  induction u with
  | leaf le _ => exact ⟨le_rfl, sub_nonneg.mpr le⟩
  | join _ _ sep pre post u v =>
    exact ⟨le_max_of_le_left (sub_nonneg.mpr sep.le),
      max_le (by linarith) (max_le (by linarith [u.2]) (by linarith [v.2]))⟩

theorem pivot (u : Thick A n p l h) (q : 0 < n) :
    ∃ (i j : ℕ) (a b x y : ℝ), i+j+1=n ∧ Thick A i a l x ∧ Thick A j b y h ∧
    x+p=y ∧ p≤x-l ∧ p≤h-y ∧ a≤p ∧ b≤p := by
  induction u with
  | leaf _ _ => exact (Nat.lt_irrefl _ q).elim
  | @join n m a b l x y h left right sep pre post ih jh =>
    rcases le_total (max a b) (y-x) with hh|hh
    · rw [max_eq_left hh]
      exact ⟨n,m,a,b,x,y,rfl,left,right,by ring,pre,post,
        (le_max_left _ _).trans hh,(le_max_right _ _).trans hh⟩
    rw [max_eq_right hh]
    rcases le_total b a with w|w
    · rw [max_eq_left w] at hh ⊢
      have ht := lt_of_lt_of_le (sub_pos.mpr sep) hh
      have hn : 0<n := by
        cases left with
        | leaf _ _ => exact (lt_irrefl _ ht).elim
        | join => exact Nat.succ_pos _
      obtain ⟨i,j,c,d,X,Y,e,L,R,g,G,H,C,D⟩ := ih hn
      have t := join R right sep (hh.trans H) post
      exact ⟨i,j+m+1,c,max (y-x) (max d b),X,Y,by omega,L,t,g,G,by linarith,C,
        max_le hh (max_le D w)⟩
    · rw [max_eq_right w] at hh ⊢
      have ht := lt_of_lt_of_le (sub_pos.mpr sep) hh
      have hm : 0<m := by
        cases right with
        | leaf _ _ => exact (lt_irrefl _ ht).elim
        | join => exact Nat.succ_pos _
      obtain ⟨i,j,c,d,X,Y,e,L,R,g,G,H,C,D⟩ := jh hm
      have t := join left L sep pre (hh.trans G)
      exact ⟨n+i+1,j,max (y-x) (max a c),d,X,Y,by omega,t,R,g,by linarith,H,
        max_le hh (max_le w C),D⟩
#print axioms bounds
#print axioms pivot
end Thick
end Rays222
