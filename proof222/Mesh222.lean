import Rung222
import Chain222
set_option autoImplicit false
namespace Rays222
open Real

def leaves (n : ℕ) (f : ℝ→ℝ) (v r : ℝ) (l h : ℝ) :=
  ∃ z : List ℝ, z.length=n ∧ (∀ w ∈ z, digit v w) ∧
    l=log (f (chain v z r)) ∧ h=log (f (chain v z r⁻¹))

variable {v r : ℝ}
theorem realizeMesh (a : 0<v) (b : v≤3/4) (q : v<r) (c : r<1)
    (eq : step v (v^4*r)=r) (n : ℕ) (f : ℝ→ℝ) (h : good f) :
    wide (leaves n f v r) (log (f r)) (log (f r⁻¹)) := by
  have g := a.trans q
  have d := q.trans c
  have e := window v r a b g eq
  induction n generalizing f with
  | zero =>
    have w : r<r⁻¹ := by simpa using childBound g c (show (0:ℝ)<1 by norm_num)
    exact ⟨_,_, Thick.leaf (strictLog h g w).le ⟨[],rfl,by simp,rfl,rfl⟩⟩
  | succ n ih =>
    let A := leaves (n+1) f v r
    let F := fun x=> f (step v x)
    let l := log (F (v^4*r))
    have u : good F := stepGood a d h
    have one : ∀ w : ℝ, digit v w → wide A (log (F (w*r))) (log (F (w*r⁻¹))) := by
      intro w hw
      obtain ⟨i,p,T⟩ := ih _ (attach h (digit.pos a hw) a d)
      refine ⟨i,p,relabel T ?_⟩
      rintro x y ⟨z,length,ok,left,right⟩
      refine ⟨w::z,by simp [length],?_,left,right⟩
      intro k hk
      rcases List.mem_cons.mp hk with rfl|h1
      · exact hw
      · exact ok _ h1
    let ready (w : ℝ) := wide A l (log (F (w*r⁻¹))) ∧ l≤log (F (w*r))
    have more : ∀w k, digit v w → digit v k → k*v^2=w → ready w → ready k := by
      intro w k hw hk o y
      have i := digit.pos a hw
      have j := digit.pos a hk
      obtain ⟨W,m⟩ := y
      refine ⟨wide.extend a q c e u i j o m W (one _ hk),?_⟩
      exact m.trans (strictLog u (by positivity)
        ((childBound g c i).trans (gapBound a q e j o).1)).le
    have d0 : digit v (v^4) := Or.inl rfl
    have d1 : digit v (v^2) := Or.inr (Or.inl rfl)
    have d2 : digit v 1 := Or.inr (Or.inr (Or.inl rfl))
    have d3 : digit v (v^2)⁻¹ := Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    have d4 : digit v (v^4)⁻¹ := Or.inr (Or.inr (Or.inr (Or.inr rfl)))
    have h1 := more _ _ d0 d1 (by ring) ⟨one _ d0,le_rfl⟩
    have h2 := more _ _ d1 d2 (one_mul _) h1
    have h3 := more _ _ d2 d3 (inv_mul_cancel (by positivity)) h2
    have h4 := more _ _ d3 d4 (by field_simp; ring) h3
    have fin := h4.1
    have last : step v ((v^4)⁻¹*r⁻¹)=r⁻¹ := by
      rw [←mul_inv,flipEdge a (by positivity),eq]
    dsimp only [l,F] at fin
    rw [eq,last] at fin
    exact fin

#print axioms realizeMesh
end Rays222
