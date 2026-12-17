import Mesh222
import Narrow222
set_option autoImplicit false
namespace Rays222
open Real
variable {v r x y : ℝ} {n : ℕ} {f : ℝ→ℝ}

theorem ratioBound (u : good f) (h : 0<x) (k : x<y) :
    log (f y)-log (f x)≤y/x-1 := by
  have p := h.trans k
  have a := u.pos h
  have b := u.pos p
  rw [←log_div b.ne' a.ne']
  apply (log_le_sub_one_of_pos (div_pos b a)).trans
  obtain ⟨A,B,C,D,m,j,l,d,_,eq⟩ := u
  have g : (A*D-B*C)*x≤(C*y+D)*(A*x+B) := by
    linarith only [show 0≤C*y*(A*x+B) by positivity,show 0≤D*B by positivity,
      show 0≤B*C*x by positivity]
  apply (mul_le_mul_right (show 0<(C*y+D)*(A*x+B) by positivity)).mp
  rw [ratio m j l d eq h p,show y/x-1=(y-x)/x by rw [sub_div,div_self h.ne'],
    div_mul_eq_mul_div,le_div_iff h]
  linarith only [mul_le_mul_of_nonneg_left g (sub_nonneg.mpr k.le)]

theorem leafControl (a : 0<v) (b : v<1) (g : good f) (h : leaves n f v r x y)
    (p : 0<r) (q : r<step v v) (z : step v v<r⁻¹) :
    ∃ w, law v n w ∧ x≤log (f w) ∧ log (f w)≤y ∧
      y-x≤((1-v)/(1+v))^n*(r⁻¹/r-1) := by
  obtain ⟨s,e,i,rfl,rfl⟩ := h
  obtain ⟨l,k,_⟩ := tower a b s i p q
  obtain ⟨d,t,_⟩ := tower a b s i (p.trans q) z
  refine ⟨_,⟨s,e,i,rfl⟩,(strictLog g l k).le,(strictLog g d t).le,?_⟩
  rw [←e]
  exact (ratioBound g l (k.trans t)).trans (tower a b s i p (q.trans z)).2.2

theorem twoRays (a : 0<v) (b : v≤3/4) (g : good f) :
    ∃ r : ℝ, v<r ∧ r<1 ∧ step v (v^4*r)=r ∧ ∀ (n : ℕ) (z : ℝ),
    2*log (f r)≤z → z≤2*log (f r⁻¹) →
    ∃ x y, law v n x ∧ law v n y ∧
      |log (f x)+log (f y)-z|≤2*((1-v)/(1+v))^n*(r⁻¹/r-1) := by
  have d : v<1 := by linarith
  obtain ⟨r,q,c,eq⟩ := radius v a d
  refine ⟨r,q,c,eq,?_⟩
  intro n z lo hi
  obtain ⟨i,p,T⟩ := realizeMesh a b q c eq n f g
  obtain ⟨s,t,w,k,S,W,j,l⟩ := Thick.addCover T T T.bounds.2 T.bounds.2
    (z:=z) (by linarith) (by linarith)
  obtain ⟨m,o⟩ := band a q c eq
  obtain ⟨x,X,A,B,C⟩ := leafControl a d g S (a.trans q) m o
  obtain ⟨y,Y,D,E,F⟩ := leafControl a d g W (a.trans q) m o
  refine ⟨x,y,X,Y,abs_le.mpr ⟨?_,?_⟩⟩ <;> linarith only [j,l,A,B,C,D,E,F]

#print axioms ratioBound
#print axioms leafControl
#print axioms twoRays
end Rays222
