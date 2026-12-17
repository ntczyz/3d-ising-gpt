import Total227
set_option autoImplicit false
namespace Six227
open Infra226 Field223 Finset
noncomputable section
variable {V W : Type} [DecidableEq V] [DecidableEq W]

theorem liftX (K : ℝ) (e : V≃V) (i j : V×W) :
    (if i.2=j.2 then axis K e i.1 j.1 else 0)=
    axis K (Equiv.prodCongr e (Equiv.refl W)) i j := by
  obtain ⟨x,u⟩ := i
  obtain ⟨y,v⟩ := j
  by_cases a : u=v
  · subst v
    simp [axis]
  · simp [axis,a,Ne.symm a]

theorem liftY (K : ℝ) (e : W≃W) (i j : V×W) :
    (if i.1=j.1 then axis K e i.2 j.2 else 0)=
    axis K (Equiv.prodCongr (Equiv.refl V) e) i j := by
  obtain ⟨x,u⟩ := i
  obtain ⟨y,v⟩ := j
  by_cases a : x=y
  · subst y
    simp [axis]
  · simp [axis,a,Ne.symm a]

def shifts (n : ℕ) [NeZero n] : Fin 3→(Site n≃Site n) :=
  let e := Equiv.addRight (1 : ZMod (2*n))
  fun a=>if a=0 then (e.prodCongr (Equiv.refl _)).prodCongr (Equiv.refl _)
    else if a=1 then ((Equiv.refl _).prodCongr e).prodCongr (Equiv.refl _)
    else (Equiv.refl _).prodCongr e

theorem asTorus (n : ℕ) [NeZero n] (K : ℝ) :
    torus n K=sumJ (shifts n) K := by
  let e := Equiv.addRight (1 : ZMod (2*n))
  have c : cycle (n:=n) K=axis K e := rfl
  funext i j
  rw [sumJ,Fin.sum_univ_three,torus,box,square,box,c]
  rw [liftX,liftY]
  rw [ite_add_zero,liftX,liftX,liftY]
  rfl

def magnet (n : ℕ) [NeZero n] (K h : ℝ) :=
  mean univ (torus n K) (ray h (fun _=>1)) (fun _=>1)/Fintype.card (Site n)

theorem magnetEq (n : ℕ) [NeZero n] (K h : ℝ) :
    mean univ (torus n K) (ray h (fun _=>1)) (fun _=>1)=
      (Fintype.card (Site n):ℝ)*magnet n K h := by
  have p : 0<(Fintype.card (Site n):ℝ) := by exact_mod_cast Fintype.card_pos
  rw [magnet,mul_div_cancel₀ _ p.ne']

theorem torusMass (n : ℕ) [NeZero n] (K h : ℝ) (k : 0≤K) (l : 0<h) :
    0<magnet n K h ∧ 4*(1/5-K)≤h/magnet n K h := by
  apply permBound (shifts n) K h _ k l
  rw [←asTorus]
  exact magnetEq n K h

#print axioms liftX
#print axioms liftY
#print axioms asTorus
#print axioms magnetEq
#print axioms torusMass
end
end Six227
