import Thinning132
namespace CoverDuality132
open GraphSources105 CoveredSources132 CoverEvents132 Thinning132
open scoped BigOperators
noncomputable section
variable {V I : Type*} [Fintype V] [DecidableEq V] [DecidableEq I]

def void (a b : I → V) (J : Finset V) (A : Finset I) := ∀ v∈J,deg a b A v=0
instance (a b : I → V) (J : Finset V) (A : Finset I) : Decidable (void a b J A) :=
  inferInstanceAs (Decidable (∀ v∈J,deg a b A v=0))
def scale (a b : I → V) (J : Finset V) (E : Finset I) (w : ℝ) :=
  ∏ v∈J,(1+w^deg a b E v)

def pinPlus (J : Finset V) (v : V) (t : Bool) : ℝ := if v∈J ∧ t=false then 0 else 1

theorem pins_prod (J : Finset V) (s : V → Bool) :
    (∏ v,pinPlus J v (s v))=if pins J true s then 1 else 0 := by
  by_cases h : pins J true s
  · rw [if_pos h]
    apply Finset.prod_eq_one
    intro v _
    by_cases hv : v∈J <;> simp [pinPlus,hv,fun h' : v∈J => h v h']
  · have bad : ¬∀ v∈J,s v=true := h
    push_neg at bad
    obtain ⟨v,hv,hs⟩ := bad
    rw [if_neg h,Finset.prod_eq_zero (Finset.mem_univ v) (show pinPlus J v (s v)=0 by
      cases e : s v <;> simp_all [pinPlus])]

theorem pin_column (a b : I → V) (J : Finset V) (E A : Finset I) (sub : A⊆E) (w : ℝ) :
    scale a b J E w*(∑ s : V → Bool,if pins J true s then density w a b s E A else 0)=
      if void a b J A then term a b w (fun _ => 0) E A else 0 := by
  have pick (s : V → Bool) :
      (if pins J true s then density w a b s E A else 0)=
        (∏ v,pinPlus J v (s v))*density w a b s E A := by
    rw [pins_prod]; split_ifs <;> simp
  rw [Finset.sum_congr rfl (fun s _ => pick s),column]
  let q := fun v => pinPlus J v false*w^deg a b (E\A) v+
    if deg a b A v=0 then pinPlus J v true else 0
  let all := fun v => site w 0 (deg a b A v) (deg a b (E\A) v)
  change scale a b J E w*((1-w^2)^A.card*(∏ v,q v))=
    if void a b J A then (1-w^2)^A.card*∏ v,all v else 0
  by_cases h : void a b J A
  · rw [if_pos h,mul_left_comm]
    congr 1
    have sc : scale a b J E w = ∏ v : V,(if v∈J then 1+w^deg a b E v else 1) := by
      simp [scale,Finset.prod_ite_mem]
    rw [sc,←Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro v _
    by_cases hj : v∈J
    · have hi:=h v hj
      have d:=deg_split E A a b v sub
      rw [hi,zero_add] at d
      simp [q,all,site,pinPlus,hj,hi,d,add_comm]
    · simp [q,all,site,pinPlus,hj]
  · have bad : ¬∀ v∈J,deg a b A v=0 := h
    push_neg at bad
    obtain ⟨v,hj,hd⟩ := bad
    rw [if_neg h,Finset.prod_eq_zero (Finset.mem_univ v) (show q v=0 by simp [q,pinPlus,hj,hd])]
    ring

theorem pin_flip (J : Finset V) (s : V → Bool) :
    pins J false (CoverEvents132.flip s) ↔ pins J true s := by
  simp [pins,CoverEvents132.flip]

/-- The incidence events for *any* marked set of bonds are dual to simultaneous vacancy
    of every one of its endpoints. All spin variables have been eliminated. -/
theorem duality (a b : I → V) (E B : Finset I) (sub : B⊆E) (w : ℝ) :
    let J:=Thinning132.footprint a b B
    scale a b J E w*(∑ A∈E.powerset,if B⊆A then term a b w (fun _ => 0) E A else 0)=
      (1-w^2)^B.card*∑ A∈E.powerset,if void a b J A then term a b w (fun _ => 0) E A else 0 := by
  let J:=Thinning132.footprint a b B
  let t:=fun A => term a b w (fun _ => 0) E A
  let z:=fun s => row w a b s E
  have marked :
      (∑ A∈E.powerset,if B⊆A then t A else 0)=(1-w^2)^B.card*∑ s : V → Bool,
        if pins J false s then z s else 0 := by
    have each (A : Finset I) (_ : A∈E.powerset) :
        (if B⊆A then t A else 0)=∑ s : V → Bool,if B⊆A then density w a b s E A else 0 := by
      by_cases h : B⊆A <;> simp [h,t,mass]
    rw [Finset.sum_congr rfl each,Finset.sum_comm,Finset.mul_sum]
    exact Finset.sum_congr rfl (fun s _ => forced_row w a b s sub)
  have plus :
      (∑ A∈E.powerset,if void a b J A then t A else 0)=
        scale a b J E w*∑ s : V → Bool,if pins J true s then z s else 0 := by
    rw [Finset.sum_congr rfl (fun A h => (pin_column a b J E A (Finset.mem_powerset.mp h) w).symm),
      ←Finset.mul_sum,Finset.sum_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro s _
    by_cases h : pins J true s <;> simp [h,z,row_sum]
  let f := fun s : V → Bool => if pins J false s then z s else 0
  have flipEq := (@CoverEvents132.flip V).sum_comp f
  have swap (s : V → Bool) : f (CoverEvents132.flip s)=(if pins J true s then z s else 0) := by
    simp only [f,z,pin_flip,row_flip]
  simp_rw [swap] at flipEq
  change scale a b J E w*(∑ A∈E.powerset,if B⊆A then t A else 0)=
    (1-w^2)^B.card*∑ A∈E.powerset,if void a b J A then t A else 0
  rw [marked,plus]
  change _=_*( _* ∑ s : V → Bool, if pins J true s then z s else 0)
  rw [flipEq]
  ring

#print axioms duality
end
end CoverDuality132
