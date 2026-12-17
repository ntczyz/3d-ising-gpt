import Close218
set_option autoImplicit false
namespace Cumulant218
variable {V R S : Type} [DecidableEq V] [CommRing R] [CommRing S]

theorem zeroBase (G : List (Wire V R)) (P : R→+* S)
    (h : ∀e∈G,P e.t=0) : P (table G 0)=1 := by
  induction G with
  | nil =>
    have v : initial V R 0=1 := initialInd.1
    rw [table,v,map_one]
  | cons e G ih =>
    have b := h e (List.mem_cons_self _ _)
    have t := ih (fun x j => h _ (List.mem_cons_of_mem e j))
    simp only [table,map_add,map_mul,b,t,zero_mul,add_zero]

theorem regularBase (G : List (Wire V R)) (P : R→+* S)
    (h : ∀e∈G,P e.t=0) (a : ∀x:R,P x=1 → ∃y,y*x=1) :
    regular G ∧ ∃d,d*table G 0=1 := by
  refine ⟨?_,a _ (zeroBase _ _ h)⟩
  induction G with
  | nil => exact trivial
  | cons e G ih =>
    have g := fun x j => h x (List.mem_cons_of_mem e j)
    exact ⟨ih g,a _ (zeroBase _ _ g)⟩

theorem universal (G : List (Wire V R)) (P : R→+* S)
    (h : ∀e∈G,P e.t=0) (a : ∀x:R,P x=1 → ∃y,y*x=1) :
    ∃d:R,d*table G 0=1 ∧ ∀m:ℕ,∀c:V,∀L:List V,L.length+1=2*m →
      (2:R)^(m-1) ∣ cumulant c (fun s => d*table G s) L := by
  obtain ⟨w,d,j⟩ := regularBase G P h a
  exact ⟨d,j,exactDiv G d w j⟩

#print axioms zeroBase
#print axioms regularBase
#print axioms universal
end Cumulant218
