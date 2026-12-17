import Bond227
set_option autoImplicit false
namespace Six227
open Ferro198 GraphSources105 Finset Real
noncomputable section
variable {V I : Type} [DecidableEq V] [Fintype V]

def marked (a b : I→V) (E : Finset I) (H : Finset V) (K h : ℝ) :=
  insertAll (base H site h) E (fun e=>ends (a e) (b e)) (tanh K)

theorem good (a b : I→V) (E : Finset I) (H : Finset V) (K h : ℝ)
    (k : 0≤K) (p : 0≤h) : Ferro (marked a b E H K h) := by
  have v : Ferro (base H site h) :=
    ferro_grows Ferro.init (add_all _ _ _ _ (tanh_bounds p).1 (tanh_bounds p).2)
  exact ferro_grows v (add_all _ _ _ _ (tanh_bounds k).1 (tanh_bounds k).2)

theorem flipMoment (a b : I→V) (E : Finset I) (H : Finset V) (K h : ℝ) (i : V)
    (v : i∉H) (p : ∀e∈E,i≠a e ∧ i≠b e) : mom (marked a b E H K h) (site i)=0 := by
  have y (s : V→Bool) (j : V) (g : i≠j) : Field223.reverseAt i s j=s j := by
    change Field223.swap i s j=_
    exact if_neg (Ne.symm g)
  have e (s : V→Bool) : marked a b E H K h (Field223.reverseAt i s)=marked a b E H K h s := by
    simp only [marked,base,insertAll,unitChi,one_edge]
    congr 1
    · congr 1
      apply prod_congr rfl
      intro j q
      have g : i≠j := by rintro rfl; exact v q
      simp only [Field223.spin,y s j g]
    · apply prod_congr rfl
      intro j q
      rw [y s (a j) (p j q).1,y s (b j) (p j q).2]
  have t (s : V→Bool) : chi (site i) (Field223.reverseAt i s)= -chi (site i) s := by
    rw [unitChi,unitChi]
    exact Field223.spinSwap s i
  simpa only [mom,mul_comm (chi (site i) _) _] using
    Lattice220.oddCancel (Field223.reverseAt i) (marked a b E H K h) (chi (site i)) e t

theorem deleteField (a b : I→V) (E : Finset I) (K h : ℝ) (i : V) :
    law a b E K h=bond (marked a b E (univ.erase i) K h) (tanh h) (site i) := by
  have t : base univ site h = bond (base (univ.erase i) site h) (tanh h) (site i) := by
    simpa only [insert_erase (mem_univ i),base] using
      step (fun _=>1 : Weight V) (univ.erase i) site (tanh h) i (not_mem_erase _ _)
  funext s
  rw [law,t,marked,insertAll,bond,bond,insertAll]
  ring

theorem isolate (a b : I→V) (E : Finset I) (K h : ℝ) (k : 0≤K) (p : 0≤h)
    (i : V) (no : ∀e∈E, i≠a e ∧ i≠b e) : mean (law a b E K h) (site i)=tanh h := by
  rw [deleteField a b E K h i]
  exact fieldDirect _ _ _ (good _ _ _ _ K h k p)
    (flipMoment a b E _ K h i (not_mem_erase _ _) no)

#print axioms good
#print axioms flipMoment
#print axioms deleteField
#print axioms isolate
end
end Six227
