import Mix223
set_option autoImplicit false
namespace Field223
open Finset Real
noncomputable section
variable {V : Type} [DecidableEq V] {S : Finset V}

def replaceAt (i : V) (h : V→ℝ) (x : ℝ) := fun j=>if j=i then x else h j
def dominates (S : Finset V) (h g : V→ℝ) := ∀ i∈S, |g i|≤h i

variable [Fintype V]
def Claims (S : Finset V) (J : V→V→ℝ) (h g : V→ℝ) :=
  partition S J g≤partition S J h ∧ ∀ c,variance S J h c≤variance S J g c

theorem reflexive (S : Finset V) (J : V→V→ℝ) (h g : V→ℝ) (e : ∀i∈S,h i=g i) :
    Claims S J h g := by
  refine ⟨(lawAgree J h g h h e (fun _ _=>rfl)).1.ge,?_⟩
  exact fun c=>(lawAgree J h g c c e (fun _ _=>rfl)).2.2.le

theorem localPin (J : V→V→ℝ) (h : V→ℝ) (i : V) (r : i∉S) (x : ℝ) :
    partition S J (pin J (replaceAt i h 0) i x)=partition S J (pin J h i x) := by
  refine (lawAgree J _ _ h h ?_ (fun _ _=>rfl)).1
  intro j w
  have q : j≠i := by rintro rfl;contradiction
  simp [pin,replaceAt,q]

theorem zeroFieldPart (J : V→V→ℝ) (h : V→ℝ) (i : V) (r : i∉S) :
    2*partition (insert i S) J (replaceAt i h 0)=exp (J i i)*
    (partition S J (pin J h i 1)+partition S J (pin J h i (-1))) := by
  rw [partitionStep J _ r,localPin J h i r,localPin J h i r]
  simp [replaceAt]

theorem zeroFieldVar (J : V→V→ℝ) (h c : V→ℝ) (i : V) (r : i∉S) (y : ℝ) :
    variance (insert i S) J (replaceAt i h 0) (replaceAt i c (y/2))=
    blend (odds S J h i) (variance S J (pin J h i 1) c) (variance S J (pin J h i (-1)) c)
      (y+(mean S J (pin J h i 1) c-mean S J (pin J h i (-1)) c)) := by
  have v : ∀j∈S,j≠i := by rintro j w rfl;contradiction
  have t := fun x:ℝ=> lawAgree (S:=S) J (pin J (replaceAt i h 0) i x) (pin J h i x)
    (replaceAt i c (y/2)) c (fun j w=>by simp [pin,replaceAt,v j w])
    (fun j w=>by simp [replaceAt,v j w])
  rw [mixVariance J _ _ r,odds,odds,(t 1).1,(t (-1)).1,(t 1).2.1,(t (-1)).2.1,
    (t 1).2.2,(t (-1)).2.2]
  simp [replaceAt,show 2*(y/2)=y by ring]

#print axioms reflexive
#print axioms localPin
#print axioms zeroFieldPart
#print axioms zeroFieldVar
end
end Field223
