import Gate167Self
open Gate165 Grid165 Grid166 Finset Classical
open scoped BigOperators
noncomputable section
namespace Grid167
variable {B V : Type} [Fintype B] [Fintype V] [DecidableEq V]

def signature (r : B → Tag) (p : B × Face) := spin (bit (r p.1) p.2)

theorem sig_inj : Function.Injective (signature (B:=B)) := by
  intro r s e
  exact funext (fun b => unique_tag (fun i => congrFun e (b,i)))

def read (L : Layout B V) (x : State V) (b : B) := tag (x ∘ L b)
def words (L : Layout B V) := univ.image (read L)

theorem allowed (g : Film B V) (r : Bool × B → Tag) :
    survives (place g) mask r ↔ r∈words (place g) := by
  rw [shared_lift,words,mem_image]
  constructor
  · rintro ⟨u,h,e⟩
    refine ⟨u,mem_univ _,funext (fun b => ?_)⟩
    rw [read,e b,read_back]
  · rintro ⟨u,_,rfl⟩
    exact ⟨u,fun b => shift (u ∘ place g b),fun b => (write_back _).symm⟩

theorem encode (L : Layout B V) (x : State V) :
    label L x=signature (read L x) := funext (fun _ => character _ _)

theorem reindex (L : Layout B V) :
    labels L=(words L).image signature := by
  rw [labels,words,image_image]
  exact congrArg (fun u => univ.image u) (funext (encode L))

def sectionWord (L : Layout B V) (r : B → Tag) := leader L (signature r)
theorem right_inverse (L : Layout B V) {r : B → Tag} (h : r ∈ words L) :
    read L (sectionWord L r) = r := by
  have q : ∃ x,label L x=signature r := by
    obtain ⟨x,_,e⟩ := mem_image.mp h
    exact ⟨x,(encode L x).trans (congrArg signature e)⟩
  apply sig_inj
  rw [←encode,sectionWord,leader,dif_pos q]
  exact Classical.choose_spec q

theorem unit_phase (L : Layout B V) {z x : State V} (h : read L x=read L z)
    {r : B → Tag} (v : survives L mask r) :
    channel mask L r x=channel mask L r z := by
  have w : x ∈ fiber (record L) z := mem_filter.mpr
    ⟨mem_univ _,congrFun (by rw [encode,encode,h] : label L x=label L z)⟩
  have q : xorState z x ∈ kernel (record L) := by
    rw [←shift_fiber (valid L) z,Grid166.undo]; exact w
  have f : hom (channel mask L r) := boundary_mul L (mask ∘ r)
  have e := v _ q
  rw [f z x] at e
  have d : channel mask L r z * channel mask L r z=1 := by
    simp only [channel,boundary,←prod_mul_distrib,chi,sign_sq,prod_const_one]
  exact mul_left_cancel₀ (show channel mask L r z ≠ 0 by intro u; simp [u] at d) (e.trans d.symm)

#print axioms allowed
#print axioms reindex
#print axioms right_inverse
#print axioms unit_phase
end Grid167
