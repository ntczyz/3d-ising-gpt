import CubicSupport131

namespace Orbit131
open Sparse57 (Point)
open Incident102 (Edge tip)
open CubicSupport131 Linked131 Connected131 PowerSeries
open scoped BigOperators
noncomputable section

def shift (o : Point) (s : Finset Point) := s.image (fun p => o+p)

@[simp] theorem shift_mem (o p : Point) (s : Finset Point) :
    o+p ∈ shift o s ↔ p∈s := by simp [shift]

@[simp] theorem shift_back (o : Point) (s : Finset Point) :
    shift (-o) (shift o s)=s := by
  unfold shift
  simp only [Finset.image_image,Function.comp_def,neg_add_cancel_left,Finset.image_id']

theorem shift_mono (o : Point) {s t : Finset Point} (h : s⊆t) :
    shift o s⊆shift o t := Finset.image_subset_image h

theorem ambient {u v s : Finset Point} (hu : s⊆u) (hv : s⊆v) (k : ℕ) :
    phi per u k s = phi per v k s := by
  apply zeta_unique
  intro t ht
  exact (energy_coefficient (ht.trans hu) k).symm.trans (energy_coefficient (ht.trans hv) k)

def weight (k : ℕ) (s : Finset Point) := phi per s k s

theorem ambient_weight {u s : Finset Point} (hu : s⊆u) (k : ℕ) :
    phi per u k s = weight k s := ambient hu Finset.Subset.rfl k

def edgeShift (o : Point) (e : Edge) : Edge := (o+e.1,e.2)

@[simp] theorem tip_shift (o : Point) (e : Edge) : tip (edgeShift o e)=o+tip e := by
  rcases o with ⟨a,b,c⟩
  rcases e with ⟨⟨x,y,z⟩,d⟩
  fin_cases d <;> simp [edgeShift,tip,Prod.mk_add_mk,add_assoc]

theorem boundary_shift (o : Point) (s : Finset Point) :
    boundary (shift o s)=(boundary s).image (edgeShift o) := by
  ext e
  let b := edgeShift (-o) e
  have hb : edgeShift o b=e := by simp [b,edgeShift]
  rw [← hb]
  simp only [Finset.mem_image,mem_boundary,tip_shift]
  change (¬ (o+b.1∈shift o s ↔ o+tip b∈shift o s)) ↔ _
  simp only [shift_mem]
  constructor
  · intro h
    exact ⟨b,h,rfl⟩
  · rintro ⟨a,ha,h⟩
    have h1 : o+a.1=o+b.1 := congrArg Prod.fst h
    have h2 := congrArg (fun e : Edge => e.2) h
    have eqn : a=b := Prod.ext (add_left_cancel h1) h2
    exact eqn ▸ ha

theorem per_shift (o : Point) (s : Finset Point) : per (shift o s)=per s := by
  unfold per
  rw [boundary_shift, Finset.card_image_of_injective]
  intro a b h
  have h1 : o+a.1=o+b.1 := congrArg Prod.fst h
  have h2 := congrArg (fun e : Edge => e.2) h
  exact Prod.ext (add_left_cancel h1) h2

theorem shift_sum {R : Type} [AddCommMonoid R] (f : Finset Point → R)
    (o : Point) (s : Finset Point) :
    (∑ a∈(shift o s).powerset,f a)=∑ a∈s.powerset,f (shift o a) := by
  symm
  apply Finset.sum_bij (fun a _ => shift o a)
  · intro a ha
    exact Finset.mem_powerset.mpr (shift_mono o (Finset.mem_powerset.mp ha))
  · intro a _ b _ eqn
    simpa using congrArg (shift (-o)) eqn
  · intro a ha
    refine ⟨shift (-o) a, Finset.mem_powerset.mpr ?_,?_⟩
    · simpa using shift_mono (-o) (Finset.mem_powerset.mp ha)
    · simpa using shift_back (-o) a
  · intros
    rfl

theorem energy_shift (o : Point) (t : Finset Point) :
    F per (shift o t)=F per t := by
  simp only [F,energyNum,Q,shift_sum,per_shift]

theorem covariance (o : Point) {s u : Finset Point} (hs : s⊆u) (k : ℕ) :
    phi per (shift o u) k (shift o s) = phi per u k s := by
  apply zeta_unique (fun a => phi per (shift o u) k (shift o a)) (phi per u k) s
  intro t ht
  unfold zeta
  rw [←shift_sum, ←energy_coefficient (shift_mono o (ht.trans hs)) k,
    ←energy_coefficient (ht.trans hs) k, energy_shift]

theorem weight_shift (o : Point) (s : Finset Point) (k : ℕ) :
    weight k (shift o s)=weight k s := covariance o Finset.Subset.rfl k

end
end Orbit131
