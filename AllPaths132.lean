import RingCount132

namespace AllPaths132
open Sparse57 (Point)
open AnimalSize131 (Adj)
open RodTransfer131 (rod)
open RingCount132 (Word delta position visited decoded)
open Place131 (shape shift)
noncomputable section

structure Model (n : ℕ) (s : Finset Point) where
  site : Fin (n+1) → Point
  injective : Function.Injective site
  cover : Finset.univ.image site=s
  contact : ∀ i j,Adj (site i) (site j) ↔ i.val+1=j.val ∨ j.val+1=i.val

def IsPath (s : Finset Point) := ∃ n,Nonempty (Model n s)

theorem size (C : Model n s) : s.card=n+1 := by
  rw [←C.cover,Finset.card_image_of_injective _ C.injective,Finset.card_univ,Fintype.card_fin]

def axial {n : ℕ} (i : Fin (n+1)) : Point := (((i.val+1:ℕ):ℤ),1,1)

theorem axial_inj {n : ℕ} : Function.Injective (@axial n) := by
  intro i j h
  have eqn := congrArg Prod.fst h
  change ((i.val+1:ℕ):ℤ)=((j.val+1:ℕ):ℤ) at eqn
  exact Fin.ext (by omega)

theorem axial_rod (n : ℕ) : Finset.univ.image (@axial n)=rod (n+1) := by
  ext p
  constructor
  · intro h; obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp h
    rw [axial,RodTransfer131.rod_mem]
    exact ⟨by omega,by omega,rfl,rfl⟩
  · intro h
    obtain ⟨lo,hi,eqn⟩ := CycleArc132.rod_read _ _ h
    refine Finset.mem_image.mpr ⟨⟨p.1.toNat-1,by omega⟩,Finset.mem_univ _,?_⟩
    unfold axial
    simpa only [Nat.sub_add_cancel lo] using eqn.symm

def straighten (C : Model n s) (p : Point) := axial (Function.invFun C.site p)

theorem straight_site (C : Model n s) (i : Fin (n+1)) : straighten C (C.site i)=axial i := by
  rw [straighten,Function.leftInverse_invFun C.injective i]

theorem straighten_iso (C : Model n s) :
    Set.InjOn (straighten C) (s : Set Point) ∧
    (∀ p∈s,∀ q∈s,Adj (straighten C p) (straighten C q) ↔ Adj p q) ∧
    s.image (straighten C)=rod (n+1) := by
  have get (p : Point) (hp : p∈s) : ∃ i,C.site i=p := by
    rw [←C.cover,Finset.mem_image] at hp; exact ⟨hp.choose,hp.choose_spec.2⟩
  constructor
  · intro p hp q hq he
    obtain ⟨i,rfl⟩ := get p hp; obtain ⟨j,rfl⟩ := get q hq
    rw [straight_site,straight_site] at he
    rw [axial_inj he]
  constructor
  · intro p hp q hq
    obtain ⟨i,rfl⟩ := get p hp; obtain ⟨j,rfl⟩ := get q hq
    rw [straight_site,straight_site,C.contact,axial,axial,CycleArc132.axial]
    omega
  · calc
      _ = (Finset.univ.image C.site).image (straighten C) := congrArg _ C.cover.symm
      _ = Finset.univ.image (@axial n) := by
        rw [Finset.image_image]; exact Finset.image_congr (fun i _ => straight_site C i)
      _ = _ := axial_rod _

theorem weight (C : Model n s) (k : ℕ) : Orbit131.weight k s=Orbit131.weight k (rod (n+1)) := by
  obtain ⟨inj,adj,img⟩ := straighten_iso C
  rw [←img,GraphWeight131.invariant _ _ inj adj]

theorem rod_per (n : ℕ) : CubicSupport131.per (rod (n+1))=4*n+6 := by
  induction n with
  | zero =>
    have eqn : rod 1={RodTransfer131.p 1} := by
      rw [RodTransfer131.rod_step 0]
      have e : rod 0=∅ := by ext ⟨x,y,z⟩; rw [RodTransfer131.rod_mem]; simp; omega
      simp [e]
    rw [eqn,RodTransfer131.single_per]
  | succ n ih =>
    have hit : RodTransfer131.p (n+1)∈rod (n+1) := by simp [RodTransfer131.p,RodTransfer131.rod_mem]
    have step : rod (n+1+1)=insert (RodTransfer131.p (n+1+1)) (rod (n+1)) := by
      rw [RodTransfer131.rod_step (n+1)]; ext p; simp [or_comm]
    rw [step,RodTransfer131.per_step _ _ Finset.Subset.rfl,if_pos hit,ih]
    omega

theorem perimeter (C : Model n s) : CubicSupport131.per s=4*n+6 := by
  obtain ⟨inj,adj,img⟩ := straighten_iso C
  have left := GraphWeight131.perimeter_edges s
  have right := GraphWeight131.perimeter_edges (s.image (straighten C))
  have edges := GraphWeight131.adj_count _ _ inj adj
  rw [Finset.card_image_of_injOn inj,edges,img,rod_per] at right
  omega

theorem positions (C : Model n s) : ∃ w : Word n,∀ i,C.site i=C.site 0+position w i := by
  have each (i : Fin n) : ∃ j : RingCount132.Letter,C.site i.succ=C.site i.castSucc+delta j := by
    obtain ⟨e,h⟩ := (C.contact i.castSucc i.succ).2 (Or.inl rfl)
    exact RingCount132.direction e h
  choose w hw using each
  refine ⟨w,?_⟩
  apply Fin.induction
  · simp [position]
  · intro i ih; rw [hw i,ih]; simp [position,add_assoc]

theorem normalized (C : Model n s) (live : s.Nonempty) :
    ∃ w : Word n, decoded w=shape s live := by
  obtain ⟨w,hw⟩ := positions C
  have region : s=shift (C.site 0) (visited w) := by
    apply C.cover.symm.trans
    rw [visited,shift,Finset.image_image]
    exact Finset.image_congr (fun i _ => hw i)
  refine ⟨w,?_⟩
  have equal {a b : Finset Point} (ha : a.Nonempty) (hb : b.Nonempty) (h : a=b) :
      shape a ha=shape b hb := by subst b; rfl
  apply Eq.trans _ (equal (Place131.nonempty_shift (RingCount132.visited_live w) (C.site 0)) live region.symm)
  unfold decoded shape
  rw [Place131.corner_shift,Place131.shift_shift]
  congr 1
  abel

#print axioms weight
#print axioms perimeter
#print axioms normalized
end
end AllPaths132
