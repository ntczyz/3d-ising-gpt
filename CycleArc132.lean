import CycleMobius132
namespace CycleArc132
open Sparse57 (Point)
open Incident102 (Edge tip)
open CutCount131 CubicSupport131 CycleTrace132 CycleLattice132 Linked131 AnimalSize131 CycleMobius132
open RodInteraction131 (localE)
open RodTransfer131 (rod)
open scoped BigOperators
noncomputable section

theorem neighbours (C : CycleLattice132.Ring n) (i j : Fin (n+1)) :
    Adj (C.site i) (C.site j) ↔ next i=j ∨ next j=i := by
  have oriented (i j : Fin (n+1)) (e : Edge) (a : e.1=C.site i) (b : tip e=C.site j) :
      next i=j ∨ next j=i := by
    have inside (u : Fin (n+1)) : C.site u∈carrier C := Finset.mem_image_of_mem _ (Finset.mem_univ _)
    obtain ⟨k,rfl⟩ := C.induced e ((edge_mem _ _).mpr ⟨a ▸ inside i,b ▸ inside j⟩)
    rcases C.ends k with ⟨f,t⟩|⟨f,t⟩
    · have ki:=C.sites_inj (f.symm.trans a); exact Or.inl (ki ▸ C.sites_inj (t.symm.trans b))
    · have kj:=C.sites_inj (t.symm.trans b); exact Or.inr (kj ▸ C.sites_inj (f.symm.trans a))
  constructor
  · rintro ⟨e,⟨l,r⟩|⟨l,r⟩⟩
    · exact oriented i j e l r
    · exact (oriented j i e l r).symm
  · rintro (rfl|h)
    · exact ⟨C.bond i,C.ends i⟩
    · subst i; exact ⟨C.bond j,(C.ends j).symm⟩

def pos (base : Fin (n+1)) (h : Nat) := base+(h:Fin (n+1))
theorem position (base : Fin (n+1)) (i j : Nat) (hi : i≤n) (hj : j≤n) :
    pos base i=pos base j ↔ i=j := by
  unfold pos
  rw [add_right_inj]
  constructor
  · intro e
    have h := congrArg Fin.val e
    simpa only [Fin.val_natCast,Nat.mod_eq_of_lt (by omega : i<n+1),Nat.mod_eq_of_lt (by omega : j<n+1)] using h
  · rintro rfl; rfl

theorem at_offset (j base : Fin (n+1)) : pos base (j-base).val=j := by simp [pos]
theorem next_pos (base : Fin (n+1)) (i : Nat) : next (pos base i)=pos base (i+1) := by
  simp [next,pos,add_assoc]
theorem next_position (base : Fin (n+1)) (i j : Nat) (hi : i≤n) (jl : 1≤j) (hj : j≤n) :
    next (pos base i)=pos base j ↔ i+1=j := by
  rw [next_pos]
  by_cases e : i=n
  · subst i
    have endp : pos base (n+1)=pos base 0 := by
      unfold pos
      congr 1
      apply Fin.ext
      simp only [Fin.val_natCast,Nat.mod_self,Nat.zero_mod]
    rw [endp,position base 0 j (by omega) hj]
    omega
  · exact position base _ _ (by omega) hj

theorem rod_read (h : Nat) (p : Point) (hp : p∈rod h) :
    1≤p.1.toNat ∧ p.1.toNat≤h ∧ p=((p.1.toNat:ℤ),1,1) := by
  rcases p with ⟨x,y,z⟩
  obtain ⟨a,b,rfl,rfl⟩ := (RodTransfer131.rod_mem _ _ _ _).mp hp
  have cast : (x.toNat:ℤ)=x := Int.toNat_of_nonneg (by omega)
  dsimp only; exact ⟨by omega,by omega,by simp [Int.toNat_of_nonneg (by omega : 0≤x)]⟩

theorem axial (a b : Nat) : Adj ((a:ℤ),1,1) ((b:ℤ),1,1) ↔ a+1=b ∨ b+1=a := by
  have tiptest (a b : Nat) (d : Fin 3) (e : tip (((a:ℤ),1,1),d)=((b:ℤ),1,1)) : a+1=b := by
    have cases3 : d=0 ∨ d=1 ∨ d=2 := by fin_cases d <;> decide
    rcases cases3 with rfl|rfl|rfl <;>
      norm_num [tip,show (2:Fin 3)≠0 by decide,show (2:Fin 3)≠1 by decide] at e
    omega
  constructor
  · rintro ⟨⟨p,d⟩,⟨rfl,e⟩|⟨rfl,e⟩⟩
    · exact Or.inl (tiptest _ _ _ e)
    · exact Or.inr (tiptest _ _ _ e)
  · rintro (rfl|h)
    · exact ⟨(((a:ℤ),1,1),0),Or.inl ⟨rfl,by simp [tip]⟩⟩
    · subst a; exact ⟨(((b:ℤ),1,1),0),Or.inr ⟨rfl,by simp [tip]⟩⟩

def embed (C : CycleLattice132.Ring n) (base : Fin (n+1)) (skip : Nat) (p : Point) :=
  C.site (pos base (p.1.toNat+skip))

theorem arc_iso (C : CycleLattice132.Ring n) (base : Fin (n+1)) (skip h : Nat) (room : h+skip≤n) :
    Set.InjOn (embed C base skip) (rod h : Set Point) ∧
    ∀ p∈rod h,∀ q∈rod h,Adj (embed C base skip p) (embed C base skip q) ↔ Adj p q := by
  constructor
  · intro p hp q hq eqn
    obtain ⟨_,pu,ep⟩ := rod_read _ _ hp
    obtain ⟨_,qu,eq⟩ := rod_read _ _ hq
    obtain eqn := C.sites_inj eqn
    have ix := (position base _ _ (by omega : p.1.toNat+skip≤n) (by omega : q.1.toNat+skip≤n)).mp eqn
    exact ep.trans ((congrArg (fun i : Nat => ((i:ℤ),1,1)) (show p.1.toNat=q.1.toNat by omega)).trans eq.symm)
  · intro p hp q hq
    obtain ⟨pl,pu,ep⟩ := rod_read _ _ hp
    obtain ⟨ql,qu,eq⟩ := rod_read _ _ hq
    have ax : Adj p q ↔ p.1.toNat+1=q.1.toNat ∨ q.1.toNat+1=p.1.toNat :=
      (congrArg₂ Adj ep eq).to_iff.trans (axial _ _)
    rw [ax,embed,embed,neighbours,next_position _ _ _ (by omega) (by omega) (by omega),
      next_position _ _ _ (by omega) (by omega) (by omega)]
    omega

theorem local_iso (s : Finset Point) (f : Point → Point) (inj : Set.InjOn f s)
    (adj : ∀ p∈s,∀ q∈s,Adj (f p) (f q) ↔ Adj p q) (k : Nat) :
    localE (s.image f) k=localE s k := by
  rw [RodInteraction131.eval,RodInteraction131.eval]
  unfold zeta
  rw [GraphWeight131.powerset_sum f s inj]
  apply Finset.sum_congr rfl; intro t ht
  have sub:=Finset.mem_powerset.mp ht
  exact GraphWeight131.invariant _ _ (inj.mono sub) (fun p hp q hq => adj p (sub hp) q (sub hq)) _

theorem arc_energy (C : CycleLattice132.Ring n) (base : Fin (n+1)) (skip h k : Nat)
    (room : h+skip≤n) : localE ((rod h).image (embed C base skip)) k=localE (rod h) k :=
  local_iso _ _ (arc_iso C base skip h room).1 (arc_iso C base skip h room).2 _

end
end CycleArc132
