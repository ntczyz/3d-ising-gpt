import Geo29
namespace Geo29
open Face
noncomputable section
def sites (R : ℕ) : Finset P :=
  let I := Finset.Icc (-(3*(R:ℤ))) (3*(R:ℤ))
  I ×ˢ (I ×ˢ I)
theorem mother_in_box (c : Cell) (R : ℕ) (p : P) (_hr : 1≤R) (h : parent c R p) :
    p∈sites R := by
  obtain ⟨x,y,z⟩ := p
  simp only [sites,Finset.mem_product,Finset.mem_Icc]
  cases c with
  | oct =>
    have a:=h mm; have b:=h mp; have c:=h pm; have d:=h pp
    simp [ell,sx,sy,OctaBins28.layer] at a b c d
    omega
  | pos => simp [parent,ell,sx,sy,OctaBins28.layer] at h; omega
  | neg => simp [parent,ell,sx,sy,OctaBins28.layer] at h; omega

def owned (c : Cell) (R : ℕ) (f : Face) (d : Dir) : Finset P := by
  classical exact (sites R).filter (fun p => parent c R p ∧ parent c R (tip d p) ∧ owner c R p d=some f)
theorem mem_owned (c R f d p) (hr : 1≤R) : p∈owned c R f d ↔
    parent c R p ∧ parent c R (tip d p) ∧ owner c R p d=some f := by
  classical
  simp only [owned,Finset.mem_filter]
  exact ⟨And.right,fun h => ⟨mother_in_box _ _ _ hr h.1,h⟩⟩
theorem unique_owner (c : Cell) (R : ℕ) (d : Dir) (p : P) (hr : 1≤R) (h : parent c R p ∧ parent c R (tip d p)) :
    (∃! f, p∈owned c R f d) ↔ code c R p≠code c R (tip d p) := by
  constructor
  · rintro ⟨f,hf,_⟩ eq
    have hx := ((mem_owned _ _ _ _ _ hr).mp hf).2.2
    rw [(owner_none _ _ _ _).mpr eq] at hx
    contradiction
  · intro neq
    cases e : owner c R p d with
    | none => exact (neq ((owner_none _ _ _ _).mp e)).elim
    | some f =>
      refine ⟨f,(mem_owned _ _ _ _ _ hr).mpr ⟨h.1,h.2,e⟩,?_⟩
      intro j hj
      have hx:=((mem_owned _ _ _ _ _ hr).mp hj).2.2
      rw [e] at hx
      exact (Option.some.inj hx).symm

def stripe (c : Cell) (R : ℕ) (f : Face) (d : Dir) (g : Face) (t : ℤ)
    (k scale : ℕ) : Finset P := by
  classical exact (owned c R f d).filter (fun p =>
    t+scale*((k+1)^3:ℕ) ≤ ell g p ∧ ell g p<t+scale*((k+2)^3:ℕ))
theorem stripe_card (c R f d g t k scale) (hr : 1≤R) (different : f≠g) :
    (stripe c R f d g t k scale).card≤49*scale*R*(k+1)^2 := by
  classical
  have note (p) (hp : p∈stripe c R f d g t k scale) :=
    (Finset.mem_filter.mp hp)
  apply OctaBins28.signed_bin_any _ (sx f) (sy f) (sx g) (sy g)
    (threshold c R f-(if slope f d=1 then 1 else 0)) t R k scale hr
  · cases f <;> cases g <;> simp_all [sx,sy]
  · intro p hp
    exact tail_layer _ _ _ _ _ ((mem_owned _ _ _ _ _ hr).mp (note p hp).1).2.2
  · intro p hp
    have hb:=mother_in_box _ _ _ hr (((mem_owned _ _ _ _ _ hr).mp (note p hp).1).1)
    simp only [sites,Finset.mem_product,Finset.mem_Icc] at hb
    exact ⟨hb.1,hb.2.1⟩
  · intro p hp; exact (note p hp).2
end
end Geo29
