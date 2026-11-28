import TripodFamily131

namespace BranchHull132
open Sparse57 (Point)
open Incident102 (tip)
open TripodFamily131 AnimalSize131 FiberSize131
noncomputable section

def xend (n : ℕ) : Point := (n,0,0)
def yend (n : ℕ) : Point := (0,n,0)
def zend (n : ℕ) : Point := (0,0,n)

theorem erase_x (a b c : ℕ) : (arms (a+1) b c).erase (xend (a+1))=arms a b c := by
  ext ⟨x,y,z⟩
  simp only [Finset.mem_erase,TripodFamily131.mem,xend,Prod.mk.injEq,Nat.cast_add,Nat.cast_one]
  simp only [ne_eq,Prod.mk.injEq]
  omega
theorem erase_y (a b c : ℕ) : (arms a (b+1) c).erase (yend (b+1))=arms a b c := by
  ext ⟨x,y,z⟩
  simp only [Finset.mem_erase,TripodFamily131.mem,yend,Prod.mk.injEq,Nat.cast_add,Nat.cast_one]
  simp only [ne_eq,Prod.mk.injEq]
  omega
theorem erase_z (a b c : ℕ) : (arms a b (c+1)).erase (zend (c+1))=arms a b c := by
  ext ⟨x,y,z⟩
  simp only [Finset.mem_erase,TripodFamily131.mem,zend,Prod.mk.injEq,Nat.cast_add,Nat.cast_one]
  simp only [ne_eq,Prod.mk.injEq]
  omega

theorem propagate {s : Finset Point} (g : Grow s) (P : Point → Prop)
    (keep : ∀ p∈s,∀ q∈s,Adj p q → (P p ↔ P q)) :
    ∀ p∈s,∀ q∈s,P p ↔ P q := by
  induction g with
  | one u => simp
  | @add t _ u v hu edge ih =>
    have old := ih (fun p hp q hq e => keep p (Finset.mem_insert_of_mem hp) q (Finset.mem_insert_of_mem hq) e)
    have uv := keep u (Finset.mem_insert_of_mem hu) v (Finset.mem_insert_self _ _) edge
    intro p hp q hq
    simp only [Finset.mem_insert] at hp hq
    rcases hp with eqp|hp <;> rcases hq with eqq|hq
    · rw [eqp,eqq]
    · rw [eqp]; exact uv.symm.trans (old u hu q hq)
    · rw [eqq]; exact (old p hp u hu).trans uv
    · exact old p hp q hq

theorem same_side (a b c : ℕ) (p : Point) (d : Fin 3) (start : p∈arms a b c)
    (stop : tip (p,d)∈arms a b c) (nonzero : p≠0) :
    0<p.1 ↔ 0<(tip (p,d)).1 := by
  rcases p with ⟨x,y,z⟩
  rw [TripodFamily131.mem] at start
  change ¬((x,y,z)=(0,0,0)) at nonzero
  simp only [Prod.mk.injEq] at nonzero
  fin_cases d
  · change (x+1,y,z)∈arms a b c at stop
    rw [TripodFamily131.mem] at stop
    change 0<x ↔ 0<x+1
    omega
  · rfl
  · rfl

theorem origin {s : Finset Point} (g : Grow s) {a b c : ℕ} (sub : s⊆arms (a+1) (b+1) (c+1))
    (hx : xend (a+1)∈s) (hy : yend (b+1)∈s) : (0:Point)∈s := by
  by_contra missing
  have across (p : Point) (hp : p∈s) (q : Point) (hq : q∈s) (adj : Adj p q) : 0<p.1 ↔ 0<q.1 := by
    obtain ⟨⟨e,d⟩,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := adj
    · exact same_side _ _ _ e d (sub hp) (sub hq) (fun eqn => missing (eqn ▸ hp))
    · exact (same_side _ _ _ e d (sub hq) (sub hp) (fun eqn => missing (eqn ▸ hq))).symm
  have bridge := propagate g (fun p => 0<p.1) across _ hx _ hy
  simp [xend,yend] at bridge

theorem ray_covered {s : Finset Point} (g : Grow s) {a b c : ℕ} (sub : s⊆arms a b c)
    (zero : (0:Point)∈s) (d : Fin 3) (n : ℕ) (hend : point d n (0,0)∈s)
    (i : ℤ) (hi : 0≤i) (le : i≤n) : point d i (0,0)∈s := by
  by_cases eqn : i=0
  · subst i
    fin_cases d <;> exact zero
  have z : (0:ℤ)∈layers s d := by
    have h := Finset.mem_image_of_mem (axis d) zero
    simpa only [show axis d 0=0 from by fin_cases d <;> rfl] using h
  have e : (n:ℤ)∈layers s d := by
    have h := Finset.mem_image_of_mem (axis d) hend
    simpa only [ax] using h
  obtain ⟨⟨x,y,z⟩,hit,coord⟩ := Finset.mem_image.mp (layers_interval g d _ z _ e i hi le)
  have box := (TripodFamily131.mem _ _ _ _ _ _).mp (sub hit)
  suffices same : point d i (0,0)=(x,y,z) by rwa [same]
  fin_cases d <;> simp [point,axis] at coord ⊢ <;> omega

theorem hull {s : Finset Point} (g : Grow s) {a b c : ℕ} (sub : s⊆arms (a+1) (b+1) (c+1))
    (hx : xend (a+1)∈s) (hy : yend (b+1)∈s) (hz : zend (c+1)∈s) :
    s=arms (a+1) (b+1) (c+1) := by
  apply Finset.Subset.antisymm sub
  rintro ⟨x,y,z⟩ hp
  have origin0 := origin g sub hx hy
  rcases (TripodFamily131.mem _ _ _ _ _ _).mp hp with
    ⟨hx0,hxa,rfl,rfl⟩|⟨rfl,hy0,hyb,rfl⟩|⟨rfl,rfl,hz0,hzc⟩
  · exact ray_covered g sub origin0 0 (a+1) hx x hx0 hxa
  · exact ray_covered g sub origin0 1 (b+1) hy y hy0 hyb
  · exact ray_covered g sub origin0 2 (c+1) hz z hz0 hzc

end
end BranchHull132
