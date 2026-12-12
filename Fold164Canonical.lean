import Fold163Tree
open Finset Tile148 Classical Fold160 Fold161 Fold162 Fold163
open scoped BigOperators
noncomputable section
namespace Fold164
variable {n : ℕ}

def oriented (p : ArrayC n) := ∀ v i,v i=true → p (v,some i)=(1,0)

theorem merge_ok (p : ArrayC n) : oriented (merge p) := erased p

theorem idem {p : ArrayC n} (h : oriented p) : merge p=p := by
  funext e
  obtain ⟨v,_|i⟩ := e
  · simp [merge,back,forwardPart,reversePart,ahead,Fold160.mul]
  cases u : v i
  · have r : p (toggle i v,some i)=(1,0) := h _ _ (by simp [toggle,u])
    simp [merge,back,forwardPart,reversePart,ahead,r,show toggle i v i=true by simp [toggle,u],
      u,Fold160.mul]
  · rw [erased p v i u,h v i u]

theorem inherited {p : ArrayC (n+1)} (h : oriented p) {S : Finset (Key n)}
    (g : S ∈ good p) : oriented (adjust p S) := by
  intro v i w
  have r (b : Bool) : lower p b (v,some i)=(1,0) :=
    h _ i.succ (by simp [w])
  have t : (v,some i) ∉ S := by
    intro a
    exact first_intact (mem_filter.mp g).2.1 (v,some i) (by simp [first,pair,a,r,live])
  simp [adjust,update,t,r,off]

theorem one_way {p : ArrayC (n+1)} (h : oriented p) (v : Node n) :
    seam p true v=(1,0) := h _ 0 (by simp)

theorem coeff_in (p : ArrayC (n+1)) (S : Finset (Key n)) :
    S ∈ good p ↔ S ∈ closed univ ∧ passes (adjust p S) :=
  mem_filter

theorem children {p : ArrayC (n+1)} (o : oriented p) (S : Finset (Key n))
    (h : S ∈ survivors p) : oriented (child p S) := by
  rw [child,idem o]
  have t := lift h
  rw [idem o] at t
  exact inherited o t

#print axioms idem
#print axioms inherited
end Fold164
