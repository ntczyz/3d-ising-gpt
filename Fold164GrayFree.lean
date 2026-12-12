import Fold164GrayField
open Fold160 Classical
noncomputable section
namespace Fold164.Gray
variable {n : ℕ}

def agrees (r : ℕ) (x y : Node n) := ∀ j : Fin n,j.val < r → x j=y j
def invariant (l : List (Fin n)) (f : Node n → Bool) :=
  ∀ i x,after l (edge i) x → f x=f (toggle i x)

theorem descend (l : List (Fin n)) {f : Node n → Bool} (g : invariant l f)
    (i : Fin n) (u : stop l ≤ i.val)
    (h : ∀ x y,agrees (i.val+1) x y → f x=f y) :
    ∀ x y,agrees i.val x y → f x=f y := by
  intro x y q
  let z : Node n := fun j => if j<i then x j else target i j
  have start : z i=false := by simp [z,target]
  have valid : edge i z := by
    refine ⟨start,fun j e => ?_⟩
    simp [z,not_lt.mpr e.le,target]
  have jump := g i z ((edge_shape i l z).mpr ⟨(stop_iff l i).mpr u,valid⟩)
  have half (a : Node n) (p : agrees i.val x a) : f a=f z := by
    cases w : a i
    · apply h
      intro j hj
      by_cases v : j=i
      · subst j; rw [w,start]
      · have r : j<i := by omega
        simpa [z,r] using (p j r).symm
    · rw [jump]
      apply h
      intro j hj
      by_cases v : j=i
      · subst j; simp [w,toggle,start]
      · have r : j<i := by omega
        simpa [toggle,v,z,r] using (p j r).symm
  exact (half x (fun _ _ => rfl)).trans (half y q).symm

theorem connected (l : List (Fin n)) {f : Node n → Bool} (g : invariant l f) :
    ∀ x y,agrees (stop l) x y → f x=f y := by
  have t : ∀ d r : ℕ,r+d=n → stop l ≤ r → ∀ x y,agrees r x y → f x=f y := by
    intro d
    induction d with
    | zero =>
      intro r e _ x y a
      exact congrArg f (funext fun j => a j (by omega))
    | succ d ih =>
      intro r e u
      exact descend l g ⟨r,by omega⟩ u (ih (r+1) (by omega) (by omega))
  exact t (n-stop l) (stop l) (Nat.add_sub_of_le (stop_le l)) le_rfl

theorem grounded {l : List (Fin n)} (e : l ≠ []) {f : Node n → Bool}
    (g : invariant l f) (p : ∀ x,field l x → f x=false) : ∀ x,f x=false := by
  obtain ⟨i,s,b⟩ := touched l e
  intro x
  let y : Node n := fun j => if j.val<stop l then x j else target i j
  have a : agrees (stop l) x y := by
    intro j hj
    simp [y,hj]
  rw [connected l g x y a]
  apply p
  rw [b]
  intro j hj
  simp [y,target,show ¬j.val<stop l by omega]

theorem all_one {f : Node n → Bool} (g : invariant [] f) (x y : Node n) : f x=f y :=
  connected [] g x y (by simp [agrees,stop])

#print axioms connected
#print axioms grounded
#print axioms all_one
end Fold164.Gray
