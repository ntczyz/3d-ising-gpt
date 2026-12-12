import Fold163Count
open Finset Tile148 Classical Fold160 Fold161 Fold162
open scoped BigOperators
noncomputable section
namespace Fold163
variable {n : ℕ}

def eqMask (p q : C) := (p.1=0 ↔ q.1=0) ∧ (p.2=0 ↔ q.2=0)
def matchesAt (p q : ArrayC n) := ∀ e,eqMask (p e) (q e)

theorem mask_mul {p q r s : C} (u : nn p) (v : nn q) (w : nn r) (z : nn s)
    (h : eqMask p r) (g : eqMask q s) : eqMask (mul p q) (mul r s) := by
  simp only [eqMask,Fold160.mul,add_zero (mul_nonneg u.1 v.1) (mul_nonneg u.2 v.2),
    add_zero (mul_nonneg w.1 z.1) (mul_nonneg w.2 z.2),
    add_zero (mul_nonneg u.1 v.2) (mul_nonneg u.2 v.1),
    add_zero (mul_nonneg w.1 z.2) (mul_nonneg w.2 z.1),
    mul_eq_zero,h.1,h.2,g.1,g.2,iff_self,and_self]

theorem mask_update {p q : ArrayC (n+1)} (g : matchesAt p q) (S : Finset (Key n)) :
    matchesAt (update (lower p false) (lower p true) S)
      (update (lower q false) (lower q true) S) := by
  intro e
  rw [update,update]
  have h (b : Bool) : eqMask (lower p b e) (lower q b e) := g _
  split <;> simp only [eqMask,live,off,mul_eq_zero,(h false).1,(h false).2,(h true).1,
    (h true).2,iff_self,and_self]

theorem mask_adjust {p q : ArrayC (n+1)} (a : positive p) (b : positive q)
    (g : matchesAt p q) (S : Finset (Key n)) : matchesAt (adjust p S) (adjust q S) := by
  have t {w : ArrayC (n+1)} (m : positive w) (i : Bool) : positive (lower w i) := fun _ => m _
  have d {w : ArrayC (n+1)} (m : positive w) (i : Bool) (v : Node n) : nn (seam w i v) := m _
  rintro ⟨v,_|i⟩
  · exact mask_mul (nn_update (t a false) (t a true) S (v,none))
      (nn_mul (d a false v) (d a true v)) (nn_update (t b false) (t b true) S (v,none))
      (nn_mul (d b false v) (d b true v)) (mask_update g S (v,none))
      (mask_mul (d a false v) (d a true v) (d b false v) (d b true v) (g _) (g _))
  · exact mask_update g S (v,some i)

theorem mask_both {p q : ArrayC n} (g : matchesAt p q) : both p=both q := by
  ext e
  simp only [both,mem_filter,ne_eq,(g e).1,(g e).2]

theorem mask_pass {p q : ArrayC n} (g : matchesAt p q) : passes p ↔ passes q := by
  have f : forcedOn p=forcedOn q := by ext e; simp only [forcedOn,mem_filter,(g e).1]
  rw [passes,passes,mask_both g,f]
  have j (e : Key n) : p e=(0,0) ↔ q e=(0,0) := by
    rw [Prod.ext_iff,Prod.ext_iff]
    simp only [(g e).1,(g e).2]
  simp only [intact,ne_eq,j]

theorem mask_good {p q : ArrayC (n+1)} (a : positive p) (b : positive q)
    (g : matchesAt p q) : good p=good q := by
  ext S
  simp only [good,mem_filter,mask_pass (mask_adjust a b g S)]

def shadow (p : ArrayC n) : ArrayC n :=
  fun e => (if (p e).1=0 then 0 else 1,if (p e).2=0 then 0 else 1)

theorem shadow_nn (p : ArrayC n) : positive (shadow p) := by
  intro e
  simp only [shadow]
  split <;> split <;> simp

theorem shadow_flat (p : ArrayC n) : allFlat (shadow p) := by
  intro e
  simp only [flat,shadow]
  split <;> split <;> simp

theorem shadow_eq (p : ArrayC n) : matchesAt p (shadow p) := by
  intro e
  simp [shadow,eqMask]

#print axioms mask_good
#print axioms shadow_eq
end Fold163
