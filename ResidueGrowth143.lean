import Mathlib.Data.Fintype.Prod
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Logic.Relation
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Ring

namespace ResidueGrowth143

/-- Main columns start at x=0, and the remainder lies at negative x. -/
inductive Site
  | spine (x : ℤ)
  | remainder (p : ℕ)
  | column (j h : ℕ) (rightLeaf : Bool)
  deriving DecidableEq

def ordinate (j h : ℕ) : ℤ :=
  if j%2=0 then (h:ℤ)+1 else -((h:ℤ)+1)

def pos : Site → ℤ × ℤ
  | .spine x => (x,0)
  | .remainder p => (-((p:ℤ)+1),1)
  | .column j h b => ((j:ℤ)+(if b then 1 else 0),ordinate j h)

theorem pos_injective : Function.Injective pos := by
  intro s v eqn
  cases s <;> cases v <;> simp_all [pos,ordinate] <;>
    (try split_ifs at *) <;> (try simp_all) <;> omega

def parent : Site → Site
  | .spine x => .spine (x-1)
  | .remainder p => .spine (-((p:ℤ)+1))
  | .column j h true => .column j h false
  | .column j 0 false => .spine j
  | .column j (h+1) false => .column j h false

def nearest (p q : ℤ × ℤ) :=
  (p.1=q.1 ∧ (p.2+1=q.2 ∨ q.2+1=p.2)) ∨
  (p.2=q.2 ∧ (p.1+1=q.1 ∨ q.1+1=p.1))

theorem every_edge_is_physical (s : Site) : nearest (pos s) (pos (parent s)) := by
  cases s with
  | spine x => simp [nearest,parent,pos]
  | remainder p => simp [nearest,parent,pos]
  | column j h b =>
    cases b <;> cases h <;> simp [nearest,parent,pos,ordinate] <;>
      split_ifs <;> omega

def chosen (n r M : ℕ) : Site → Prop
  | .spine x => -((r:ℤ)+1)≤x ∧ x≤(n:ℤ)
  | .remainder p => p<r
  | .column j h b => j<n ∧ if b then h<M else h≤M

def root (r : ℕ) : Site := .spine (-((r:ℤ)+1))

theorem parent_closed (n r M : ℕ) (s : Site) (hs : chosen n r M s)
    (hr : s≠root r) : chosen n r M (parent s) := by
  cases s with
  | spine x => simp_all [root,parent,chosen]; omega
  | remainder p => simp_all [parent,chosen]; omega
  | column j h b => cases b <;> cases h <;> simp_all [parent,chosen] <;> omega

def level : Site → ℤ
  | .spine x => x
  | .remainder p => -(p:ℤ)
  | .column j h b => (j:ℤ)+h+1+(if b then 1 else 0)

theorem parent_level (s : Site) : level (parent s)+1=level s := by
  cases s with
  | spine x => simp [parent,level]
  | remainder p => simp [parent,level]
  | column j h b => cases b <;> cases h <;> (simp [parent,level]; try omega)

theorem min_level (n r M : ℕ) (s : Site) (hs : chosen n r M s) :
    level (root r) ≤ level s := by
  cases s with
  | spine x => exact hs.1
  | remainder p => simp_all [level,root,chosen]; omega
  | column j h b => cases b <;> simp [level,root] <;> omega

theorem reaches_root (n r M : ℕ) (s : Site) (hs : chosen n r M s) :
    Relation.ReflTransGen (fun a b => chosen n r M a ∧ a≠root r ∧ b=parent a) s (root r) := by
  generalize hk : (level s-level (root r)).toNat = k
  induction k using Nat.strong_induction_on generalizing s with
  | h k ih =>
    by_cases same : s=root r
    · subst s; exact .refl
    have hp := parent_closed n r M s hs same
    have hmin := min_level n r M (parent s) hp
    have lower := parent_level s
    have before : (k:ℤ)=level s-level (root r) := by
      rw [←hk]
      exact Int.toNat_of_nonneg (by omega)
    have after := Int.toNat_of_nonneg (show 0≤level (parent s)-level (root r) by omega)
    have small : (level (parent s)-level (root r)).toNat<k := by omega
    exact Relation.ReflTransGen.head ⟨hs,same,rfl⟩ (ih _ small _ hp rfl)

/-- The component above a short edge includes precisely the remaining
centres, their right leaves and the terminal axial leaf in this column. -/
def beyond (j h : ℕ) : Site → Prop
  | .column l i _ => j=l ∧ h≤i
  | _ => False

theorem cut_only_edge (j h : ℕ) (s : Site) :
    (beyond j h s ∧ ¬beyond j h (parent s)) ↔ s=.column j h false := by
  cases s with
  | spine x => simp [parent,beyond]
  | remainder p => simp [parent,beyond]
  | column l i b =>
    cases b <;> cases i <;> simp [beyond,parent] <;> omega

theorem cut_no_return (j h : ℕ) (s : Site) :
    beyond j h (parent s) → beyond j h s := by
  cases s with
  | spine x => simp [parent,beyond]
  | remainder p => simp [parent,beyond]
  | column l i b => cases b <;> cases i <;> (simp [beyond,parent]; try omega)

/-- A top-level vertex of an undirected cycle would have two distinct
lower neighbours, whereas the selected parent graph gives only one. -/
theorem unique_lower_neighbour (s v : Site) (edge : parent s=v ∨ parent v=s)
    (lo : level v≤level s) : v=parent s := by
  rcases edge with h|h
  · exact h.symm
  · have hv := parent_level v
    rw [h] at hv
    omega

theorem inner_column_children (n r M j h : ℕ) (hj : j<n) (hh : h<M) (s : Site) :
    (chosen n r M s ∧ parent s=.column j h false) ↔
    (s=.column j h true ∨ s=.column j (h+1) false) := by
  cases s with
  | spine x => simp [parent]
  | remainder p => simp [parent]
  | column l i b =>
    cases b <;> cases i <;> simp [parent,chosen] <;> omega

theorem cut_short_indices (k M j h : ℕ) (hj : j < (k-1)/(M+1)) (hh : h<M) :
    chosen ((k-1)/(M+1)) ((k-1)%(M+1)) M (.column j h false) ∧
    1≤M-h ∧ M-h≤M := by
  simp [chosen,hj]
  omega

theorem cut_card (M h : ℕ) (hi : h<M) :
    (Finset.Ico h M).card+(Finset.Ico h (M+1)).card=2*(M-h)+1 := by
  simp
  omega

theorem choices (n M : ℕ) : Fintype.card (Fin n × Fin M)=n*M := by simp

theorem areas (k M : ℕ) (hk : 0<k) :
    (k-1)/(M+1)*M+(k-1)/(M+1)+(k-1)%(M+1)+1=k := by
  have hd := Nat.mod_add_div (k-1) (M+1)
  rw [Nat.add_mul, one_mul, Nat.mul_comm M] at hd
  omega

/-- Exact summation of the multiscale tree budget, valid for the real
log-subtree sums as soon as the geometric recurrence has been shown. -/
theorem four_block_budget {F : Type*} [LinearOrderedCommRing F]
    (s : ℕ → F) (c : F)
    (join : ∀ n : ℕ, s (n+1)≤4*s n+c*(n+1)*2^(n+1)) (n : ℕ) :
    s n+c*(n+2)*2^n≤(s 0+2*c)*4^n := by
  induction n with
  | zero => simp [mul_comm c 2]
  | succ n ih =>
    calc
      _ ≤ (4*s n+c*(n+1)*2^(n+1))+c*((n+1:ℕ)+2)*2^(n+1) :=
        add_le_add_right (join n) _
      _ = 4*(s n+c*(n+2)*2^n) := by push_cast; simp only [pow_succ]; ring
      _ ≤ 4*((s 0+2*c)*4^n) := mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = _ := by simp only [pow_succ]; ring

#print axioms pos_injective
#print axioms every_edge_is_physical
#print axioms reaches_root
#print axioms cut_only_edge
#print axioms cut_no_return
#print axioms cut_card
#print axioms areas
#print axioms four_block_budget
end ResidueGrowth143
