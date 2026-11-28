import Mathlib.Data.Matrix.Basic
namespace Supports130
variable {V : Type} [DecidableEq V]
def cost : List (V × V) → Finset V → Nat
  | [], _ => 0
  | (i,j)::es,s => (if (i∈s) ↔ (j∈s) then 0 else 1)+cost es s

theorem union_cost (edges : List (V × V)) (s t : Finset V) :
    cost edges (s∪t) ≤ cost edges s+cost edges t := by
  induction edges with
  | nil => simp [cost]
  | cons e es ih =>
    cases e with | mk i j =>
      simp only [cost,Finset.mem_union]
      by_cases a : i∈s <;> by_cases b : i∈t <;> by_cases c : j∈s <;> by_cases d : j∈t <;>
        simp [a,b,c,d] <;> omega

-- Multiplication of monomials with idempotent "allowed to flip" variables.
structure Term (V : Type) where
  sites : Finset V
  degree : Nat
  coefficient : Int

def combine (a b : Term V) : Term V :=
  ⟨a.sites∪b.sites,a.degree+b.degree,a.coefficient*b.coefficient⟩
def allow (block : Finset V) (a : Term V) : Int :=
  if a.sites⊆block then a.coefficient else 0
theorem product_allows (block : Finset V) (a b : Term V) :
    allow block (combine a b)=allow block a * allow block b := by
  by_cases h : a.sites⊆block <;> by_cases k : b.sites⊆block <;>
    simp [allow,combine,Finset.union_subset_iff,h,k]
theorem degree_budget (edges : List (V × V)) (a b : Term V)
    (ha : cost edges a.sites≤a.degree) (hb : cost edges b.sites≤b.degree) :
    cost edges (combine a b).sites≤(combine a b).degree :=
  (union_cost edges a.sites b.sites).trans (Nat.add_le_add ha hb)

-- Inclusion--exclusion over allowed sites extracts exactly one support.
def delta (axes : List V) (f : Finset V → Int) (base : Finset V) : Int :=
  match axes with
  | [] => f base
  | i::tail => delta tail f (insert i base)-delta tail f base

theorem linear_sub (axes : List V) (f g : Finset V → Int) (s : Finset V) :
    delta axes (fun b => f b-g b) s=delta axes f s-delta axes g s := by
  induction axes generalizing s with
  | nil => rfl
  | cons i t ih => simp only [delta,ih]; ring
theorem independent (axes : List V) (f : Finset V → Int) (i : V)
    (hi : i∈axes) (unused : ∀ b,f (insert i b)=f b) (s : Finset V) :
    delta axes f s=0 := by
  induction axes generalizing s with
  | nil => simp at hi
  | cons j t ih =>
    by_cases hj : i=j
    · subst j
      have commute (t' : List V) (u : Finset V) :
          delta t' f (insert i u)=delta t' f u := by
        induction t' generalizing u with
        | nil => exact unused u
        | cons x rest h =>
          have eqn : insert x (insert i u)=insert i (insert x u) := by ext j; simp [or_left_comm]
          simp only [delta,eqn,h]
      simp only [delta,commute,sub_self]
    · have h := List.mem_cons.mp hi
      have ht : i∈t := h.resolve_left hj
      simp only [delta,ih ht,sub_self]

theorem missing_site (axes : List V) (a : Term V) (i : V) (hi : i∈axes)
    (absent : i∉a.sites) (b : Finset V) : delta axes (fun u => allow u a) b=0 := by
  apply independent axes _ i hi _ b
  intro s
  have eq : a.sites⊆insert i s ↔ a.sites⊆s := by
    constructor
    · intro h k hk
      exact (Finset.mem_insert.mp (h hk)).resolve_left (fun e => absent (e ▸ hk))
    · intro h k hk; exact Finset.mem_insert_of_mem (h hk)
  simp only [allow,eq]
end Supports130


