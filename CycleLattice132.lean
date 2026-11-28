import CycleTrace132
namespace CycleLattice132
open Sparse57 (Point)
open Incident102 (Edge tip)
open CutCount131 CubicSupport131 CycleTrace132
open scoped BigOperators
noncomputable section

-- A certificate that the listed bonds are exactly the internal bonds of a cubic-lattice support.
structure Ring (n : Nat) where
  site : Fin (n+1) → Point
  bond : Fin (n+1) → Edge
  sites_inj : Function.Injective site
  bonds_inj : Function.Injective bond
  ends : ∀ i, ((bond i).1=site i ∧ tip (bond i)=site (next i)) ∨
     ((bond i).1=site (next i) ∧ tip (bond i)=site i)
  induced : ∀ e∈edges (Finset.univ.image site),∃ i,bond i=e

def carrier (C : Ring n) := Finset.univ.image C.site
def live (x : Fin (n+1) → Spin) := Finset.univ.filter fun i => x i=1
def links (x : Fin (n+1) → Spin) := Finset.univ.filter fun i => x i=1 ∧ x (next i)=1
def occupied (C : Ring n) (x : Fin (n+1) → Spin) := (live x).image C.site

theorem inside (C : Ring n) (x : Fin (n+1) → Spin) : occupied C x⊆carrier C :=
  Finset.image_subset_image (Finset.filter_subset _ _)

theorem at_site (C : Ring n) (x : Fin (n+1) → Spin) (i : Fin (n+1)) :
    C.site i∈occupied C x ↔ x i=1 := by
  simp only [occupied,Finset.mem_image,live,Finset.mem_filter,Finset.mem_univ,true_and,C.sites_inj.eq_iff]
  simp

theorem at_bond (C : Ring n) (x : Fin (n+1) → Spin) (i : Fin (n+1)) :
    C.bond i∈edges (occupied C x) ↔ i∈links x := by
  rw [edge_mem]
  rcases C.ends i with ⟨e,t⟩|⟨e,t⟩ <;> simp [e,t,at_site,links,and_comm]

theorem bonds (C : Ring n) (x : Fin (n+1) → Spin) : edges (occupied C x)=(links x).image C.bond := by
  ext e
  constructor
  · intro h
    obtain ⟨i,rfl⟩ := C.induced e (edges_mono (inside C x) h)
    exact Finset.mem_image_of_mem _ ((at_bond C x i).mp h)
  · intro h
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
    exact (at_bond C x i).mpr hi

def bit (i : Spin) : Nat := if i=1 then 1 else 0
def both (i j : Spin) : Nat := if i=1 ∧ j=1 then 1 else 0
def cost (i j : Spin) : Nat := if i=1 then (if j=1 then 4 else 3) else (if j=1 then 3 else 0)
theorem local_cost (i j : Spin) : cost i j+2*both i j=3*bit i+3*bit j := by
  fin_cases i <;> fin_cases j <;> decide
theorem bond_weight (w : ℝ) (i j : Spin) : T w i j=w^(cost i j) := by
  fin_cases i <;> fin_cases j <;> simp [T,cost]

theorem energy (C : Ring n) (x : Fin (n+1) → Spin) :
    per (occupied C x)=∑ i,cost (x i) (x (next i)) := by
  have physical := GraphWeight131.perimeter_edges (occupied C x)
  rw [bonds,Finset.card_image_of_injective _ C.bonds_inj,
    occupied,Finset.card_image_of_injective _ C.sites_inj] at physical
  have count : ∑ i,bit (x i)=(live x).card := by simp [bit,live]
  have shared : ∑ i,both (x i) (x (next i))=(links x).card := by simp [both,links]
  have rot : ∑ i,bit (x (next i))=∑ i,bit (x i) :=
    Equiv.sum_comp (Equiv.addRight (1:Fin (n+1))) (fun i => bit (x i))
  have book := Finset.sum_congr (rfl : (Finset.univ : Finset (Fin (n+1)))=Finset.univ)
    (fun i _ => local_cost (x i) (x (next i)))
  simp only [Finset.sum_add_distrib,←Finset.mul_sum,rot,count,shared] at book
  change per ((live x).image C.site)=_
  omega

theorem partition (w : ℝ) (C : Ring n) :
    (∑ s∈(carrier C).powerset,w^per s)=Z w (n+1) := by
  change _=((T w)^(n+1)).trace
  rw [←closed_trace]
  symm
  apply Finset.sum_bij (fun x _ => occupied C x)
  · intro x _; exact Finset.mem_powerset.mpr (inside C x)
  · intro x _ y _ e
    funext i
    have p : x i=1 ↔ y i=1 := (at_site C x i).symm.trans (e ▸ at_site C y i)
    have sel (j k : Spin) (h : j=1 ↔ k=1) : j=k := by fin_cases j <;> fin_cases k <;> simp_all
    exact sel _ _ p
  · intro s hs
    let x : Fin (n+1) → Spin := fun i => if C.site i∈s then 1 else 0
    refine ⟨x,Finset.mem_univ _,?_⟩
    ext p
    constructor
    · intro inside
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp inside
      have val : x i=1 := (Finset.mem_filter.mp hi).2
      simpa [x] using val
    · intro hit
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp (Finset.mem_powerset.mp hs hit)
      exact (at_site C x i).mpr (by simp [x,hit])
  · intro x _
    rw [energy]
    simp only [cyclicProduct,bond_weight,Finset.prod_pow_eq_pow_sum]

end
end CycleLattice132
