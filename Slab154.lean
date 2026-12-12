import Link154
open Mirror150 Tile148 Pauli149 Finset Matrix
open scoped BigOperators
noncomputable section
namespace Contact154
variable {I : Type*} [DecidableEq I] [Fintype I] {H : ℕ}
abbrev Site (I : Type*) (H : ℕ) := I × Fin (H+1)
def face (H : ℕ) (i : I) : Site I H := (i,0)
def slab (H : ℕ) (E : Finset (I×I)) : Finset (Site I H × Site I H) :=
  univ.filter (fun e => (e.1.2=e.2.2 ∧ (e.1.1,e.2.1)∈E) ∨
    (e.1.1=e.2.1 ∧ e.1.2.val+1=e.2.2.val))

theorem gate_iff {J : Type*} [Fintype J] [DecidableEq J] {i : J}
    {E : Finset (J × J)} {x y : J} :
    (x,y) ∈ gates E i ↔ (x,y)∈E ∧ ((x=i ∧ y≠i) ∨ (x≠i ∧ y=i)) := by
  by_cases a : x=i <;> by_cases b : y=i <;> simp [gates,cut,mask,a,b]

theorem hit_prev (E : Finset (I×I)) {n : ℕ} (h : n+1≤H) (i : I) :
    ((i,⟨n,by omega⟩),(i,⟨n+1,by omega⟩)) ∈ gates (slab H E) (i,⟨n+1,by omega⟩) := by
  rw [gate_iff]
  refine ⟨mem_filter.mpr ⟨mem_univ _,Or.inr ⟨rfl,rfl⟩⟩,Or.inr ⟨?_,rfl⟩⟩
  intro e
  have a := congrArg (fun x : Site I H => x.2.val) e
  exact Nat.succ_ne_self n a.symm

theorem prev_or_above (E : Finset (I×I)) (x y z : Site I H)
    (e : (x,y) ∈ gates (slab H E) z) :
    (z.2.val≤x.2.val ∧ z.2.val≤y.2.val) ∨
    (y=z ∧ x.1=z.1 ∧ x.2.val+1=z.2.val) := by
  obtain ⟨a,b⟩ := gate_iff.mp e
  have o := (mem_filter.mp a).2
  change (x.2=y.2 ∧ (x.1,y.1)∈E) ∨ (x.1=y.1 ∧ x.2.val+1=y.2.val) at o
  rcases b with ⟨rfl,_⟩|⟨_,rfl⟩
  · left
    rcases o with ⟨k,_⟩|⟨_,k⟩
    · rw [k]; exact ⟨le_rfl,le_rfl⟩
    · exact ⟨le_rfl,by omega⟩
  · rcases o with ⟨k,_⟩|⟨u,k⟩
    · left; rw [k]; exact ⟨le_rfl,le_rfl⟩
    · exact Or.inr ⟨rfl,u,k⟩

def region (i : I) (n : ℕ) (x : Site I H) :=
  n < x.2.val ∨ (n=x.2.val ∧ i≠x.1)

theorem region_gate (E : Finset (I × I)) {n : ℕ} {i : I} (x y z : Site I H)
    (e : (x,y) ∈ gates (slab H E) z) (r : region i (n+1) z) :
    region i n x ∧ region i n y := by
  rcases prev_or_above E _ _ _ e with ⟨a,b⟩|⟨rfl,u,k⟩
  · unfold region at *
    constructor <;> left <;> omega
  · unfold region at *
    refine ⟨?_,Or.inl (by omega)⟩
    rw [u]
    rcases r with p|⟨p,v⟩
    · left; omega
    · right; exact ⟨by omega,v⟩

theorem away_gate (E : Finset (I × I)) (i : I) {n : ℕ} (h : n+1≤H)
    (x y : Site I H) (e : (x,y) ∈ (gates (slab H E) (i,⟨n+1,by omega⟩)).erase
        ((i,⟨n,by omega⟩),(i,⟨n+1,by omega⟩))) :
    region i n x ∧ region i n y := by
  obtain ⟨ne,g⟩ := mem_erase.mp e
  rcases prev_or_above E _ _ _ g with ⟨a,b⟩|⟨e',u,k⟩
  · exact ⟨Or.inl a,Or.inl b⟩
  · exfalso
    apply ne
    refine Prod.ext ?_ e'
    exact Prod.ext u (Fin.ext (Nat.succ.inj k))

#print axioms hit_prev
#print axioms region_gate
#print axioms away_gate
end Contact154
