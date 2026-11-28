import GraphWeight131

namespace BondCover132
open Sparse57 (Point)
open Incident102 (Edge tip)
open CutCount131 (edges edge_mem edges_mono)
open scoped BigOperators

def vertices (A : Finset Edge) : Finset Point :=
  A.image Prod.fst ∪ A.image tip

theorem supported (A : Finset Edge) (s : Finset Point) :
    A⊆edges s ↔ vertices A⊆s := by
  simp only [vertices,Finset.union_subset_iff,Finset.image_subset_iff]
  exact ⟨fun h => ⟨fun e he => ((edge_mem s e).mp (h he)).1,
    fun e he => ((edge_mem s e).mp (h he)).2⟩,
    fun ⟨a,b⟩ e he => (edge_mem s e).mpr ⟨a e he,b e he⟩⟩

theorem capacity (A : Finset Edge) : 2*A.card≤6*(vertices A).card := by
  have sub := (supported A (vertices A)).2 Finset.Subset.rfl
  have c := Finset.card_le_card sub
  have p := GraphWeight131.perimeter_edges (vertices A)
  omega

variable {R : Type} [CommRing R]

theorem spin_term (w : R) (s : Finset Point) :
    w^(CubicSupport131.per s)=∑ A∈(edges s).powerset,
      (1-w^2)^A.card*w^(6*s.card-2*A.card) := by
  have bern := Finset.sum_pow_mul_eq_add_pow (1-w^2) (w^2) (edges s)
  rw [sub_add_cancel,one_pow] at bern
  calc
    _ = w^(CubicSupport131.per s)*(∑ A∈(edges s).powerset,
      (1-w^2)^A.card*(w^2)^((edges s).card-A.card)) := by rw [bern,mul_one]
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro A hA
      have h := Finset.card_le_card (Finset.mem_powerset.mp hA)
      have p := GraphWeight131.perimeter_edges s
      rw [←pow_mul,show 6*s.card-2*A.card=CubicSupport131.per s+2*((edges s).card-A.card) by omega,pow_add]
      ring

theorem supersets (x : R) (j u : Finset Point) (sub : j⊆u) :
    (∑ s∈u.powerset,if j⊆s then x^(s.card-j.card) else 0)=(1+x)^(u.card-j.card) := by
  classical
  rw [←Finset.sum_filter]
  calc
    _ = ∑ t∈(u \ j).powerset,x^t.card := by
      symm
      apply Finset.sum_bij (fun t _ => j∪t)
      · intro t ht
        have ht' := Finset.mem_powerset.mp ht
        exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.union_subset sub
          (ht'.trans (Finset.sdiff_subset _ _))),Finset.subset_union_left _ _⟩
      · intro t ht v hv eqn
        have dis (a : Finset Point) (ha : a∈(u\j).powerset) : Disjoint j a :=
          Finset.disjoint_sdiff.mono_right (Finset.mem_powerset.mp ha)
        have get (a : Finset Point) (ha : a∈(u\j).powerset) : (j∪a)\j=a := by
          ext p; simp only [Finset.mem_sdiff,Finset.mem_union]
          have h : p∈j → p∈a → False := fun hj hv => Finset.disjoint_left.mp (dis a ha) hj hv
          tauto
        exact (get _ ht).symm.trans ((congrArg (fun b => b\j) eqn).trans (get _ hv))
      · intro s hs
        obtain ⟨us,js⟩ := Finset.mem_filter.mp hs
        exact ⟨s\j,Finset.mem_powerset.mpr (Finset.sdiff_subset_sdiff (Finset.mem_powerset.mp us) Finset.Subset.rfl),
          Finset.union_sdiff_of_subset js⟩
      · intro t ht
        have dis : Disjoint j t := Finset.disjoint_sdiff.mono_right (Finset.mem_powerset.mp ht)
        rw [Finset.card_union_of_disjoint dis,Nat.add_sub_cancel_left]
    _ = _ := by
      simpa [Finset.card_sdiff sub,add_comm] using Finset.sum_pow_mul_eq_add_pow x (1:R) (u\j)

/-- All minus-spin subsets have been summed out. Only the selected bonds and
    the number of their distinct endpoints remain in each term. -/
def edgeWeight (w : R) (u : Finset Point) (A : Finset Edge) : R :=
  (1-w^2)^A.card*w^(6*(vertices A).card-2*A.card)*(1+w^6)^(u.card-(vertices A).card)

theorem partition (w : R) (u : Finset Point) :
    (∑ s∈u.powerset,w^(CubicSupport131.per s))=
      ∑ A∈(edges u).powerset,edgeWeight w u A := by
  classical
  let part := fun (A : Finset Edge) (s : Finset Point) => (1-w^2)^A.card*w^(6*s.card-2*A.card)
  have atSpin (s : Finset Point) (hs : s∈u.powerset) :
      w^(CubicSupport131.per s)=∑ A∈(edges u).powerset,if vertices A⊆s then part A s else 0 := by
    rw [spin_term,←Finset.sum_filter]
    have filt : ((edges u).powerset.filter (fun A => vertices A⊆s))=(edges s).powerset := by
      ext A
      simp only [Finset.mem_filter,Finset.mem_powerset,←supported]
      exact ⟨And.right,fun h => ⟨h.trans (edges_mono (Finset.mem_powerset.mp hs)),h⟩⟩
    rw [filt]
  rw [Finset.sum_congr rfl atSpin,Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro A hA
  have sub := (supported A u).mp (Finset.mem_powerset.mp hA)
  have term (s : Finset Point) (_ : s∈u.powerset) :
      (if vertices A⊆s then part A s else 0)=
      ((1-w^2)^A.card*w^(6*(vertices A).card-2*A.card))*
        (if vertices A⊆s then (w^6)^(s.card-(vertices A).card) else 0) := by
    by_cases h : vertices A⊆s
    · have hs := Finset.card_le_card h
      have cap := capacity A
      simp only [if_pos h,part,←pow_mul,mul_assoc,←pow_add]
      congr 2
      omega
    · simp [h]
  rw [Finset.sum_congr rfl term,←Finset.mul_sum,supersets _ _ _ sub]
  rfl

theorem formal (u : Finset Point) :
    Linked131.Q CubicSupport131.per u =
      ∑ A∈(edges u).powerset,edgeWeight (PowerSeries.X : PowerSeries ℝ) u A :=
  partition _ _

#print axioms formal
end BondCover132
