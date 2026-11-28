import DirectedRod131
import RodInteraction131

namespace DirectedSector131
open Sparse57 (Point)
open DirectedFamily131 Place131
open scoped BigOperators
noncomputable section

def traces (n : Nat) : Finset (Finset Point) :=
  Finset.univ.image (fun f : Fin n → Dir => path (List.ofFn f))

theorem mem_traces {s : Finset Point} {n : Nat} :
    s∈traces n ↔ ∃ w : List Dir,w.length=n ∧ path w=s := by
  constructor
  · intro hs
    obtain ⟨f,_,rfl⟩ := Finset.mem_image.mp hs
    exact ⟨List.ofFn f,List.length_ofFn _,rfl⟩
  · rintro ⟨w,rfl,rfl⟩
    exact Finset.mem_image.mpr ⟨w.get,Finset.mem_univ _,by rw [List.ofFn_get]⟩

theorem cardinal (n : Nat) : (traces n).card=3^n := by
  change (Finset.univ.image (path ∘ (List.ofFn : (Fin n → Dir) → List Dir))).card=_
  rw [Finset.card_image_of_injective _ (path_injective.comp List.ofFn_injective)]
  simp

theorem distinct {m n : Nat} (h : m≠n) : Disjoint (traces m) (traces n) := by
  apply Finset.disjoint_left.mpr
  intro s hs ht
  obtain ⟨u,rfl,rfl⟩ := mem_traces.mp hs
  obtain ⟨v,rfl,eqn⟩ := mem_traces.mp ht
  exact h (congrArg List.length (path_injective eqn).symm)

theorem same_length (n k : Nat) :
    (∑ s∈traces n,Orbit131.weight k s)=(3:ℝ)^n*Orbit131.weight k (RodTransfer131.rod (n+1)) := by
  calc
    _ = ∑ _s∈traces n,Orbit131.weight k (RodTransfer131.rod (n+1)) := by
      apply Finset.sum_congr rfl
      intro s hs
      obtain ⟨w,rfl,rfl⟩ := mem_traces.mp hs
      exact DirectedRod131.weight w k
    _ = _ := by rw [Finset.sum_const,cardinal,nsmul_eq_mul]; push_cast; rfl

theorem endpoints (w : List Dir) (d : Dir) (ne : (path w).Nonempty) :
    lo (path w) ne (FiberSize131.axis d)=0 ∧
    hi (path w) ne (FiberSize131.axis d)=FiberSize131.axis d (finish w) := by
  obtain ⟨p,hp,low⟩ := lo_hit (path w) ne (FiberSize131.axis d)
  obtain ⟨q,hq,high⟩ := hi_hit (path w) ne (FiberSize131.axis d)
  have at0 := below (live w).2 (FiberSize131.axis d)
  have atEnd := above (live w).1 (FiberSize131.axis d)
  have ax0 : FiberSize131.axis d (0:Point)=0 := by fin_cases d <;> rfl
  rw [ax0] at at0
  exact ⟨le_antisymm at0 (low ▸ (box w d _ hp).1),le_antisymm (high ▸ (box w d _ hq).2) atEnd⟩

theorem span_sum (w : List Dir) (ne : (path w).Nonempty) :
    span (path w) ne X+span (path w) ne Y+span (path w) ne Z=w.length+3 := by
  have eqn (d : Dir) : span (path w) ne (FiberSize131.axis d)=
      (FiberSize131.axis d (finish w)+1).toNat := by
    rw [span,(endpoints w d ne).2,(endpoints w d ne).1,sub_zero]
  change span (path w) ne (FiberSize131.axis 0)+span (path w) ne (FiberSize131.axis 1)+
    span (path w) ne (FiberSize131.axis 2)=_
  rw [eqn,eqn,eqn]
  have cast (d : Dir) := Int.toNat_of_nonneg (show 0≤FiberSize131.axis d (finish w)+1 by
    have pos := (box w d _ (live w).1).1; omega)
  have cx := cast 0
  have cy := cast 1
  have cz := cast 2
  have tot := graded w
  change FiberSize131.axis 0 (finish w)+FiberSize131.axis 1 (finish w)+
    FiberSize131.axis 2 (finish w)=(w.length:ℤ) at tot
  omega

theorem catalog_iff (w : List Dir) (k : Nat) :
    path w∈Catalogue131.catalog k ↔ 4*w.length+6≤k := by
  rw [Catalogue131.mem_catalog]
  constructor
  · rintro ⟨ne,_,h⟩
    rw [span_sum w ne] at h
    omega
  · intro h
    have ne : (path w).Nonempty := ⟨_,(live w).2⟩
    refine ⟨ne,?_,by rw [span_sum]; omega⟩
    change (lo _ _ (FiberSize131.axis 0),lo _ _ (FiberSize131.axis 1),lo _ _ (FiberSize131.axis 2))=(0,0,0)
    rw [(endpoints w 0 ne).1,(endpoints w 1 ne).1,(endpoints w 2 ne).1]

def lengths (k : Nat) := (Finset.range (k+1)).filter (fun n => 4*n+6≤k)
def sector (k : Nat) := (lengths k).biUnion traces

theorem selected {k : Nat} {s : Finset Point} :
    s∈sector k ↔ s∈Catalogue131.catalog k ∧ ∃ w : List Dir,path w=s := by
  constructor
  · intro hs
    obtain ⟨n,hn,hs⟩ := Finset.mem_biUnion.mp hs
    obtain ⟨w,rfl,rfl⟩ := mem_traces.mp hs
    exact ⟨(catalog_iff w k).mpr (Finset.mem_filter.mp hn).2,⟨w,rfl⟩⟩
  · rintro ⟨hc,w,rfl⟩
    have h := (catalog_iff w k).mp hc
    exact Finset.mem_biUnion.mpr ⟨w.length,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),h⟩,
      mem_traces.mpr ⟨w,rfl,rfl⟩⟩

def contribution (k : Nat) := ∑ n∈lengths k,(3:ℝ)^n*Orbit131.weight k (RodTransfer131.rod (n+1))

theorem sum_sector (k : Nat) : (∑ s∈sector k,Orbit131.weight k s)=contribution k := by
  rw [sector,Finset.sum_biUnion (fun _ _ _ _ neq => distinct neq)]
  exact Finset.sum_congr rfl (fun n _ => same_length n k)

theorem decompose (k : Nat) :
    3*(CubicBranch130.coeff k:ℝ)=contribution k+
      ∑ s∈Catalogue131.catalog k \ sector k,Orbit131.weight k s := by
  have sub : sector k⊆Catalogue131.catalog k := fun _ hs => (selected.mp hs).1
  rw [←ShapeLimit131.bulk,←sum_sector,add_comm,Finset.sum_sdiff sub]

def rodTerm (k : Nat) : Nat → ℝ
  | 0 => RodInteraction131.localE (RodTransfer131.rod 1) k
  | n+1 => RodInteraction131.localE (RodTransfer131.rod (n+2)) k -
      2*RodInteraction131.localE (RodTransfer131.rod (n+1)) k+
      RodInteraction131.localE (RodTransfer131.rod n) k

theorem transfer_term (k n : Nat) : Orbit131.weight k (RodTransfer131.rod (n+1))=rodTerm k n := by
  cases n with
  | zero =>
    change Orbit131.weight k (RodTransfer131.rod 1)=RodInteraction131.localE _ k
    rw [RodInteraction131.eval]
    have ps : (RodTransfer131.rod 1).powerset={∅,RodTransfer131.rod 1} := by decide
    have ne : ∅≠RodTransfer131.rod 1 := by decide
    simp [Linked131.zeta,ps,ne,Catalogue131.weight_empty]
  | succ n => exact RodInteraction131.isolated n k

theorem sector_by_transfer (k : Nat) :
    contribution k = ∑ n∈lengths k,(3:ℝ)^n*rodTerm k n := by
  simp only [contribution,transfer_term]

#print axioms decompose
#print axioms sector_by_transfer

end
end DirectedSector131
