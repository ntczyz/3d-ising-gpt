import CoverMix132
namespace CoverMask132
open GraphSources105 CoveredSources132 CoverEvents132 Thinning132 CoverDuality132 CoverRecurrence132 CoverChain132 CoverUpdate132
open scoped BigOperators
noncomputable section
variable {V I : Type*} [Fintype V] [DecidableEq V] [DecidableEq I]

theorem void_support (a b : I → V) (J : Finset V) (A : Finset I) :
    void a b J A ↔ Disjoint J (Thinning132.footprint a b A) := by
  simp only [void,zero_degree,Finset.disjoint_left,Thinning132.footprint,Finset.mem_union,Finset.mem_image]
  constructor
  · rintro h v hv (⟨e,he,eqn⟩|⟨e,he,eqn⟩)
    · exact (h v hv e he).1 eqn
    · exact (h v hv e he).2 eqn
  · intro h v hv e he
    exact ⟨fun l => h hv (Or.inl ⟨_,he,l⟩),fun r => h hv (Or.inr ⟨_,he,r⟩)⟩

def prune (a b : I → V) {E : Finset I} (A M : State E) : State E :=
  ⟨M.val.filter (fun e => a e∉Thinning132.footprint a b A.val ∧ b e∉Thinning132.footprint a b A.val),
    Finset.mem_powerset.mpr ((Finset.filter_subset _ _).trans (Finset.mem_powerset.mp M.property))⟩

theorem test (a b : I → V) {E : Finset I} (A M : State E) (B : Finset I) :
    B⊆(prune a b A M).val ↔ B⊆M.val ∧ void a b (Thinning132.footprint a b B) A.val := by
  rw [void_support,Finset.disjoint_left]
  constructor
  · intro h
    constructor
    · exact fun e he => (Finset.mem_filter.mp (h he)).1
    · rintro x hx
      rcases Finset.mem_union.mp hx with l|r
      · obtain ⟨e,he,rfl⟩:=Finset.mem_image.mp l; exact (Finset.mem_filter.mp (h he)).2.1
      · obtain ⟨e,he,rfl⟩:=Finset.mem_image.mp r; exact (Finset.mem_filter.mp (h he)).2.2
  · intro ⟨sub,dis⟩ e he
    exact Finset.mem_filter.mpr ⟨sub he,dis (Finset.mem_union_left _ (Finset.mem_image_of_mem a he)),
      dis (Finset.mem_union_right _ (Finset.mem_image_of_mem b he))⟩

def mask (a b : I → V) (w : ℝ) (E : Finset I) (M : State E) := transition a b w (empty E) M

theorem void_empty (a b : I → V) (J : Finset V) (E : Finset I) :
    void a b J (empty E).val := by simp [void,empty,deg]

theorem mask_incl (a b : I → V) (w : ℝ) (hw : 0<w) (lt : w<1) {E : Finset I} (B : State E) :
    (∑ M : State E,if B.val⊆M.val then mask a b w E M else 0)=
      (1-w^2)^B.val.card/scale a b (Thinning132.footprint a b B.val) E w := by
  simpa only [mask,if_pos (void_empty a b _ E)] using
    inclusion a b w hw lt (Finset.mem_powerset.mp B.property) (empty E)

theorem transform (a b : I → V) (w : ℝ) (hw : 0<w) (lt : w<1) {E : Finset I} (A C : State E) :
    transition a b w A C=∑ M : State E,if prune a b A M=C then mask a b w E M else 0 := by
  classical
  apply congrFun (determine (transition a b w A) (fun D => ∑ M : State E,
    if prune a b A M=D then mask a b w E M else 0) _) C
  intro B
  rw [inclusion _ _ _ hw lt (Finset.mem_powerset.mp B.property)]
  have each (D : State E) :
      (if B.val⊆D.val then ∑ M : State E,if prune a b A M=D then mask a b w E M else 0 else 0)=
      ∑ M : State E,if prune a b A M=D then (if B.val⊆D.val then mask a b w E M else 0) else 0 := by
    by_cases h : B.val⊆D.val <;> simp [h]
  simp_rw [each]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq,Finset.mem_univ,if_true]
  by_cases h : void a b (Thinning132.footprint a b B.val) A.val
  · simpa only [test,h,and_true,if_true] using (mask_incl a b w hw lt B).symm
  · simp only [test,h,and_false,if_false,Finset.sum_const_zero]

def expected (a b : I → V) (w : ℝ) {E : Finset I} (f : State E → ℝ) (A : State E) :=
  ∑ M : State E,mask a b w E M*f (prune a b A M)

theorem sample (a b : I → V) (w : ℝ) (hw : 0<w) (lt : w<1) {E : Finset I} (f : State E → ℝ) (A : State E) :
    expected a b w f A=∑ B : State E,transition a b w A B*f B := by
  simp_rw [transform a b w hw lt A,Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro M _
  simp

/-- Marginal chance that a given edge occurs in the pending mask. -/
def chance (a b : I → V) (w : ℝ) (E : Finset I) (e : I) :=
  (1-w^2)/scale a b (Thinning132.footprint a b {e}) E w

theorem single_mask (a b : I → V) (w : ℝ) (hw : 0<w) (lt : w<1) {E : Finset I} {e : I} (he : e∈E) :
    (∑ M : State E,if e∈M.val then mask a b w E M else 0)=chance a b w E e := by
  let B : State E:=⟨{e},Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr he)⟩
  simpa [B,chance] using mask_incl a b w hw lt B

theorem edge_correlation (a b : I → V) (E : Finset I) {e : I} (he : e∈E) (distinct : a e≠b e) (K : ℝ) :
    let w:=Real.exp (-2*K)
    incl a b E {e} w/z a b E w=(1-w^2)*(1+GibbsMono105.corr E a b K (ends (a e) (b e)))/4 := by
  let w:=Real.exp (-2*K)
  have hw : 0<w:=Real.exp_pos _
  have eqn:=anchored a b E {e} (Finset.singleton_subset_iff.mpr he) w hw.le
  let J:Finset V:={a e,b e}
  have verts : Thinning132.footprint a b {e}=J := by ext v; simp [J,Thinning132.footprint]
  rw [verts] at eqn
  have sf : scale a b J E w=(1+w^deg a b E (a e))*(1+w^deg a b E (b e)) := by
    simp [scale,J,distinct]
  have h : holes a b E J w/z a b E w=mean a b E w (fun A => vacant a b A (a e)*vacant a b A (b e)) := by
    unfold holes mean
    congr 1
    apply Finset.sum_congr rfl
    intro A _
    by_cases l : deg a b A (a e)=0 <;> by_cases r : deg a b A (b e)=0 <;>
      simp [void,J,vacant,l,r]
  rw [two a b E K distinct] at h
  dsimp only
  change incl a b E {e} w/z a b E w=_
  rw [eqn,sf,Finset.card_singleton,pow_one]
  have p : 0<1+w^deg a b E (a e) := by positivity
  have q : 0<1+w^deg a b E (b e) := by positivity
  change holes a b E J w/z a b E w=(_*_/4)*(1+GibbsMono105.corr E a b K _) at h
  calc
    _ = (1-w^2)/((1+w^deg a b E (a e))*(1+w^deg a b E (b e)))*(holes a b E J w/z a b E w) := by ring
    _ = _ := by rw [h];dsimp only [w]; field_simp [p.ne',q.ne']; ring

#print axioms transform
#print axioms edge_correlation
end
end CoverMask132
